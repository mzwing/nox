use lsp_types::{FoldingRange, FoldingRangeKind};
use nox_syntax::ast::{File, Pos};
use nox_syntax::lexer::{Symbol, Token, TokenKind};
use nox_syntax::line_index::{LineIndex, PositionEncoding};
use nox_syntax::trivia::{Comment, CommentKind};

use crate::{convert, symbols};

pub(crate) fn import_end_pos(tokens: &[Token], start: Pos) -> Pos {
    let tok_idx = symbols::find_first_token_at(tokens, start);
    let mut brace_depth = 0_usize;
    let mut end_pos = start;
    for token in &tokens[tok_idx..] {
        match token.symbol {
            Symbol::LeftBrace => brace_depth += 1,
            Symbol::RightBrace => brace_depth = brace_depth.saturating_sub(1),
            _ => {}
        }
        if brace_depth == 0 && matches!(token.kind, TokenKind::TokNewline | TokenKind::TokEof) {
            break;
        }
        if !matches!(token.kind, TokenKind::TokNewline | TokenKind::TokEof) {
            end_pos = Pos {
                line: token.end_line,
                column: token.end_column,
            };
        }
    }
    end_pos
}

fn find_import_block_range(
    file: &File,
    tokens: &[Token],
    index: &LineIndex,
    text: &str,
    encoding: PositionEncoding,
) -> Option<FoldingRange> {
    if file.imports.len() < 2 {
        return None;
    }
    let start_pos = file.imports[0].pos;
    let end_pos = import_end_pos(tokens, file.imports.last()?.pos);

    if end_pos.line <= start_pos.line {
        return None;
    }
    let start = convert::to_lsp_position(index, text, start_pos, encoding);
    let end = convert::to_lsp_position(index, text, end_pos, encoding);
    Some(FoldingRange {
        start_line: start.line,
        start_character: Some(start.character),
        end_line: end.line,
        end_character: Some(end.character),
        kind: Some(FoldingRangeKind::Imports),
        collapsed_text: None,
    })
}

fn push_comment_folds(
    comments: &[Comment],
    index: &LineIndex,
    text: &str,
    encoding: PositionEncoding,
    out: &mut Vec<FoldingRange>,
) {
    let mut run_start: Option<&Comment> = None;
    let mut run_end: Option<&Comment> = None;

    let flush_run =
        |start: &mut Option<&Comment>, end: &mut Option<&Comment>, out: &mut Vec<FoldingRange>| {
            if let (Some(first), Some(last)) = (*start, *end)
                && last.end.line > first.pos.line
            {
                let start_lsp = convert::to_lsp_position(index, text, first.pos, encoding);
                let end_lsp = convert::to_lsp_position(index, text, last.end, encoding);
                out.push(FoldingRange {
                    start_line: start_lsp.line,
                    start_character: Some(start_lsp.character),
                    end_line: end_lsp.line,
                    end_character: Some(end_lsp.character),
                    kind: Some(FoldingRangeKind::Comment),
                    collapsed_text: None,
                });
            }
            *start = None;
            *end = None;
        };

    for comment in comments {
        if comment.kind == CommentKind::Block {
            flush_run(&mut run_start, &mut run_end, out);
            if comment.end.line > comment.pos.line {
                let start_lsp = convert::to_lsp_position(index, text, comment.pos, encoding);
                let end_lsp = convert::to_lsp_position(index, text, comment.end, encoding);
                out.push(FoldingRange {
                    start_line: start_lsp.line,
                    start_character: Some(start_lsp.character),
                    end_line: end_lsp.line,
                    end_character: Some(end_lsp.character),
                    kind: Some(FoldingRangeKind::Comment),
                    collapsed_text: None,
                });
            }
            continue;
        }
        if !comment.own_line {
            flush_run(&mut run_start, &mut run_end, out);
            continue;
        }
        match run_end {
            Some(prev) if prev.end.line + 1 == comment.pos.line => {
                run_end = Some(comment);
            }
            _ => {
                flush_run(&mut run_start, &mut run_end, out);
                run_start = Some(comment);
                run_end = Some(comment);
            }
        }
    }
    flush_run(&mut run_start, &mut run_end, out);
}

fn pop_delimiter(
    stack: &mut Vec<&Token>,
    close: &Token,
    matches_open: impl Fn(Symbol) -> bool,
    index: &LineIndex,
    text: &str,
    encoding: PositionEncoding,
    out: &mut Vec<FoldingRange>,
) {
    let Some(pos) = stack.iter().rposition(|open| matches_open(open.symbol)) else {
        return;
    };
    let open = stack[pos];
    // Truncate mismatched inner brackets left unclosed inside this block
    stack.truncate(pos);
    if close.line > open.line {
        let start = convert::to_lsp_position(
            index,
            text,
            Pos {
                line: open.end_line,
                column: open.end_column,
            },
            encoding,
        );
        let end = convert::to_lsp_position(
            index,
            text,
            Pos {
                line: close.line,
                column: close.column,
            },
            encoding,
        );
        out.push(FoldingRange {
            start_line: start.line,
            start_character: Some(start.character),
            end_line: end.line,
            end_character: Some(end.character),
            kind: Some(FoldingRangeKind::Region),
            collapsed_text: None,
        });
    }
}

fn push_delimiter_folds(
    tokens: &[Token],
    index: &LineIndex,
    text: &str,
    encoding: PositionEncoding,
    out: &mut Vec<FoldingRange>,
) {
    let mut stack: Vec<&Token> = Vec::new();
    for token in tokens {
        match token.symbol {
            Symbol::LeftBrace | Symbol::LeftBracket | Symbol::HashBracket => {
                stack.push(token);
            }
            Symbol::RightBrace => pop_delimiter(
                &mut stack,
                token,
                |sym| sym == Symbol::LeftBrace,
                index,
                text,
                encoding,
                out,
            ),
            Symbol::RightBracket => pop_delimiter(
                &mut stack,
                token,
                |sym| matches!(sym, Symbol::LeftBracket | Symbol::HashBracket),
                index,
                text,
                encoding,
                out,
            ),
            _ => {}
        }
    }
}

/// Computes folding ranges from pre-lexed tokens, comments, optional AST, and a prebuilt `LineIndex`
#[must_use]
pub(crate) fn collect_folding_ranges_with_index(
    text: &str,
    line_index: &LineIndex,
    tokens: &[Token],
    comments: &[Comment],
    file: Option<&File>,
    encoding: PositionEncoding,
) -> Vec<FoldingRange> {
    let mut ranges = Vec::new();
    if let Some(parsed) = file
        && let Some(imports) = find_import_block_range(parsed, tokens, line_index, text, encoding)
    {
        ranges.push(imports);
    }
    push_comment_folds(comments, line_index, text, encoding, &mut ranges);
    push_delimiter_folds(tokens, line_index, text, encoding, &mut ranges);
    ranges.sort_by_key(|range| {
        (
            range.start_line,
            range.start_character,
            range.end_line,
            range.end_character,
        )
    });
    ranges
}

#[cfg(test)]
mod tests {
    use lsp_types::FoldingRangeKind;
    use nox_db::AnalysisHost;
    use nox_syntax::line_index::PositionEncoding;

    #[test]
    fn folds_imports_comments_and_multiline_blocks_and_arrays() {
        let source = "\
import * as A from \"std/a\"
import {
  x,
  y,
} from \"std/b\"
// header line 1
// header line 2
/*
 * block comment
 */
function demo() {
  const xs = [
    1,
    2,
  ]
}
";
        let mut host = AnalysisHost::new();
        host.open_document("file:///tmp/fold.nra", 1, source);
        let snap = host.snapshot();
        let ranges = crate::folding_ranges(&snap, "file:///tmp/fold.nra", PositionEncoding::Utf16)
            .expect("ok")
            .expect("some");
        let imports: Vec<_> = ranges
            .iter()
            .filter(|r| r.kind == Some(FoldingRangeKind::Imports))
            .collect();
        assert_eq!(imports.len(), 1, "one import fold");
        assert_eq!(
            (imports[0].start_line, imports[0].end_line),
            (0, 4),
            "imports span"
        );

        let comments: Vec<_> = ranges
            .iter()
            .filter(|r| r.kind == Some(FoldingRangeKind::Comment))
            .collect();
        assert_eq!(comments.len(), 2, "line comment run and block comment");
        assert_eq!(
            (comments[0].start_line, comments[0].end_line),
            (5, 6),
            "line comments"
        );
        assert_eq!(
            (comments[1].start_line, comments[1].end_line),
            (7, 9),
            "block comment"
        );

        let region_count = ranges
            .iter()
            .filter(|r| r.kind == Some(FoldingRangeKind::Region))
            .count();
        assert_eq!(
            region_count, 3,
            "multiline import brace, function brace, array bracket"
        );
    }
}
