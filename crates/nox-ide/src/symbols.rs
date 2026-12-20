use lsp_types::{DocumentSymbol, SymbolKind};
use nox_syntax::ast::{Decl, File, Pos};
use nox_syntax::lexer::{Token, TokenKind};
use nox_syntax::line_index::{LineIndex, PositionEncoding};
use rustc_hash::FxHashMap;

use crate::convert;

#[must_use]
pub(crate) fn decl_pos(declaration: &Decl) -> Pos {
    match declaration {
        Decl::Func(decl) => decl.pos,
        Decl::Const(decl) => decl.pos,
        Decl::Struct(decl) => decl.pos,
        Decl::Enum(decl) => decl.pos,
        Decl::Distinct(decl) => decl.pos,
        Decl::Alias(decl) => decl.pos,
        Decl::Test(decl) => decl.pos,
        Decl::Trait(decl) => decl.pos,
        Decl::Impl(decl) => decl.pos,
    }
}

#[must_use]
pub(crate) fn find_token_index(tokens: &[Token], pos: Pos) -> usize {
    tokens.partition_point(|token| {
        Pos {
            line: token.end_line,
            column: token.end_column,
        } <= pos
    })
}

#[must_use]
pub(crate) fn find_first_token_at(tokens: &[Token], pos: Pos) -> usize {
    tokens.partition_point(|token| {
        Pos {
            line: token.line,
            column: token.column,
        } < pos
    })
}

#[must_use]
pub(crate) fn find_token_end(
    tokens: &[Token],
    template_token_ends: &FxHashMap<Pos, Pos>,
    pos: Pos,
) -> Pos {
    let idx = find_first_token_at(tokens, pos);
    if let Some(token) = tokens.get(idx)
        && token.line == pos.line
        && token.column == pos.column
    {
        return Pos {
            line: token.end_line,
            column: token.end_column,
        };
    }
    if let Some(&template_end) = template_token_ends.get(&pos) {
        return template_end;
    }
    Pos {
        line: pos.line,
        column: pos.column + 1,
    }
}

fn find_first_decl_token(file: &File, tokens: &[Token], declaration: usize) -> usize {
    let pos = decl_pos(&file.declarations[declaration]);
    let index = find_token_index(tokens, pos);
    if index > 0 && tokens[index - 1].text == "export" {
        index - 1
    } else {
        index
    }
}

const fn is_layout_token(token: &Token) -> bool {
    matches!(token.kind, TokenKind::TokNewline | TokenKind::TokEof)
}

/// Full token span of `declaration`, starting from `export` if present up to the last token before the next declaration
#[must_use]
pub(crate) fn declaration_range(file: &File, tokens: &[Token], declaration: usize) -> (Pos, Pos) {
    let first = find_first_decl_token(file, tokens, declaration);
    let next = if declaration + 1 < file.declarations.len() {
        find_first_decl_token(file, tokens, declaration + 1)
    } else {
        tokens.len()
    };
    let mut last = next.saturating_sub(1);
    while last > first && is_layout_token(&tokens[last]) {
        last -= 1;
    }
    if first >= tokens.len() || last < first {
        let start = decl_pos(&file.declarations[declaration]);
        return (start, start);
    }
    let start = Pos {
        line: tokens[first].line,
        column: tokens[first].column,
    };
    let end = Pos {
        line: tokens[last].end_line,
        column: tokens[last].end_column,
    };
    (start, end)
}

#[must_use]
pub(crate) fn pos_plus_chars(pos: Pos, text: &str) -> Pos {
    Pos {
        line: pos.line,
        column: pos.column + i32::try_from(text.chars().count()).unwrap_or(i32::MAX),
    }
}

#[must_use]
pub(crate) fn find_name_range(tokens: &[Token], pos: Pos, name: &str) -> (Pos, Pos) {
    let first = find_first_token_at(tokens, pos);
    let limit = (first + 8).min(tokens.len());
    let start = tokens[first..limit]
        .iter()
        .find(|token| token.kind == TokenKind::TokIdent && token.text == name)
        .map_or(pos, |token| Pos {
            line: token.line,
            column: token.column,
        });
    (start, pos_plus_chars(start, name))
}

struct SymbolEmitter<'a> {
    index: &'a LineIndex,
    text: &'a str,
    encoding: PositionEncoding,
}

impl SymbolEmitter<'_> {
    fn emit(
        &self,
        name: String,
        kind: SymbolKind,
        range: (Pos, Pos),
        selection: (Pos, Pos),
        children: Vec<DocumentSymbol>,
    ) -> DocumentSymbol {
        #[expect(
            deprecated,
            reason = "lsp-types DocumentSymbol requires initializing deprecated"
        )]
        DocumentSymbol {
            name,
            detail: None,
            kind,
            tags: None,
            deprecated: None,
            range: convert::to_lsp_range(self.index, self.text, range.0, range.1, self.encoding),
            selection_range: convert::to_lsp_range(
                self.index,
                self.text,
                selection.0,
                selection.1,
                self.encoding,
            ),
            children: if children.is_empty() {
                None
            } else {
                Some(children)
            },
        }
    }
}

/// Top-level symbols using an existing [`LineIndex`]
#[must_use]
pub(crate) fn document_symbols_with_index(
    file: &File,
    tokens: &[Token],
    text: &str,
    line_index: &LineIndex,
    encoding: PositionEncoding,
) -> Vec<DocumentSymbol> {
    let emitter = SymbolEmitter {
        index: line_index,
        text,
        encoding,
    };
    let mut symbols = Vec::new();
    for (decl_index, declaration) in file.declarations.iter().enumerate() {
        let (name, kind, pos, children) = match declaration {
            Decl::Func(decl) => (&decl.name, SymbolKind::FUNCTION, decl.pos, Vec::new()),
            Decl::Const(decl) => (&decl.name, SymbolKind::CONSTANT, decl.pos, Vec::new()),
            Decl::Struct(decl) => {
                let children = decl
                    .fields
                    .iter()
                    .map(|field| {
                        let span = (field.pos, pos_plus_chars(field.pos, &field.name));
                        emitter.emit(
                            field.name.to_string(),
                            SymbolKind::FIELD,
                            span,
                            span,
                            Vec::new(),
                        )
                    })
                    .collect();
                (&decl.name, SymbolKind::STRUCT, decl.pos, children)
            }
            Decl::Enum(decl) => {
                let children = decl
                    .variants
                    .iter()
                    .map(|variant| {
                        let span = find_name_range(tokens, variant.pos, &variant.name);
                        emitter.emit(
                            variant.name.to_string(),
                            SymbolKind::ENUM_MEMBER,
                            span,
                            span,
                            Vec::new(),
                        )
                    })
                    .collect();
                (&decl.name, SymbolKind::ENUM, decl.pos, children)
            }
            Decl::Distinct(decl) => (&decl.name, SymbolKind::CLASS, decl.pos, Vec::new()),
            Decl::Alias(decl) => (&decl.name, SymbolKind::CLASS, decl.pos, Vec::new()),
            Decl::Trait(decl) => (&decl.name, SymbolKind::INTERFACE, decl.pos, Vec::new()),
            Decl::Test(_) | Decl::Impl(_) => continue,
        };
        let range = declaration_range(file, tokens, decl_index);
        let selection = find_name_range(tokens, pos, name);
        symbols.push(emitter.emit(name.to_string(), kind, range, selection, children));
    }
    symbols
}

#[cfg(test)]
mod tests {
    use nox_db::AnalysisHost;
    use nox_syntax::line_index::PositionEncoding;

    #[test]
    fn matches_nav_symbols_golden_for_text_and_main() {
        let narra_src = std::env::var("NARRA_SRC").expect("NARRA_SRC");
        let dir = format!("{narra_src}/testdata/lsp/nav_symbols/src");
        let text_src = std::fs::read_to_string(format!("{dir}/text.nra")).expect("read text.nra");
        let main_src = std::fs::read_to_string(format!("{dir}/main.nra")).expect("read main.nra");
        let expected =
            std::fs::read_to_string(format!("{narra_src}/testdata/lsp/nav_symbols/expected.txt"))
                .expect("read expected.txt");
        let lines: Vec<&str> = expected.lines().collect();

        let mut host = AnalysisHost::new();
        host.open_document("file:///nav/text.nra", 1, text_src);
        host.open_document("file:///nav/main.nra", 1, main_src);
        let snap = host.snapshot();

        let got_text =
            crate::document_symbols(&snap, "file:///nav/text.nra", PositionEncoding::Utf16)
                .expect("not cancelled")
                .expect("parsed");
        let want_text =
            serde_json::from_str::<serde_json::Value>(lines[3]).expect("json line 4")["result"]
                .clone();
        assert_eq!(
            serde_json::to_value(got_text).expect("serialize"),
            want_text,
            "text.nra symbols match nav_symbols"
        );

        let got_main =
            crate::document_symbols(&snap, "file:///nav/main.nra", PositionEncoding::Utf16)
                .expect("not cancelled")
                .expect("parsed");
        let want_main =
            serde_json::from_str::<serde_json::Value>(lines[4]).expect("json line 5")["result"]
                .clone();
        assert_eq!(
            serde_json::to_value(got_main).expect("serialize"),
            want_main,
            "main.nra symbols match nav_symbols"
        );
    }
}
