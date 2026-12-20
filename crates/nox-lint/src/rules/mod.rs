//! Lint rule dispatch and shared AST/semantic rule contexts

use nox_check::check::analysis::effects::EffectState;
use nox_check::check::check::{self, BodyInfo, BodyRef, Checker};
use nox_check::types::Type;
use nox_project::modules::SourceModule;
use nox_syntax::arena::{ExprId, PatId, StmtId};
use nox_syntax::ast::{Block, Expr, File, NodeId, Pattern, Pos, Stmt};
use nox_syntax::fixes::Edit;
use nox_syntax::lexer::{Symbol, Token, TokenKind};
use nox_syntax::line_index::LineIndex;
use nox_syntax::trivia::{Comment, CommentKind};

use crate::config::FixKind;

pub(crate) mod ast_rules;
pub(crate) mod semantic;

const STACK_RED_ZONE: usize = 64 * 1024;
const STACK_GROW_SIZE: usize = 1024 * 1024;

/// One source replacement inside a [`LintFix`] using 1-based line and character `Pos`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LintEdit {
    /// 1-based inclusive start position
    pub start: Pos,
    /// 1-based exclusive end position
    pub end: Pos,
    /// Replacement text inserted between `start` and `end`
    pub text: String,
}

impl LintEdit {
    /// Creates a replacement edit spanning `start..end` with `text`
    #[must_use]
    pub fn new(start: Pos, end: Pos, text: impl Into<String>) -> Self {
        Self {
            start,
            end,
            text: text.into(),
        }
    }

    /// Creates a pure insertion edit at `pos`
    #[must_use]
    pub fn insert(pos: Pos, text: impl Into<String>) -> Self {
        Self::new(pos, pos, text)
    }

    /// Creates a deletion edit spanning `start..end`
    #[must_use]
    pub fn delete(start: Pos, end: Pos) -> Self {
        Self::new(start, end, "")
    }

    /// Converts this edit into a [`nox_syntax::fixes::Edit`]
    #[must_use]
    pub fn to_syntax_edit(&self) -> Edit {
        Edit {
            start: self.start,
            end: self.end,
            text: self.text.clone(),
        }
    }
}

/// Proposed fix for a single lint finding
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LintFix {
    /// Short user-facing label describing the fix
    pub title: String,
    /// Safety classification governing automatic application
    pub kind: FixKind,
    /// Ordered source edits composing this fix
    pub edits: Vec<LintEdit>,
}

impl LintFix {
    /// Creates a lint fix with `title`, safety `kind`, and `edits`
    #[must_use]
    pub fn new(title: impl Into<String>, kind: FixKind, edits: Vec<LintEdit>) -> Self {
        Self {
            title: title.into(),
            kind,
            edits,
        }
    }
}

/// Raw finding produced by a lint rule prior to config severity, override, and directive filtering
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawLint {
    /// Canonical rule name
    pub rule: &'static str,
    /// 1-based inclusive start position
    pub pos: Pos,
    /// 1-based exclusive end position
    pub end: Pos,
    /// Diagnostic message text
    pub message: String,
    /// Optional remediation hint
    pub hint: Option<String>,
    /// Whether the flagged code is unnecessary
    pub unnecessary: bool,
    /// Optional proposed autofix
    pub fix: Option<LintFix>,
}

impl RawLint {
    /// Creates a raw finding with no hint, autofix, or unnecessary flag
    #[must_use]
    pub fn new(rule: &'static str, pos: Pos, end: Pos, message: impl Into<String>) -> Self {
        Self {
            rule,
            pos,
            end,
            message: message.into(),
            hint: None,
            unnecessary: false,
            fix: None,
        }
    }

    /// Attaches a remediation hint to this finding
    #[must_use]
    pub fn with_hint(mut self, hint: impl Into<String>) -> Self {
        self.hint = Some(hint.into());
        self
    }

    /// Attaches an autofix to this finding
    #[must_use]
    pub fn with_fix(mut self, fix: LintFix) -> Self {
        self.fix = Some(fix);
        self
    }

    /// Marks this finding as flagging unnecessary code
    #[must_use]
    pub const fn mark_unnecessary(mut self) -> Self {
        self.unnecessary = true;
        self
    }
}

/// Context passed to AST and trivia lint rules
#[derive(Debug)]
pub struct AstLintContext<'a> {
    /// Parsed AST file being linted
    pub file: &'a File,
    /// Full source text matching `file` and `line_index`
    pub text: &'a str,
    /// Lexed tokens including newlines and EOF
    pub tokens: &'a [Token],
    /// Extracted line and block comments
    pub comments: &'a [Comment],
    /// Line-offset index for `text`
    pub line_index: &'a LineIndex,
    /// Relative path used for path-aware rules
    pub file_path: &'a str,
    /// Lines past `user_line_count` come from `derives Shape` generation and are skipped
    pub user_line_count: i32,
}

impl<'a> AstLintContext<'a> {
    /// Returns the expression node stored at `id`
    #[inline]
    #[must_use]
    pub fn expr(&self, id: ExprId) -> &'a Expr {
        &self.file.arena[id]
    }

    /// Returns the statement node stored at `id`
    #[inline]
    #[must_use]
    pub fn stmt(&self, id: StmtId) -> &'a Stmt {
        &self.file.arena[id]
    }

    /// Returns the pattern node stored at `id`
    #[inline]
    #[must_use]
    pub fn pattern(&self, id: PatId) -> &'a Pattern {
        &self.file.arena[id]
    }

    /// Returns `true` when `pos` lies on a user-written line within `1..=self.user_line_count`
    #[must_use]
    pub const fn is_user_pos(&self, pos: Pos) -> bool {
        pos.line >= 1 && pos.line <= self.user_line_count
    }

    /// Returns the source slice between `start` and `end`, or `""` when `start >= end`
    #[must_use]
    pub fn slice_between(&self, start: Pos, end: Pos) -> &'a str {
        let from = self.line_index.pos_to_offset(self.text, start);
        let to = self.line_index.pos_to_offset(self.text, end);
        if from >= to { "" } else { &self.text[from..to] }
    }

    /// Returns `true` if any comment falls entirely within `start..=end`
    #[must_use]
    pub fn has_comment_between(&self, start: Pos, end: Pos) -> bool {
        let start_key = (start.line, start.column);
        let end_key = (end.line, end.column);
        self.comments.iter().any(|comment| {
            let c_start = (comment.pos.line, comment.pos.column);
            let c_end = (comment.end.line, comment.end.column);
            c_start >= start_key && c_end <= end_key
        })
    }

    /// Returns the first line comment starting on 1-based `line`, if any
    #[must_use]
    pub fn line_comment_on(&self, line: i32) -> Option<&'a Comment> {
        self.comments
            .iter()
            .find(|comment| comment.kind == CommentKind::Line && comment.pos.line == line)
    }

    /// Binary-searches `self.tokens` for the token starting at `pos`
    #[must_use]
    pub fn token_index_at(&self, pos: Pos) -> Option<usize> {
        let target = (pos.line, pos.column);
        self.tokens
            .binary_search_by_key(&target, |token| (token.line, token.column))
            .ok()
    }

    /// Returns the index of the non-newline token ending at `end_pos` at or after `min_idx`, falling back to clamped `min_idx`
    #[must_use]
    pub fn token_index_ending_at(&self, end_pos: Pos, min_idx: usize) -> usize {
        if self.tokens.is_empty() {
            return 0;
        }
        let target = (end_pos.line, end_pos.column);
        let pos_idx = self
            .tokens
            .partition_point(|tok| (tok.end_line, tok.end_column) < target);
        let clamped_min = min_idx.min(self.tokens.len() - 1);
        let mut scan = pos_idx.max(clamped_min);
        while let Some(tok) = self.tokens.get(scan) {
            if (tok.end_line, tok.end_column) == target && tok.kind != TokenKind::TokNewline {
                return scan;
            }
            if (tok.line, tok.column) >= target {
                break;
            }
            scan += 1;
        }
        clamped_min
    }

    /// Returns the token starting at `pos`, if present
    #[must_use]
    pub fn token_at(&self, pos: Pos) -> Option<&'a Token> {
        self.token_index_at(pos).map(|idx| &self.tokens[idx])
    }

    /// Returns the exclusive end position of the token starting at `pos`, checking template token facts as fallback
    #[must_use]
    pub fn token_end_at(&self, pos: Pos) -> Option<Pos> {
        self.token_at(pos)
            .map(|token| Pos {
                line: token.end_line,
                column: token.end_column,
            })
            .or_else(|| self.file.facts.template_token_ends.get(&pos).copied())
    }

    /// Returns the exclusive end position of the first `closing` token at or after `after_pos`
    #[must_use]
    pub fn find_closing_after(&self, after_pos: Pos, closing: Symbol) -> Option<Pos> {
        let idx = self
            .tokens
            .partition_point(|tok| (tok.line, tok.column) < (after_pos.line, after_pos.column));
        for tok in &self.tokens[idx..] {
            if tok.kind == TokenKind::TokNewline {
                continue;
            }
            if tok.symbol == closing {
                return Some(Pos {
                    line: tok.end_line,
                    column: tok.end_column,
                });
            }
            if tok.kind == TokenKind::TokEof {
                break;
            }
        }
        None
    }

    fn prev_non_newline_pos(&self, pos: Pos) -> Option<Pos> {
        let idx = self.token_index_at(pos)?;
        let mut scan = idx;
        while scan > 0 {
            scan -= 1;
            let tok = &self.tokens[scan];
            if tok.kind != TokenKind::TokNewline {
                return Some(Pos {
                    line: tok.line,
                    column: tok.column,
                });
            }
        }
        None
    }

    /// Returns the exclusive end position of the delimiter matching `close` starting from `start_from`
    #[must_use]
    pub fn matching_delimiter_end(&self, start_from: Pos, close: Symbol) -> Option<Pos> {
        let start_key = (start_from.line, start_from.column);
        let mut idx = self
            .tokens
            .partition_point(|token| (token.line, token.column) < start_key);
        let open = match close {
            Symbol::RightParen => Some(Symbol::LeftParen),
            Symbol::RightBracket => Some(Symbol::LeftBracket),
            Symbol::RightBrace => Some(Symbol::LeftBrace),
            _ => None,
        }?;
        while idx < self.tokens.len() {
            let tok = &self.tokens[idx];
            let is_open = tok.symbol == open
                || (close == Symbol::RightBracket && tok.symbol == Symbol::HashBracket);
            if is_open {
                let mut depth = 1_usize;
                let mut scan = idx + 1;
                while scan < self.tokens.len() {
                    let inner = &self.tokens[scan];
                    if inner.symbol == open
                        || (close == Symbol::RightBracket && inner.symbol == Symbol::HashBracket)
                    {
                        depth += 1;
                    } else if inner.symbol == close {
                        depth -= 1;
                        if depth == 0 {
                            return Some(Pos {
                                line: inner.end_line,
                                column: inner.end_column,
                            });
                        }
                    }
                    scan += 1;
                }
                return None;
            }
            idx += 1;
        }
        None
    }

    /// Returns the end position of 1-based `line` before any trailing `\r` or `\n`
    #[must_use]
    pub fn line_end(&self, line: i32) -> Pos {
        let idx = usize::try_from(line - 1).unwrap_or(0);
        let range = self.line_index.line_range(idx);
        let start = range.start;
        let end = start + self.text[range].trim_end_matches('\r').len();
        self.line_index.offset_to_pos(self.text, end)
    }

    /// Returns the exclusive end position of `block`, handling synthetic brace-less `if`/`else` blocks
    #[must_use]
    pub fn block_end(&self, block: &Block) -> Pos {
        if self
            .token_at(block.pos)
            .is_some_and(|tok| tok.symbol == Symbol::LeftBrace)
        {
            return self
                .matching_delimiter_end(block.pos, Symbol::RightBrace)
                .unwrap_or(block.end);
        }
        // Ternary and inline `if ... else ...` wrap an `IfStmt` inside a synthetic block without `{}`
        if let [stmt_id] = block.statements.as_slice()
            && let Stmt::IfStmt(if_data) = self.stmt(*stmt_id)
        {
            let mut current = if_data.or_else;
            while let Some(else_id) = current {
                match self.stmt(else_id) {
                    Stmt::IfStmt(else_data) => current = else_data.or_else,
                    Stmt::BlockStmt(else_block) => {
                        if let [ret_id] = else_block.statements.as_slice()
                            && let Stmt::ReturnStmt {
                                value: Some(else_expr),
                                ..
                            } = self.stmt(*ret_id)
                            && self
                                .token_at(else_block.pos)
                                .is_none_or(|tok| tok.symbol != Symbol::LeftBrace)
                        {
                            return self.expr_end(*else_expr);
                        }
                        return self.block_end(else_block);
                    }
                    _ => break,
                }
            }
        }
        block.end
    }

    /// Returns the inclusive start position of `expr_id`, including leading grouping parentheses on compound expressions
    #[must_use]
    pub fn expr_start(&self, expr_id: ExprId) -> Pos {
        stacker::maybe_grow(STACK_RED_ZONE, STACK_GROW_SIZE, || {
            match self.expr(expr_id) {
                Expr::BinaryExpr { pos, left, .. }
                | Expr::IsExpr {
                    pos, subject: left, ..
                }
                | Expr::IndexExpr {
                    pos, target: left, ..
                } => self.expr_span_before_op(*left, *pos).0,
                Expr::CallExpr { pos, data, .. } => self.expr_span_before_op(data.callee, *pos).0,
                Expr::FieldExpr { pos, target, .. } => {
                    let pivot = self.prev_non_newline_pos(*pos).unwrap_or(*pos);
                    self.expr_span_before_op(*target, pivot).0
                }
                other => other.pos(),
            }
        })
    }

    /// Returns the exclusive end position of `expr_id` using token positions and AST facts
    #[must_use]
    pub fn expr_end(&self, expr_id: ExprId) -> Pos {
        stacker::maybe_grow(STACK_RED_ZONE, STACK_GROW_SIZE, || {
            let facts = &self.file.facts;
            match self.expr(expr_id) {
                Expr::StringLit { end, .. } => *end,
                Expr::Ident { id, pos, name } => {
                    let start = facts.name_positions.get(id).copied().unwrap_or(*pos);
                    self.token_end_at(start)
                        .unwrap_or_else(|| pos_after_chars(start, name))
                }
                Expr::IntLit { pos, text, .. } | Expr::FloatLit { pos, text, .. } => self
                    .token_end_at(*pos)
                    .unwrap_or_else(|| pos_after_chars(*pos, text)),
                Expr::BoolLit { pos, value, .. } => self.token_end_at(*pos).unwrap_or_else(|| {
                    pos_after_chars(*pos, if *value { "true" } else { "false" })
                }),
                Expr::CharLit { pos, .. } => self
                    .token_end_at(*pos)
                    .unwrap_or_else(|| char_literal_end(self.line_index, self.text, *pos)),
                Expr::FieldExpr { pos, name, .. } => self
                    .token_end_at(*pos)
                    .unwrap_or_else(|| pos_after_chars(*pos, name)),
                Expr::TemplateLit { pos, .. } | Expr::TemplateParts { pos, .. } => {
                    self.token_end_at(*pos).unwrap_or(*pos)
                }
                Expr::CallExpr { id, pos, data } => facts
                    .call_ends
                    .get(id)
                    .copied()
                    .or_else(|| self.matching_delimiter_end(*pos, Symbol::RightParen))
                    .unwrap_or_else(|| self.expr_end(data.callee)),
                Expr::IndexExpr { pos, index, .. } => self
                    .matching_delimiter_end(*pos, Symbol::RightBracket)
                    .or_else(|| {
                        let inner_end = self.expr_end(*index);
                        self.find_closing_after(inner_end, Symbol::RightBracket)
                    })
                    .unwrap_or_else(|| self.expr_end(*index)),
                Expr::ArrayLit { pos, .. } => self
                    .matching_delimiter_end(*pos, Symbol::RightBracket)
                    .unwrap_or(*pos),
                Expr::MapLit { pos, .. }
                | Expr::StructLit { pos, .. }
                | Expr::MatchExpr { pos, .. } => self
                    .matching_delimiter_end(*pos, Symbol::RightBrace)
                    .unwrap_or(*pos),
                Expr::BlockExpr { block, .. } => self.block_end(block),
                Expr::BinaryExpr { pos, right, .. } => self.expr_span_after_op(*pos, *right).1,
                Expr::IsExpr { pattern, .. } => self.pattern_end(*pattern),
                Expr::UnaryExpr { pos, operand, .. } | Expr::AwaitExpr { pos, operand, .. } => {
                    self.expr_span_after_op(*pos, *operand).1
                }
                Expr::AsyncExpr { body, .. } => self.expr_end(*body),
                Expr::ArrowExpr { pos, data, .. } => data.block.as_ref().map_or_else(
                    || data.body.map_or(*pos, |body_expr| self.expr_end(body_expr)),
                    |body_block| self.block_end(body_block),
                ),
            }
        })
    }

    /// Returns `(start, end)` spanning `expr_id`
    #[must_use]
    pub fn expr_span(&self, expr_id: ExprId) -> (Pos, Pos) {
        (self.expr_start(expr_id), self.expr_end(expr_id))
    }

    /// Returns the exclusive end position of `inner`, extending through any unmatched closing parentheses immediately following it
    #[must_use]
    pub fn expr_end_wrapping_parens(&self, inner: ExprId) -> Pos {
        let inner_start = self.expr_start(inner);
        let inner_end = self.expr_end(inner);
        let Some(start_idx) = self.token_index_at(inner_start) else {
            return inner_end;
        };
        let end_idx = self.token_index_ending_at(inner_end, start_idx);
        let mut open_parens = 0_i32;
        for tok in &self.tokens[start_idx..=end_idx] {
            match tok.symbol {
                Symbol::LeftParen => open_parens += 1,
                Symbol::RightParen => open_parens -= 1,
                _ => {}
            }
        }
        if open_parens <= 0 {
            return inner_end;
        }
        let mut remaining = open_parens;
        for tok in &self.tokens[end_idx + 1..] {
            if tok.kind == TokenKind::TokNewline {
                continue;
            }
            if tok.symbol == Symbol::RightParen {
                remaining -= 1;
                if remaining == 0 {
                    return Pos {
                        line: tok.end_line,
                        column: tok.end_column,
                    };
                }
            } else {
                break;
            }
        }
        inner_end
    }

    /// Returns the span of the operand immediately preceding the operator at `op_pos`, including enclosing parentheses
    #[must_use]
    pub fn expr_span_before_op(&self, expr_id: ExprId, op_pos: Pos) -> (Pos, Pos) {
        let fallback_start = self.expr_start(expr_id);
        let fallback_end = self.expr_end(expr_id);
        let Some(op_idx) = self.token_index_at(op_pos) else {
            return (fallback_start, fallback_end);
        };
        if op_idx == 0 {
            return (fallback_start, fallback_end);
        }
        let mut lhs_end_idx = op_idx;
        while lhs_end_idx > 0 {
            lhs_end_idx -= 1;
            if self.tokens[lhs_end_idx].kind != TokenKind::TokNewline {
                break;
            }
        }
        let lhs_end_tok = &self.tokens[lhs_end_idx];
        let lhs_end = Pos {
            line: lhs_end_tok.end_line,
            column: lhs_end_tok.end_column,
        };
        let Some(inner_start_idx) = self.token_index_at(fallback_start) else {
            return (fallback_start, lhs_end);
        };
        if inner_start_idx > lhs_end_idx {
            return (fallback_start, lhs_end);
        }
        let mut unmatched_close = 0_i32;
        for tok in self.tokens[inner_start_idx..=lhs_end_idx].iter().rev() {
            match tok.symbol {
                Symbol::RightParen => unmatched_close += 1,
                Symbol::LeftParen => unmatched_close -= 1,
                _ => {}
            }
        }
        let mut start_idx = inner_start_idx;
        while unmatched_close > 0 && start_idx > 0 {
            let mut prev = start_idx - 1;
            while prev > 0 && self.tokens[prev].kind == TokenKind::TokNewline {
                prev -= 1;
            }
            if self.tokens[prev].symbol == Symbol::LeftParen {
                start_idx = prev;
                unmatched_close -= 1;
            } else {
                break;
            }
        }
        let start_tok = &self.tokens[start_idx];
        (
            Pos {
                line: start_tok.line,
                column: start_tok.column,
            },
            lhs_end,
        )
    }

    /// Returns the span of the operand immediately following the operator at `op_pos`, including closing parentheses
    #[must_use]
    pub fn expr_span_after_op(&self, op_pos: Pos, expr_id: ExprId) -> (Pos, Pos) {
        let fallback_start = self.expr_start(expr_id);
        let fallback_end = self.expr_end(expr_id);
        let Some(op_idx) = self.token_index_at(op_pos) else {
            return (fallback_start, fallback_end);
        };
        let mut rhs_start_idx = op_idx + 1;
        while let Some(tok) = self.tokens.get(rhs_start_idx) {
            if tok.kind != TokenKind::TokNewline {
                break;
            }
            rhs_start_idx += 1;
        }
        let Some(start_tok) = self.tokens.get(rhs_start_idx) else {
            return (fallback_start, fallback_end);
        };
        let rhs_start = Pos {
            line: start_tok.line,
            column: start_tok.column,
        };
        let end_idx = self.token_index_ending_at(fallback_end, rhs_start_idx);
        let mut unmatched_open = 0_i32;
        for tok in &self.tokens[rhs_start_idx..=end_idx] {
            match tok.symbol {
                Symbol::LeftParen => unmatched_open += 1,
                Symbol::RightParen => unmatched_open -= 1,
                _ => {}
            }
        }
        let mut final_end = fallback_end;
        let mut scan = end_idx + 1;
        while unmatched_open > 0 {
            let Some(tok) = self.tokens.get(scan) else {
                break;
            };
            if tok.kind == TokenKind::TokNewline {
                scan += 1;
                continue;
            }
            if tok.symbol == Symbol::RightParen {
                unmatched_open -= 1;
                final_end = Pos {
                    line: tok.end_line,
                    column: tok.end_column,
                };
                scan += 1;
            } else {
                break;
            }
        }
        (rhs_start, final_end)
    }

    /// Returns the exclusive end position of `pattern_id`
    #[must_use]
    pub fn pattern_end(&self, pattern_id: PatId) -> Pos {
        stacker::maybe_grow(STACK_RED_ZONE, STACK_GROW_SIZE, || {
            let pattern = self.pattern(pattern_id);
            match pattern {
                Pattern::PatWildcard { pos, .. } => self.token_end_at(*pos).unwrap_or(Pos {
                    line: pos.line,
                    column: pos.column + 1,
                }),
                Pattern::PatName { pos, name, .. } => self
                    .token_end_at(*pos)
                    .unwrap_or_else(|| pos_after_chars(*pos, name)),
                Pattern::PatCtor { pos, data, .. } => {
                    if data.bare && data.arguments.is_empty() {
                        if !data.enum_name.is_empty() {
                            let start_key = (pos.line, pos.column);
                            let dots = data.enum_name.split('.').count();
                            let start_idx = self
                                .tokens
                                .partition_point(|token| (token.line, token.column) < start_key);
                            if let Some(ctor_tok) = self.tokens.get(start_idx + dots * 2) {
                                return Pos {
                                    line: ctor_tok.end_line,
                                    column: ctor_tok.end_column,
                                };
                            }
                        }
                        self.token_end_at(*pos)
                            .unwrap_or_else(|| pos_after_chars(*pos, &data.name))
                    } else {
                        self.matching_delimiter_end(*pos, Symbol::RightParen)
                            .or_else(|| {
                                let inner_end = data
                                    .arguments
                                    .last()
                                    .map_or(*pos, |last| self.pattern_end(*last));
                                self.find_closing_after(inner_end, Symbol::RightParen)
                            })
                            .unwrap_or(*pos)
                    }
                }
                Pattern::PatStruct { pos, .. } => self
                    .matching_delimiter_end(*pos, Symbol::RightBrace)
                    .unwrap_or(*pos),
                Pattern::PatTuple { pos, .. } | Pattern::PatArray { pos, .. } => self
                    .matching_delimiter_end(*pos, Symbol::RightBracket)
                    .unwrap_or(*pos),
                Pattern::PatLit { literal, .. } => self.expr_end(*literal),
                Pattern::PatOr { alternatives, .. } => alternatives
                    .last()
                    .map_or_else(|| pattern.pos(), |last| self.pattern_end(*last)),
                Pattern::PatCompare { bound, .. } => self.expr_end(*bound),
            }
        })
    }
}

fn pos_after_chars(pos: Pos, text: &str) -> Pos {
    Pos {
        line: pos.line,
        column: pos.column + i32::try_from(text.chars().count()).unwrap_or(1),
    }
}

fn char_literal_end(line_index: &LineIndex, text: &str, pos: Pos) -> Pos {
    let start = line_index.pos_to_offset(text, pos);
    let Some(rest) = text.get(start..) else {
        return pos;
    };
    let mut chars = rest.char_indices();
    if chars.next().is_none_or(|(_, ch)| ch != '\'') {
        return pos;
    }
    let mut escaped = false;
    for (idx, ch) in chars {
        if escaped {
            escaped = false;
        } else if ch == '\\' {
            escaped = true;
        } else if ch == '\'' {
            return line_index.offset_to_pos(text, start + idx + 1);
        }
    }
    Pos {
        line: pos.line,
        column: pos.column + 3,
    }
}

/// Optional checked-module context available when `typeAware` checking ran
#[derive(Clone, Copy)]
pub struct SemanticContext<'a> {
    /// Type checker holding checked body info for the module
    pub checker: &'a Checker,
    /// Effect analysis results for the checked package
    pub effects: &'a EffectState,
    /// Source module corresponding to the checked AST
    pub module: &'a SourceModule,
}

impl std::fmt::Debug for SemanticContext<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SemanticContext")
            .field("module", &self.module.path)
            .finish_non_exhaustive()
    }
}

impl<'a> SemanticContext<'a> {
    /// Looks up the inferred type recorded for `node_id` in `body`
    #[must_use]
    pub fn find_node_type(body: &'a BodyInfo, node_id: NodeId) -> Option<&'a Type> {
        let slot = check::find_body_slot(body, node_id);
        if slot < 0 {
            None
        } else {
            body.types.get(slot).and_then(Option::as_ref)
        }
    }

    /// Looks up the resolved reference recorded for `node_id` in `body`, returning [`BodyRef::Unresolved`] if absent
    #[must_use]
    pub fn find_body_ref(body: &'a BodyInfo, node_id: NodeId) -> &'a BodyRef {
        let slot = check::find_body_slot(body, node_id);
        if slot < 0 {
            &BodyRef::Unresolved
        } else {
            body.refs.get(slot).unwrap_or(&BodyRef::Unresolved)
        }
    }
}
