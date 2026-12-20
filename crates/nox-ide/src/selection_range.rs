use lsp_types::{Position, SelectionRange};
use nox_syntax::arena::{ExprId, PatId, StmtId};
use nox_syntax::ast::{
    Block, Decl, Expr, File, ImportDecl, MatchArm, Pattern, Pos, Stmt, TypeExpr,
};
use nox_syntax::lexer::{Symbol, Token, TokenKind};
use nox_syntax::line_index::{LineIndex, PositionEncoding};
use rustc_hash::FxHashMap;

use crate::{convert, folding, symbols};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Span {
    start: Pos,
    end: Pos,
}

impl Span {
    fn contains(self, pos: Pos) -> bool {
        self.start <= pos && pos <= self.end
    }
}

struct SyntaxSpans<'a> {
    file: &'a File,
    tokens: &'a [Token],
    opener_ends: FxHashMap<Pos, Pos>,
}

impl<'a> SyntaxSpans<'a> {
    fn new(file: &'a File, tokens: &'a [Token]) -> Self {
        let mut opener_ends = FxHashMap::default();
        let mut stack: Vec<(Symbol, Pos)> = Vec::new();
        for token in tokens {
            match token.symbol {
                Symbol::LeftParen
                | Symbol::LeftBrace
                | Symbol::LeftBracket
                | Symbol::HashBracket => {
                    stack.push((
                        token.symbol,
                        Pos {
                            line: token.line,
                            column: token.column,
                        },
                    ));
                }
                Symbol::RightParen | Symbol::RightBrace | Symbol::RightBracket => {
                    let wanted = token.symbol;
                    if let Some(idx) = stack.iter().rposition(|(open, _)| {
                        matches!(
                            (*open, wanted),
                            (Symbol::LeftParen, Symbol::RightParen)
                                | (Symbol::LeftBrace, Symbol::RightBrace)
                                | (
                                    Symbol::LeftBracket | Symbol::HashBracket,
                                    Symbol::RightBracket
                                )
                        )
                    }) {
                        let (_, open_pos) = stack[idx];
                        stack.truncate(idx);
                        opener_ends.insert(
                            open_pos,
                            Pos {
                                line: token.end_line,
                                column: token.end_column,
                            },
                        );
                    }
                }
                _ => {}
            }
        }
        Self {
            file,
            tokens,
            opener_ends,
        }
    }

    fn token_end(&self, pos: Pos) -> Pos {
        symbols::find_token_end(self.tokens, &self.file.facts.template_token_ends, pos)
    }

    fn delimiter_end_after(&self, start: Pos, open_symbol: Symbol) -> Option<Pos> {
        let idx = symbols::find_first_token_at(self.tokens, start);
        for token in &self.tokens[idx..] {
            if token.symbol == open_symbol
                && let Some(&end) = self.opener_ends.get(&Pos {
                    line: token.line,
                    column: token.column,
                })
            {
                return Some(end);
            }
        }
        None
    }

    fn import_span(&self, import: &ImportDecl) -> Span {
        Span {
            start: import.pos,
            end: folding::import_end_pos(self.tokens, import.pos),
        }
    }

    fn block_span(&self, block: &Block) -> Span {
        let start = block.keyword_pos.unwrap_or(block.pos);
        let end = self.opener_ends.get(&block.pos).copied().unwrap_or(Pos {
            line: block.end.line,
            column: block.end.column + 1,
        });
        Span { start, end }
    }

    fn type_span(&self, ty: &TypeExpr) -> Span {
        if ty.is_func {
            let end = ty
                .result
                .as_ref()
                .map_or_else(|| self.token_end(ty.pos), |res| self.type_span(res).end);
            return Span { start: ty.pos, end };
        }
        if ty.is_tuple
            && let Some(&end) = self.opener_ends.get(&ty.pos)
        {
            return Span { start: ty.pos, end };
        }
        if let Some(last) = ty.arguments.last() {
            let last_end = self.type_span(last).end;
            return Span {
                start: ty.pos,
                end: Pos {
                    line: last_end.line,
                    column: last_end.column + 1,
                },
            };
        }
        if !ty.typeof_name.is_empty() {
            let idx = symbols::find_first_token_at(self.tokens, ty.pos);
            if let Some(name_tok) = self.tokens.get(idx + 1) {
                return Span {
                    start: ty.pos,
                    end: Pos {
                        line: name_tok.end_line,
                        column: name_tok.end_column,
                    },
                };
            }
        }
        Span {
            start: ty.pos,
            end: self.token_end(ty.pos),
        }
    }

    fn expr_span(&self, expr_id: ExprId) -> Span {
        match &self.file.arena[expr_id] {
            Expr::StringLit { pos, end, .. } => Span {
                start: *pos,
                end: *end,
            },
            Expr::IntLit { pos, .. }
            | Expr::FloatLit { pos, .. }
            | Expr::CharLit { pos, .. }
            | Expr::BoolLit { pos, .. }
            | Expr::TemplateLit { pos, .. }
            | Expr::TemplateParts { pos, .. }
            | Expr::Ident { pos, .. } => Span {
                start: *pos,
                end: self.token_end(*pos),
            },
            Expr::FieldExpr {
                target, pos, name, ..
            } => Span {
                start: self.expr_span(*target).start,
                end: symbols::pos_plus_chars(*pos, name),
            },
            Expr::IndexExpr { target, pos, .. } => Span {
                start: self.expr_span(*target).start,
                end: self
                    .opener_ends
                    .get(pos)
                    .copied()
                    .unwrap_or_else(|| self.token_end(*pos)),
            },
            Expr::CallExpr { id, pos, data } => {
                let end = self
                    .file
                    .facts
                    .call_ends
                    .get(id)
                    .copied()
                    .or_else(|| self.opener_ends.get(pos).copied())
                    .unwrap_or_else(|| self.token_end(*pos));
                Span {
                    start: self.expr_span(data.callee).start,
                    end,
                }
            }
            Expr::UnaryExpr { pos, operand, .. }
            | Expr::AwaitExpr { pos, operand, .. }
            | Expr::AsyncExpr {
                pos, body: operand, ..
            } => Span {
                start: *pos,
                end: self.expr_span(*operand).end,
            },
            Expr::BinaryExpr { left, right, .. } => Span {
                start: self.expr_span(*left).start,
                end: self.expr_span(*right).end,
            },
            Expr::IsExpr {
                subject, pattern, ..
            } => Span {
                start: self.expr_span(*subject).start,
                end: self.pattern_span(*pattern).end,
            },
            Expr::MapLit { pos, .. } | Expr::StructLit { pos, .. } => Span {
                start: *pos,
                end: self
                    .delimiter_end_after(*pos, Symbol::LeftBrace)
                    .unwrap_or_else(|| self.token_end(*pos)),
            },
            Expr::MatchExpr { pos, data, .. } => {
                let after = self.expr_span(data.subject).end;
                Span {
                    start: *pos,
                    end: self
                        .delimiter_end_after(after, Symbol::LeftBrace)
                        .unwrap_or_else(|| self.token_end(*pos)),
                }
            }
            Expr::ArrayLit { pos, .. } => Span {
                start: *pos,
                end: self
                    .opener_ends
                    .get(pos)
                    .copied()
                    .unwrap_or_else(|| self.token_end(*pos)),
            },
            Expr::BlockExpr { block, .. } => self.block_span(block),
            Expr::ArrowExpr { pos, data, .. } => {
                let end = data
                    .block
                    .as_ref()
                    .map(|b| self.block_span(b).end)
                    .or_else(|| data.body.map(|expr| self.expr_span(expr).end))
                    .unwrap_or_else(|| self.token_end(*pos));
                Span { start: *pos, end }
            }
        }
    }

    fn pattern_span(&self, pat_id: PatId) -> Span {
        let pattern = &self.file.arena[pat_id];
        match pattern {
            Pattern::PatWildcard { pos, .. } | Pattern::PatName { pos, .. } => Span {
                start: *pos,
                end: self.token_end(*pos),
            },
            Pattern::PatCtor { pos, data, .. } => {
                if data.bare {
                    Span {
                        start: *pos,
                        end: self.token_end(*pos),
                    }
                } else {
                    let end = self
                        .delimiter_end_after(*pos, Symbol::LeftParen)
                        .or_else(|| data.arguments.last().map(|&arg| self.pattern_span(arg).end))
                        .unwrap_or_else(|| self.token_end(*pos));
                    Span { start: *pos, end }
                }
            }
            Pattern::PatStruct { pos, .. } => Span {
                start: *pos,
                end: self
                    .opener_ends
                    .get(pos)
                    .copied()
                    .unwrap_or_else(|| self.token_end(*pos)),
            },
            Pattern::PatTuple { pos, .. } | Pattern::PatArray { pos, .. } => Span {
                start: *pos,
                end: self
                    .opener_ends
                    .get(pos)
                    .copied()
                    .unwrap_or_else(|| self.token_end(*pos)),
            },
            Pattern::PatLit { literal, .. } => self.expr_span(*literal),
            Pattern::PatOr { alternatives, .. } => {
                match (alternatives.first(), alternatives.last()) {
                    (Some(&first), Some(&last)) => Span {
                        start: self.pattern_span(first).start,
                        end: self.pattern_span(last).end,
                    },
                    _ => Span {
                        start: pattern.pos(),
                        end: self.token_end(pattern.pos()),
                    },
                }
            }
            Pattern::PatCompare { pos, bound, .. } => Span {
                start: *pos,
                end: self.expr_span(*bound).end,
            },
        }
    }

    fn stmt_span(&self, stmt_id: StmtId) -> Span {
        let stmt = &self.file.arena[stmt_id];
        match stmt {
            Stmt::BlockStmt(block) => self.block_span(block),
            Stmt::VarStmt(data) => Span {
                start: data.pos,
                end: self.expr_span(data.value).end,
            },
            Stmt::AssignStmt { pos, value, .. } => Span {
                start: *pos,
                end: self.expr_span(*value).end,
            },
            Stmt::CompoundAssignStmt {
                pos,
                operator,
                value,
                ..
            } => {
                if matches!(operator.as_str(), "++" | "--") {
                    let end = self.expr_span(*value).end;
                    Span {
                        start: *pos,
                        end: Pos {
                            line: end.line,
                            column: end.column + 2,
                        },
                    }
                } else {
                    Span {
                        start: *pos,
                        end: self.expr_span(*value).end,
                    }
                }
            }
            Stmt::ExprStmt { expression, .. } => self.expr_span(*expression),
            Stmt::ReturnStmt { pos, value } => Span {
                start: *pos,
                end: value.map_or_else(|| self.token_end(*pos), |v| self.expr_span(v).end),
            },
            Stmt::IfStmt(data) => {
                let end = data.or_else.map_or_else(
                    || self.block_span(&data.then).end,
                    |or_else| self.stmt_span(or_else).end,
                );
                Span {
                    start: data.pos,
                    end,
                }
            }
            Stmt::WhileStmt(data) => Span {
                start: data.pos,
                end: self.block_span(&data.body).end,
            },
            Stmt::CForStmt(data) => Span {
                start: data.pos,
                end: self.block_span(&data.body).end,
            },
            Stmt::ForStmt(data) => Span {
                start: data.pos,
                end: self.block_span(&data.body).end,
            },
            Stmt::YieldStmt(data) => Span {
                start: stmt.pos(),
                end: self.expr_span(data.value).end,
            },
            Stmt::BreakStmt { pos, label } | Stmt::ContinueStmt { pos, label } => {
                let end = if label.is_empty() {
                    self.token_end(*pos)
                } else {
                    symbols::pos_plus_chars(self.token_end(*pos), label)
                };
                Span { start: *pos, end }
            }
        }
    }

    fn collect_in_type(&self, ty: &TypeExpr, cursor: Pos, spans: &mut Vec<Span>) {
        let span = self.type_span(ty);
        if !span.contains(cursor) {
            return;
        }
        spans.push(span);
        for arg in &ty.arguments {
            self.collect_in_type(arg, cursor, spans);
        }
        if let Some(res) = &ty.result {
            self.collect_in_type(res, cursor, spans);
        }
    }

    fn collect_in_pattern(&self, pat_id: PatId, cursor: Pos, spans: &mut Vec<Span>) {
        let span = self.pattern_span(pat_id);
        if !span.contains(cursor) {
            return;
        }
        spans.push(span);
        match &self.file.arena[pat_id] {
            Pattern::PatCtor { data, .. } => {
                for &arg in &data.arguments {
                    self.collect_in_pattern(arg, cursor, spans);
                }
            }
            Pattern::PatTuple { arguments, .. } => {
                for &arg in arguments {
                    self.collect_in_pattern(arg, cursor, spans);
                }
            }
            Pattern::PatStruct { fields, .. } => {
                for field in fields {
                    self.collect_in_pattern(field.pattern, cursor, spans);
                }
            }
            Pattern::PatArray { elements, rest, .. } => {
                for &elem in elements {
                    self.collect_in_pattern(elem, cursor, spans);
                }
                if let Some(rest_pat) = *rest {
                    self.collect_in_pattern(rest_pat, cursor, spans);
                }
            }
            Pattern::PatLit { literal, .. } => self.collect_in_expr(*literal, cursor, spans),
            Pattern::PatOr { alternatives, .. } => {
                for &alt in alternatives {
                    self.collect_in_pattern(alt, cursor, spans);
                }
            }
            Pattern::PatCompare { bound, .. } => self.collect_in_expr(*bound, cursor, spans),
            Pattern::PatWildcard { .. } | Pattern::PatName { .. } => {}
        }
    }

    fn collect_in_arm(&self, arm: &MatchArm, cursor: Pos, spans: &mut Vec<Span>) {
        let end = arm
            .block
            .as_ref()
            .map(|b| self.block_span(b).end)
            .or_else(|| arm.body.map(|e| self.expr_span(e).end))
            .unwrap_or(arm.next);
        let span = Span {
            start: arm.pos,
            end,
        };
        if !span.contains(cursor) {
            return;
        }
        spans.push(span);
        self.collect_in_pattern(arm.pattern, cursor, spans);
        if let Some(guard) = arm.guard {
            self.collect_in_expr(guard, cursor, spans);
        }
        if let Some(body) = arm.body {
            self.collect_in_expr(body, cursor, spans);
        }
        if let Some(block) = &arm.block {
            self.collect_in_block(block, cursor, spans);
        }
    }

    fn collect_in_expr(&self, expr_id: ExprId, cursor: Pos, spans: &mut Vec<Span>) {
        let span = self.expr_span(expr_id);
        if !span.contains(cursor) {
            return;
        }
        spans.push(span);
        match &self.file.arena[expr_id] {
            Expr::TemplateLit { parts, .. } => {
                for &part in parts {
                    self.collect_in_expr(part, cursor, spans);
                }
            }
            Expr::FieldExpr { target, .. } => self.collect_in_expr(*target, cursor, spans),
            Expr::IsExpr {
                subject, pattern, ..
            } => {
                self.collect_in_expr(*subject, cursor, spans);
                self.collect_in_pattern(*pattern, cursor, spans);
            }
            Expr::IndexExpr { target, index, .. } => {
                self.collect_in_expr(*target, cursor, spans);
                self.collect_in_expr(*index, cursor, spans);
            }
            Expr::MapLit { data, .. } => {
                for ty in &data.type_arguments {
                    self.collect_in_type(ty, cursor, spans);
                }
                for &key in &data.keys {
                    self.collect_in_expr(key, cursor, spans);
                }
                for &val in &data.values {
                    self.collect_in_expr(val, cursor, spans);
                }
            }
            Expr::CallExpr { data, .. } => {
                self.collect_in_expr(data.callee, cursor, spans);
                for ty in &data.type_arguments {
                    self.collect_in_type(ty, cursor, spans);
                }
                for arg in &data.arguments {
                    self.collect_in_expr(arg.value, cursor, spans);
                }
            }
            Expr::UnaryExpr { operand, .. } | Expr::AwaitExpr { operand, .. } => {
                self.collect_in_expr(*operand, cursor, spans);
            }
            Expr::BinaryExpr { left, right, .. } => {
                self.collect_in_expr(*left, cursor, spans);
                self.collect_in_expr(*right, cursor, spans);
            }
            Expr::StructLit { data, .. } => {
                for ty in &data.type_arguments {
                    self.collect_in_type(ty, cursor, spans);
                }
                for field in &data.fields {
                    self.collect_in_expr(field.value, cursor, spans);
                }
                if let Some(rest) = data.spread {
                    self.collect_in_expr(rest, cursor, spans);
                }
            }
            Expr::ArrayLit { elements, .. } => {
                for &elem in elements {
                    self.collect_in_expr(elem, cursor, spans);
                }
            }
            Expr::MatchExpr { data, .. } => {
                self.collect_in_expr(data.subject, cursor, spans);
                for arm in &data.arms {
                    self.collect_in_arm(arm, cursor, spans);
                }
            }
            Expr::BlockExpr { block, .. } => self.collect_in_block(block, cursor, spans),
            Expr::ArrowExpr { data, .. } => {
                for param in &data.parameters {
                    if let Some(ty) = &param.ty {
                        self.collect_in_type(ty, cursor, spans);
                    }
                    if let Some(default) = param.default {
                        self.collect_in_expr(default, cursor, spans);
                    }
                }
                if let Some(res) = &data.result {
                    self.collect_in_type(res, cursor, spans);
                }
                if let Some(body_expr) = data.body {
                    self.collect_in_expr(body_expr, cursor, spans);
                }
                if let Some(body_block) = &data.block {
                    self.collect_in_block(body_block, cursor, spans);
                }
            }
            Expr::AsyncExpr { body, .. } => self.collect_in_expr(*body, cursor, spans),
            Expr::IntLit { .. }
            | Expr::FloatLit { .. }
            | Expr::StringLit { .. }
            | Expr::CharLit { .. }
            | Expr::BoolLit { .. }
            | Expr::TemplateParts { .. }
            | Expr::Ident { .. } => {}
        }
    }

    fn collect_in_stmt(&self, stmt_id: StmtId, cursor: Pos, spans: &mut Vec<Span>) {
        let span = self.stmt_span(stmt_id);
        if !span.contains(cursor) {
            return;
        }
        spans.push(span);
        match &self.file.arena[stmt_id] {
            Stmt::BlockStmt(block) => self.collect_in_block(block, cursor, spans),
            Stmt::VarStmt(data) => {
                if let Some(pat) = data.pattern {
                    self.collect_in_pattern(pat, cursor, spans);
                }
                if let Some(annotation) = &data.ty {
                    self.collect_in_type(annotation, cursor, spans);
                }
                self.collect_in_expr(data.value, cursor, spans);
            }
            Stmt::AssignStmt { target, value, .. }
            | Stmt::CompoundAssignStmt { target, value, .. } => {
                self.collect_in_expr(*target, cursor, spans);
                self.collect_in_expr(*value, cursor, spans);
            }
            Stmt::ExprStmt { expression, .. } => {
                self.collect_in_expr(*expression, cursor, spans);
            }
            Stmt::YieldStmt(data) => {
                self.collect_in_expr(data.value, cursor, spans);
            }
            Stmt::ReturnStmt { value, .. } => {
                if let Some(expr) = *value {
                    self.collect_in_expr(expr, cursor, spans);
                }
            }
            Stmt::IfStmt(data) => {
                self.collect_in_expr(data.condition, cursor, spans);
                self.collect_in_block(&data.then, cursor, spans);
                if let Some(else_stmt) = data.or_else {
                    self.collect_in_stmt(else_stmt, cursor, spans);
                }
            }
            Stmt::WhileStmt(data) => {
                self.collect_in_expr(data.condition, cursor, spans);
                self.collect_in_block(&data.body, cursor, spans);
            }
            Stmt::CForStmt(data) => {
                if let Some(init_stmt) = data.init {
                    self.collect_in_stmt(init_stmt, cursor, spans);
                }
                if let Some(cond) = data.condition {
                    self.collect_in_expr(cond, cursor, spans);
                }
                if let Some(step_stmt) = data.step {
                    self.collect_in_stmt(step_stmt, cursor, spans);
                }
                self.collect_in_block(&data.body, cursor, spans);
            }
            Stmt::ForStmt(data) => {
                self.collect_in_expr(data.iterable, cursor, spans);
                self.collect_in_block(&data.body, cursor, spans);
            }
            Stmt::BreakStmt { .. } | Stmt::ContinueStmt { .. } => {}
        }
    }

    fn collect_in_block(&self, block: &Block, cursor: Pos, spans: &mut Vec<Span>) {
        let span = self.block_span(block);
        if !span.contains(cursor) {
            return;
        }
        spans.push(span);
        for &stmt in &block.statements {
            self.collect_in_stmt(stmt, cursor, spans);
        }
    }

    fn collect_in_func(
        &self,
        func: &nox_syntax::ast::FuncDecl,
        cursor: Pos,
        spans: &mut Vec<Span>,
    ) {
        for param in &func.parameters {
            if let Some(ty) = &param.ty {
                self.collect_in_type(ty, cursor, spans);
            }
            if let Some(default) = param.default {
                self.collect_in_expr(default, cursor, spans);
            }
        }
        if let Some(res) = &func.result {
            self.collect_in_type(res, cursor, spans);
        }
        for &req in &func.requires {
            self.collect_in_expr(req, cursor, spans);
        }
        for &ens in &func.ensures {
            self.collect_in_pattern(ens, cursor, spans);
        }
        if let Some(body) = &func.body {
            self.collect_in_block(body, cursor, spans);
        }
    }

    fn collect_in_decl(&self, index: usize, cursor: Pos, spans: &mut Vec<Span>) {
        let (start, end) = symbols::declaration_range(self.file, self.tokens, index);
        let span = Span { start, end };
        if !span.contains(cursor) {
            return;
        }
        spans.push(span);
        match &self.file.declarations[index] {
            Decl::Func(func) => self.collect_in_func(func, cursor, spans),
            Decl::Const(decl) => {
                if let Some(ty) = &decl.ty {
                    self.collect_in_type(ty, cursor, spans);
                }
                self.collect_in_expr(decl.value, cursor, spans);
            }
            Decl::Struct(decl) => {
                for field in &decl.fields {
                    let field_end = self.type_span(&field.ty).end;
                    let field_span = Span {
                        start: field.pos,
                        end: field
                            .default
                            .map_or(field_end, |def| self.expr_span(def).end),
                    };
                    if field_span.contains(cursor) {
                        spans.push(field_span);
                        self.collect_in_type(&field.ty, cursor, spans);
                        if let Some(default) = field.default {
                            self.collect_in_expr(default, cursor, spans);
                        }
                    }
                }
            }
            Decl::Enum(decl) => {
                for variant in &decl.variants {
                    for field in &variant.fields {
                        self.collect_in_type(&field.ty, cursor, spans);
                    }
                }
            }
            Decl::Distinct(decl) => {
                self.collect_in_type(&decl.base, cursor, spans);
                for &pat in &decl.refinement {
                    self.collect_in_pattern(pat, cursor, spans);
                }
            }
            Decl::Alias(decl) => self.collect_in_type(&decl.body, cursor, spans),
            Decl::Test(decl) => self.collect_in_block(&decl.body, cursor, spans),
            Decl::Trait(decl) => {
                for func in &decl.functions {
                    let func_span = Span {
                        start: func.pos,
                        end: func
                            .result
                            .as_ref()
                            .map_or_else(|| self.token_end(func.pos), |r| self.type_span(r).end),
                    };
                    if func_span.contains(cursor) {
                        spans.push(func_span);
                        self.collect_in_func(func, cursor, spans);
                    }
                }
            }
            Decl::Impl(decl) => {
                self.collect_in_type(&decl.trait_type, cursor, spans);
                self.collect_in_type(&decl.ty, cursor, spans);
                for func in &decl.functions {
                    let end = func
                        .body
                        .as_ref()
                        .map_or(decl.pos, |b| self.block_span(b).end);
                    let func_span = Span {
                        start: func.pos,
                        end,
                    };
                    if func_span.contains(cursor) {
                        spans.push(func_span);
                        self.collect_in_func(func, cursor, spans);
                    }
                }
            }
        }
    }

    fn token_at(&self, offset: usize) -> Option<Span> {
        let mut idx = self.tokens.partition_point(|token| token.end <= offset);
        // Prefer a token starting at `offset`; fall back to a touching token only before whitespace/EOL
        let at_gap = self.tokens.get(idx).is_none_or(|next| {
            matches!(next.kind, TokenKind::TokNewline | TokenKind::TokEof) || next.start > offset
        });
        if at_gap && idx > 0 && self.tokens[idx - 1].end == offset {
            idx -= 1;
        }
        let token = self.tokens.get(idx).filter(|token| {
            !matches!(token.kind, TokenKind::TokNewline | TokenKind::TokEof)
                && token.start <= offset
                && offset <= token.end
        })?;
        Some(Span {
            start: Pos {
                line: token.line,
                column: token.column,
            },
            end: Pos {
                line: token.end_line,
                column: token.end_column,
            },
        })
    }
}

/// Hierarchical syntax selection ranges using an existing [`LineIndex`]
#[must_use]
pub(crate) fn selection_ranges_with_index(
    file: &File,
    tokens: &[Token],
    text: &str,
    line_index: &LineIndex,
    positions: &[Position],
    encoding: PositionEncoding,
) -> Vec<SelectionRange> {
    let syntax_spans = SyntaxSpans::new(file, tokens);
    let file_span = Span {
        start: Pos { line: 1, column: 1 },
        end: line_index.offset_to_pos(text, text.len()),
    };

    positions
        .iter()
        .map(|&position| {
            let cursor = convert::from_lsp_position(line_index, text, position, encoding);
            let offset =
                line_index.lsp_to_offset(text, position.line, position.character, encoding);

            let mut spans = vec![file_span];
            for import in &file.imports {
                let imp_span = syntax_spans.import_span(import);
                if imp_span.contains(cursor) {
                    spans.push(imp_span);
                    for name in &import.names {
                        let name_span = Span {
                            start: name.pos,
                            end: name.end,
                        };
                        if name_span.contains(cursor) {
                            spans.push(name_span);
                        }
                    }
                }
            }
            for decl_idx in 0..file.declarations.len() {
                syntax_spans.collect_in_decl(decl_idx, cursor, &mut spans);
            }
            if let Some(tok_span) = syntax_spans.token_at(offset) {
                spans.push(tok_span);
            }

            let mut parent: Option<Box<SelectionRange>> = None;
            let mut prev_range = None;
            for span in spans {
                let range = convert::to_lsp_range(line_index, text, span.start, span.end, encoding);
                if prev_range == Some(range) {
                    continue;
                }
                prev_range = Some(range);
                parent = Some(Box::new(SelectionRange { range, parent }));
            }
            parent.map_or_else(
                || SelectionRange {
                    range: convert::to_lsp_range(line_index, text, cursor, cursor, encoding),
                    parent: None,
                },
                |boxed| *boxed,
            )
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use lsp_types::Position;
    use nox_db::AnalysisHost;
    use nox_syntax::line_index::PositionEncoding;

    #[test]
    fn expands_selection_from_ident_through_expr_stmt_block_decl_file() {
        let source = "\
export function add(a: int, b: int): int {
  const sum = a + b
  return sum
}
";
        let mut host = AnalysisHost::new();
        host.open_document("file:///tmp/sel.nra", 1, source);
        let snap = host.snapshot();
        let got = crate::selection_ranges(
            &snap,
            "file:///tmp/sel.nra",
            &[Position {
                line: 1,
                character: 14,
            }],
            PositionEncoding::Utf16,
        )
        .expect("ok")
        .expect("some");
        assert_eq!(got.len(), 1, "one cursor position");

        let mut chain = Vec::new();
        let mut cur = Some(&got[0]);
        while let Some(node) = cur {
            chain.push(node.range);
            cur = node.parent.as_deref();
        }
        assert!(
            chain.len() >= 5,
            "expected token -> binary -> var -> block -> decl"
        );
        // Innermost is the `a` identifier token
        assert_eq!(
            chain[0].start,
            Position {
                line: 1,
                character: 14
            },
            "ident start"
        );
        assert_eq!(
            chain[0].end,
            Position {
                line: 1,
                character: 15
            },
            "ident end"
        );
        // Strictly nested outward
        for pair in chain.windows(2) {
            assert!(
                pair[1].start <= pair[0].start && pair[0].end <= pair[1].end,
                "outer range encloses inner range: {pair:?}"
            );
        }

        // Cancelled snapshot propagates Cancelled from nox-ide
        host.change_document("file:///tmp/sel.nra", 2, "export function add() {}");
        assert_eq!(
            crate::selection_ranges(
                &snap,
                "file:///tmp/sel.nra",
                &[Position {
                    line: 0,
                    character: 0
                }],
                PositionEncoding::Utf16
            ),
            Err(nox_db::Cancelled),
            "cancelled snapshot"
        );
    }
}
