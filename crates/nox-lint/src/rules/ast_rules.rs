//! AST and trivia lint rules (`1` through `16`)

use std::borrow::Cow;

use nox_syntax::arena::{AstArena, ExprId, PatId, StmtId};
use nox_syntax::ast::{
    Block, Decl, Expr, FieldInit, FieldPattern, ImportDecl, MatchArm, PatCtorData, Pattern, Pos,
    Stmt, TestDecl,
};
use nox_syntax::fixes;
use nox_syntax::lexer::{Symbol, TokenKind};
use rustc_hash::{FxHashMap, FxHashSet};
use smol_str::SmolStr;

use crate::catalog::{RuleId, SEMANTIC_RULES_MASK};
use crate::config::FixKind;
use crate::rules::semantic::SemanticRules;
use crate::rules::{AstLintContext, LintEdit, LintFix, RawLint, SemanticContext};

const STACK_RED_ZONE: usize = 64 * 1024;
const STACK_GROW_SIZE: usize = 1024 * 1024;

const BINARY_RULES_MASK: u32 = RuleId::NoCompareNegZero.bit()
    | RuleId::Yoda.bit()
    | RuleId::NoSelfCompare.bit()
    | RuleId::PreferStringStartsEndsWith.bit()
    | RuleId::PreferIncludes.bit();

pub(crate) fn check_with_mask(
    ctx: &AstLintContext<'_>,
    semantic: Option<SemanticContext<'_>>,
    mask: u32,
) -> Vec<RawLint> {
    let mut walker = AstWalker::new(ctx, semantic, mask);
    walker.check_file();
    walker.out
}

#[derive(Hash, PartialEq, Eq)]
enum LiteralKey {
    Bool(bool),
    Int(i128),
    RawInt(SmolStr),
    FloatBits(u64),
    String(SmolStr),
    Char(SmolStr),
}

#[derive(Hash, PartialEq, Eq)]
enum MatchArmKey {
    Literal(LiteralKey),
    UnitCtor { enum_name: SmolStr, name: SmolStr },
    Tuple(Vec<Self>),
}

struct AstWalker<'a, 'b> {
    ctx: &'a AstLintContext<'b>,
    mask: u32,
    semantic: Option<SemanticRules<'a, 'b>>,
    out: Vec<RawLint>,
    in_test: bool,
    print_shadow_depth: usize,
}

impl<'a, 'b> AstWalker<'a, 'b> {
    fn new(
        ctx: &'a AstLintContext<'b>,
        semantic_ctx: Option<SemanticContext<'a>>,
        mask: u32,
    ) -> Self {
        let shadowed = (mask & RuleId::NoDebugPrint.bit()) != 0 && file_shadows_print(ctx);
        let semantic = ((mask & SEMANTIC_RULES_MASK) != 0)
            .then(|| SemanticRules::new(ctx, semantic_ctx, mask));
        Self {
            ctx,
            mask,
            semantic,
            out: Vec::new(),
            in_test: false,
            print_shadow_depth: usize::from(shadowed),
        }
    }

    #[inline]
    fn arena(&self) -> &'b AstArena {
        &self.ctx.file.arena
    }

    #[inline]
    const fn rule_enabled(&self, rule: RuleId) -> bool {
        (self.mask & rule.bit()) != 0
    }

    fn check_file(&mut self) {
        if self.rule_enabled(RuleId::NoUselessRename) {
            for import in &self.ctx.file.imports {
                self.check_import(import);
            }
        }
        if let Some(sem) = &self.semantic {
            sem.check_duplicate_imports(&mut self.out);
        }
        if self.rule_enabled(RuleId::TestNoIdenticalTitle)
            || self.rule_enabled(RuleId::TestPreferLowercaseTitle)
        {
            self.check_test_titles();
        }
        for decl in &*self.ctx.file.declarations {
            self.visit_decl(decl);
        }
    }

    fn check_import(&mut self, import: &ImportDecl) {
        for item in &import.names {
            if !self.ctx.is_user_pos(item.pos) {
                continue;
            }
            let name_end = pos_after_chars(item.pos, &item.name);
            if item.name == item.local && item.end != name_end {
                let mut lint = RawLint::new(
                    "no-useless-rename",
                    item.pos,
                    item.end,
                    format!("`{}` is redundantly aliased to itself", item.name),
                )
                .mark_unnecessary();
                if !self.ctx.has_comment_between(name_end, item.end)
                    && self.ctx.slice_between(name_end, item.end).contains("as")
                {
                    lint = lint.with_fix(LintFix::new(
                        format!("remove redundant `as {}` alias", item.local),
                        FixKind::SafeFix,
                        vec![LintEdit::delete(name_end, item.end)],
                    ));
                }
                self.out.push(lint);
            }
        }
    }

    fn check_test_titles(&mut self) {
        let check_identical = self.rule_enabled(RuleId::TestNoIdenticalTitle);
        let check_lowercase = self.rule_enabled(RuleId::TestPreferLowercaseTitle);
        let mut seen: FxHashMap<&str, Pos> = FxHashMap::default();
        for decl in &*self.ctx.file.declarations {
            let Decl::Test(test) = decl else {
                continue;
            };
            if !self.ctx.is_user_pos(test.pos) {
                continue;
            }
            let (title_start, title_end) = find_test_title_span(self.ctx, test.pos);
            if check_identical
                && !test.name.is_empty()
                && seen.insert(test.name.as_str(), test.pos).is_some()
            {
                self.out.push(RawLint::new(
                    "test/no-identical-title",
                    title_start,
                    title_end,
                    format!("duplicate test title `{}`", test.name),
                ));
            }
            if check_lowercase {
                self.check_lowercase_test_title(test, title_start, title_end);
            }
        }
    }

    fn check_lowercase_test_title(&mut self, test: &TestDecl, title_start: Pos, title_end: Pos) {
        let Some(first_char) = test.name.chars().next() else {
            return;
        };
        if !first_char.is_uppercase() || starts_with_uppercase_acronym(&test.name) {
            return;
        }
        let mut lint = RawLint::new(
            "test/prefer-lowercase-title",
            title_start,
            title_end,
            "test title should start with a lowercase letter",
        );
        let raw_title = self.ctx.slice_between(title_start, title_end);
        if let Some(inner) = raw_title
            .strip_prefix('"')
            .and_then(|s| s.strip_suffix('"'))
            && inner.starts_with(first_char)
        {
            let char_start_off = self
                .ctx
                .line_index
                .pos_to_offset(self.ctx.text, title_start)
                + 1;
            let char_end_off = char_start_off + first_char.len_utf8();
            let char_start = self
                .ctx
                .line_index
                .offset_to_pos(self.ctx.text, char_start_off);
            let char_end = self
                .ctx
                .line_index
                .offset_to_pos(self.ctx.text, char_end_off);
            let lowered: String = first_char.to_lowercase().collect();
            lint = lint.with_fix(LintFix::new(
                "lowercase the first letter of the test title",
                FixKind::Suggestion,
                vec![LintEdit::new(char_start, char_end, lowered)],
            ));
        }
        self.out.push(lint);
    }

    fn visit_expr_in_standalone_body(&mut self, expr_id: ExprId) {
        let prev_body = self.semantic.as_mut().and_then(|sem| {
            let body = sem.find_expr_body(expr_id);
            sem.swap_body(body)
        });
        self.visit_expr(expr_id);
        if let Some(sem) = &mut self.semantic {
            sem.swap_body(prev_body);
        }
    }

    fn visit_decl(&mut self, decl: &Decl) {
        if !self.ctx.is_user_pos(decl.pos()) {
            return;
        }
        match decl {
            Decl::Func(func) => self.visit_func(func),
            Decl::Const(constant) => self.visit_expr_in_standalone_body(constant.value),
            Decl::Struct(structure) => {
                for field in &structure.fields {
                    if let Some(default) = field.default {
                        self.visit_expr_in_standalone_body(default);
                    }
                }
            }
            Decl::Test(test) => {
                let prev_in_test = self.in_test;
                self.in_test = true;
                let (prev_body, mark) = self.semantic.as_mut().map_or((None, 0), |sem| {
                    let body = sem.find_test_body(test);
                    let prev = sem.swap_body(body);
                    (prev, sem.begin_scope())
                });
                self.visit_block(&test.body);
                if let Some(sem) = &mut self.semantic {
                    sem.end_scope(mark);
                    sem.swap_body(prev_body);
                }
                self.in_test = prev_in_test;
            }
            Decl::Trait(trait_decl) => {
                for func in &trait_decl.functions {
                    if self.ctx.is_user_pos(func.pos) {
                        self.visit_func(func);
                    }
                }
            }
            Decl::Impl(impl_decl) => {
                for func in &impl_decl.functions {
                    if self.ctx.is_user_pos(func.pos) {
                        self.visit_func(func);
                    }
                }
            }
            Decl::Enum(_) | Decl::Distinct(_) | Decl::Alias(_) => {}
        }
    }

    fn visit_func(&mut self, func: &nox_syntax::ast::FuncDecl) {
        for param in &func.parameters {
            if let Some(default) = param.default {
                self.visit_expr_in_standalone_body(default);
            }
        }
        let prev_shadow = self.print_shadow_depth;
        if self.rule_enabled(RuleId::NoDebugPrint)
            && func.parameters.iter().any(|p| p.name == "print")
        {
            self.print_shadow_depth += 1;
        }
        let prev_sem = if func.body.is_some()
            && let Some(sem) = &mut self.semantic
        {
            let func_body = sem.find_func_body(func);
            let prev_body = sem.swap_body(func_body);
            let prev_loop = sem.loop_depth;
            sem.loop_depth = 0;
            let mark = sem.begin_scope();
            for param in &func.parameters {
                sem.define_local(&param.name);
            }
            Some((prev_body, prev_loop, mark))
        } else {
            None
        };
        for &req in &func.requires {
            self.visit_expr(req);
        }
        for &pat in &func.ensures {
            self.visit_pattern(pat);
        }
        if let Some(body) = &func.body {
            self.check_trailing_returns(body);
            self.visit_block(body);
        }
        if let Some((prev_body, prev_loop, mark)) = prev_sem
            && let Some(sem) = &mut self.semantic
        {
            sem.end_scope(mark);
            sem.loop_depth = prev_loop;
            sem.swap_body(prev_body);
        }
        self.print_shadow_depth = prev_shadow;
    }

    fn visit_block(&mut self, block: &Block) {
        let prev_shadow = self.print_shadow_depth;
        let mark = self.semantic.as_ref().map_or(0, SemanticRules::begin_scope);
        for &stmt_id in &block.statements {
            self.visit_stmt(stmt_id, false);
        }
        if let Some(sem) = &mut self.semantic {
            sem.end_scope(mark);
        }
        self.print_shadow_depth = prev_shadow;
    }

    fn check_empty_block(&mut self, block: &Block) {
        if !self.rule_enabled(RuleId::NoEmpty)
            || !block.statements.is_empty()
            || !self.ctx.is_user_pos(block.pos)
        {
            return;
        }
        if block.end <= block.pos {
            return;
        }
        if self.ctx.has_comment_between(block.pos, block.end) {
            return;
        }
        self.out.push(
            RawLint::new(
                "no-empty",
                block.pos,
                fixes::move_column(block.end, 1),
                "empty block statement",
            )
            .mark_unnecessary(),
        );
    }

    fn check_trailing_returns(&mut self, root: &Block) {
        enum TailTarget<'a> {
            Block(&'a Block, bool),
            Else(StmtId),
        }
        if !self.rule_enabled(RuleId::NoUselessReturn) {
            return;
        }
        let arena = self.arena();
        let mut work = vec![TailTarget::Block(root, false)];
        while let Some(item) = work.pop() {
            match item {
                TailTarget::Block(block, nested) => {
                    let Some(&last_id) = block.statements.last() else {
                        continue;
                    };
                    match &arena[last_id] {
                        Stmt::ReturnStmt { pos, value: None } if self.ctx.is_user_pos(*pos) => {
                            // Solo `{ return }` in nested branches is an early exit whose deletion causes `no-empty`
                            let skip_solo = nested
                                && block.statements.len() == 1
                                && !self.ctx.has_comment_between(block.pos, block.end);
                            if !skip_solo {
                                self.report_useless_return(*pos);
                            }
                        }
                        Stmt::IfStmt(data) => {
                            if let Some(else_stmt) = data.or_else {
                                work.push(TailTarget::Else(else_stmt));
                            }
                            work.push(TailTarget::Block(&data.then, true));
                        }
                        Stmt::BlockStmt(inner) => work.push(TailTarget::Block(inner, true)),
                        _ => {}
                    }
                }
                TailTarget::Else(stmt_id) => match &arena[stmt_id] {
                    Stmt::BlockStmt(block) => work.push(TailTarget::Block(block, true)),
                    Stmt::IfStmt(data) => {
                        if let Some(nested) = data.or_else {
                            work.push(TailTarget::Else(nested));
                        }
                        work.push(TailTarget::Block(&data.then, true));
                    }
                    _ => {}
                },
            }
        }
    }

    fn report_useless_return(&mut self, pos: Pos) {
        let ret_end = fixes::move_column(pos, 6);
        let mut lint = RawLint::new(
            "no-useless-return",
            pos,
            ret_end,
            "unnecessary `return` statement at end of function",
        )
        .mark_unnecessary();
        if let Some(edit) = build_useless_return_delete_edit(self.ctx, pos, ret_end) {
            lint = lint.with_fix(LintFix::new(
                "remove unnecessary `return`",
                FixKind::SafeFix,
                vec![edit],
            ));
        }
        self.out.push(lint);
    }

    fn visit_stmt(&mut self, stmt_id: StmtId, in_else_branch: bool) {
        stacker::maybe_grow(STACK_RED_ZONE, STACK_GROW_SIZE, || {
            self.visit_stmt_inner(stmt_id, in_else_branch);
        });
    }

    fn check_lone_block(&mut self, block: &Block) {
        if !self.rule_enabled(RuleId::NoLoneBlocks) {
            return;
        }
        if self.ctx.is_user_pos(block.pos)
            && block.end > block.pos
            && !block.is_unsafe
            && !block_declares_var(self.arena(), block)
        {
            self.out.push(
                RawLint::new(
                    "no-lone-blocks",
                    block.pos,
                    fixes::move_column(block.end, 1),
                    "unnecessary standalone block",
                )
                .mark_unnecessary(),
            );
        }
    }

    fn visit_stmt_inner(&mut self, stmt_id: StmtId, in_else_branch: bool) {
        let arena = self.arena();
        match &arena[stmt_id] {
            Stmt::BlockStmt(block) => {
                if !in_else_branch {
                    self.check_lone_block(block);
                }
                self.visit_block(block);
            }
            Stmt::VarStmt(data) => {
                self.visit_expr(data.value);
                if let Some(pat_id) = data.pattern {
                    self.visit_pattern(pat_id);
                    if self.rule_enabled(RuleId::NoDebugPrint)
                        && pattern_binds_name(arena, pat_id, "print")
                    {
                        self.print_shadow_depth += 1;
                    }
                    if let Some(sem) = &mut self.semantic {
                        sem.define_pattern_locals(pat_id);
                    }
                } else {
                    if self.rule_enabled(RuleId::NoDebugPrint) && data.name == "print" {
                        self.print_shadow_depth += 1;
                    }
                    if let Some(sem) = &mut self.semantic {
                        sem.define_local(&data.name);
                    }
                }
            }
            Stmt::AssignStmt { pos, target, value } => {
                if self.rule_enabled(RuleId::NoSelfAssign)
                    && self.ctx.is_user_pos(*pos)
                    && same_pure_place(arena, *target, *value)
                {
                    let target_text = self
                        .ctx
                        .slice_between(self.ctx.expr_start(*target), self.ctx.expr_end(*target))
                        .trim();
                    let msg = if !target_text.is_empty()
                        && !target_text.contains('\n')
                        && target_text.chars().count() <= 40
                    {
                        format!("`{target_text}` is assigned to itself")
                    } else {
                        String::from("self-assignment has no effect")
                    };
                    self.out.push(RawLint::new(
                        "no-self-assign",
                        *pos,
                        self.ctx.expr_end(*value),
                        msg,
                    ));
                }
                self.visit_expr(*target);
                self.visit_expr(*value);
            }
            Stmt::CompoundAssignStmt { target, value, .. } => {
                self.visit_expr(*target);
                self.visit_expr(*value);
            }
            Stmt::ExprStmt { expression, .. } => {
                if self.rule_enabled(RuleId::NoLoneBlocks)
                    && let Expr::BlockExpr { pos, block, .. } = &arena[*expression]
                    && block.pos == *pos
                    && !is_if_expr_block(arena, block)
                {
                    self.check_lone_block(block);
                }
                self.visit_expr(*expression);
            }
            Stmt::ReturnStmt { value, .. } => {
                if let Some(expr) = *value {
                    self.visit_expr(expr);
                }
            }
            Stmt::IfStmt(data) => {
                let mut cur_data = data.as_ref();
                let mut cur_in_else = in_else_branch;
                loop {
                    self.visit_expr(cur_data.condition);
                    let matched = self.check_unneeded_boolean_if_stmt(
                        cur_data.pos,
                        cur_data.condition,
                        &cur_data.then,
                        cur_data.or_else,
                        cur_in_else,
                    );
                    if matched {
                        break;
                    }
                    self.check_empty_block(&cur_data.then);
                    self.visit_block(&cur_data.then);
                    let Some(else_id) = cur_data.or_else else {
                        break;
                    };
                    match &arena[else_id] {
                        Stmt::IfStmt(next_data) => {
                            cur_data = next_data.as_ref();
                            cur_in_else = true;
                        }
                        Stmt::BlockStmt(else_block) => {
                            self.check_empty_block(else_block);
                            self.visit_block(else_block);
                            break;
                        }
                        _ => {
                            self.visit_stmt(else_id, true);
                            break;
                        }
                    }
                }
            }
            Stmt::WhileStmt(data) => {
                if let Some(sem) = &self.semantic {
                    sem.check_unmodified_loop_condition(data.condition, &data.body, &mut self.out);
                }
                self.visit_expr(data.condition);
                self.check_empty_block(&data.body);
                if let Some(sem) = &mut self.semantic {
                    sem.loop_depth += 1;
                }
                self.visit_block(&data.body);
                if let Some(sem) = &mut self.semantic {
                    sem.loop_depth -= 1;
                }
            }
            Stmt::CForStmt(data) => {
                let prev_shadow = self.print_shadow_depth;
                let mark = self.semantic.as_ref().map_or(0, SemanticRules::begin_scope);
                if let Some(init_stmt) = data.init {
                    self.visit_stmt(init_stmt, false);
                }
                if let Some(cond) = data.condition {
                    self.visit_expr(cond);
                }
                if let Some(step_stmt) = data.step {
                    self.visit_stmt(step_stmt, false);
                }
                self.check_empty_block(&data.body);
                if let Some(sem) = &mut self.semantic {
                    sem.loop_depth += 1;
                }
                self.visit_block(&data.body);
                if let Some(sem) = &mut self.semantic {
                    sem.loop_depth -= 1;
                    sem.end_scope(mark);
                }
                self.print_shadow_depth = prev_shadow;
            }
            Stmt::ForStmt(data) => {
                self.visit_expr(data.iterable);
                self.check_empty_block(&data.body);
                let prev_shadow = self.print_shadow_depth;
                if self.rule_enabled(RuleId::NoDebugPrint)
                    && (data.name == "print"
                        || data
                            .reference
                            .as_ref()
                            .is_some_and(|ref_info| ref_info.index_name == "print"))
                {
                    self.print_shadow_depth += 1;
                }
                let mark = if let Some(sem) = &mut self.semantic {
                    let m = sem.begin_scope();
                    sem.define_local(&data.name);
                    if let Some(loop_ref) = &data.reference {
                        sem.define_local(&loop_ref.index_name);
                    }
                    sem.loop_depth += 1;
                    m
                } else {
                    0
                };
                self.visit_block(&data.body);
                if let Some(sem) = &mut self.semantic {
                    sem.loop_depth -= 1;
                    sem.end_scope(mark);
                }
                self.print_shadow_depth = prev_shadow;
            }
            Stmt::YieldStmt(data) => {
                self.visit_expr(data.value);
                if let Some(bound) = &data.binding {
                    if self.rule_enabled(RuleId::NoDebugPrint) && bound.name == "print" {
                        self.print_shadow_depth += 1;
                    }
                    if let Some(sem) = &mut self.semantic {
                        sem.define_local(&bound.name);
                    }
                }
            }
            Stmt::BreakStmt { .. } | Stmt::ContinueStmt { .. } => {}
        }
    }

    fn check_unneeded_boolean_if_stmt(
        &mut self,
        if_pos: Pos,
        condition: ExprId,
        then_block: &Block,
        or_else: Option<StmtId>,
        in_else_branch: bool,
    ) -> bool {
        if !self.rule_enabled(RuleId::NoUnneededBooleanIf) || !self.ctx.is_user_pos(if_pos) {
            return false;
        }
        let arena = self.arena();
        let Some(else_id) = or_else else {
            return false;
        };
        let Stmt::BlockStmt(else_block) = &arena[else_id] else {
            return false;
        };
        let Some(then_bool) = extract_direct_return_bool(arena, then_block) else {
            return false;
        };
        let Some(else_bool) = extract_direct_return_bool(arena, else_block) else {
            return false;
        };
        if then_bool == else_bool {
            return false;
        }
        let is_if_keyword = self
            .ctx
            .token_at(if_pos)
            .is_some_and(|tok| tok.symbol == Symbol::KeywordIf);
        if is_if_keyword {
            let Some((cond_start, cond_end)) =
                find_if_condition_inner_span(self.ctx, if_pos, then_block.pos)
            else {
                return false;
            };
            let span_end = if else_block.end > else_block.pos {
                fixes::move_column(else_block.end, 1)
            } else {
                expr_end_in_return_block(self.ctx, else_block).unwrap_or(if_pos)
            };
            let mut lint = RawLint::new(
                "no-unneeded-boolean-if",
                if_pos,
                span_end,
                "unnecessary boolean `if`/`else`; return the condition directly",
            );
            if span_end > cond_end && !self.ctx.has_comment_between(cond_end, span_end) {
                let expr_text =
                    format_simplified_bool(self.ctx, condition, cond_start, cond_end, then_bool);
                let replacement = if in_else_branch {
                    format!("{{ return {expr_text} }}")
                } else {
                    format!("return {expr_text}")
                };
                lint = lint.with_fix(LintFix::new(
                    "simplify boolean `if`/`else`",
                    FixKind::SafeFix,
                    vec![LintEdit::new(if_pos, span_end, replacement)],
                ));
            }
            self.out.push(lint);
            return true;
        }

        // Lowered `return cond ? true : false` where `if_pos` points to `?`
        let (cond_start, cond_end) = self.ctx.expr_span_before_op(condition, if_pos);
        let Some(span_end) = expr_end_in_return_block(self.ctx, else_block) else {
            return false;
        };
        self.push_unneeded_bool_conditional(
            cond_start, span_end, condition, cond_start, cond_end, then_bool,
        );
        true
    }

    fn push_unneeded_bool_conditional(
        &mut self,
        span_start: Pos,
        span_end: Pos,
        condition: ExprId,
        cond_start: Pos,
        cond_end: Pos,
        then_bool: bool,
    ) {
        let mut lint = RawLint::new(
            "no-unneeded-boolean-if",
            span_start,
            span_end,
            "unnecessary boolean conditional; use the condition directly",
        );
        if span_end > cond_end && !self.ctx.has_comment_between(cond_end, span_end) {
            let replacement =
                format_simplified_bool(self.ctx, condition, cond_start, cond_end, then_bool);
            lint = lint.with_fix(LintFix::new(
                "simplify boolean conditional",
                FixKind::SafeFix,
                vec![LintEdit::new(span_start, span_end, replacement)],
            ));
        }
        self.out.push(lint);
    }

    fn visit_expr(&mut self, expr_id: ExprId) {
        stacker::maybe_grow(STACK_RED_ZONE, STACK_GROW_SIZE, || {
            self.visit_expr_inner(expr_id);
        });
    }

    fn visit_expr_inner(&mut self, expr_id: ExprId) {
        let arena = self.arena();
        match &arena[expr_id] {
            Expr::FloatLit { pos, text, .. } => {
                if self.rule_enabled(RuleId::NoLossOfPrecision)
                    && self.ctx.is_user_pos(*pos)
                    && float_loses_precision(text)
                {
                    let end = self.ctx.token_end_at(*pos).unwrap_or(*pos);
                    self.out.push(RawLint::new(
                        "no-loss-of-precision",
                        *pos,
                        end,
                        format!("float literal `{text}` loses precision"),
                    ));
                }
            }
            Expr::StringLit { pos, end, .. } => {
                if self.rule_enabled(RuleId::NoTemplateCurlyInString) {
                    self.check_string_template_curly(*pos, *end, false);
                }
            }
            Expr::TemplateLit { pos, parts, .. } => {
                for &part_id in parts {
                    // Synthesized static template pieces share the template token's `pos`
                    if matches!(arena[part_id], Expr::StringLit { pos: p, .. } if p == *pos) {
                        continue;
                    }
                    self.visit_expr(part_id);
                }
            }
            Expr::FieldExpr { target, .. }
            | Expr::AwaitExpr {
                operand: target, ..
            } => {
                self.visit_expr(*target);
            }
            Expr::UnaryExpr { operand, .. } => self.visit_expr(*operand),
            Expr::AsyncExpr { body, .. } => self.visit_expr(*body),
            Expr::IsExpr {
                subject, pattern, ..
            } => {
                if let Some(sem) = &self.semantic {
                    sem.check_is_expr(expr_id, &mut self.out);
                }
                self.visit_expr(*subject);
                self.visit_pattern(*pattern);
            }
            Expr::IndexExpr { target, index, .. } => {
                self.visit_expr(*target);
                self.visit_expr(*index);
            }
            Expr::MapLit { pos, data, .. } => {
                if self.rule_enabled(RuleId::NoDupeKeys) && self.ctx.is_user_pos(*pos) {
                    let mut seen: FxHashSet<LiteralKey> = FxHashSet::default();
                    for &key_id in &data.keys {
                        if let Some(lit_key) = extract_literal_key(arena, key_id)
                            && !seen.insert(lit_key)
                        {
                            self.out.push(RawLint::new(
                                "no-dupe-keys",
                                self.ctx.expr_start(key_id),
                                self.ctx.expr_end(key_id),
                                "duplicate key in map literal",
                            ));
                        }
                    }
                }
                let check_curly = self.rule_enabled(RuleId::NoTemplateCurlyInString);
                for (&key_id, &value_id) in data.keys.iter().zip(&data.values) {
                    if let Expr::StringLit {
                        pos: k_pos,
                        end: k_end,
                        ..
                    } = arena[key_id]
                    {
                        if check_curly {
                            self.check_string_template_curly(k_pos, k_end, true);
                        }
                    } else {
                        self.visit_expr(key_id);
                    }
                    self.visit_expr(value_id);
                }
            }
            Expr::CallExpr { id, pos, data } => {
                if self.rule_enabled(RuleId::NoDebugPrint)
                    && !self.in_test
                    && self.print_shadow_depth == 0
                    && self.ctx.is_user_pos(*pos)
                    && matches!(&arena[data.callee], Expr::Ident { name, .. } if name == "print")
                {
                    let start = arena[data.callee].pos();
                    let end = self.ctx.expr_end(expr_id);
                    self.out.push(RawLint::new(
                        "no-debug-print",
                        start,
                        end,
                        "unexpected `print` call",
                    ));
                }
                if let Some(sem) = &self.semantic {
                    sem.check_prefer_static_regex(expr_id, *id, data, &mut self.out);
                }
                self.visit_expr(data.callee);
                for arg in &data.arguments {
                    self.visit_expr(arg.value);
                }
            }
            Expr::BinaryExpr { operator, .. } => {
                if operator == "+"
                    && let Some(sem) = &self.semantic
                    && sem.check_prefer_template(expr_id, &mut self.out)
                {
                    let mut rights = Vec::new();
                    let mut current = expr_id;
                    while let Expr::BinaryExpr {
                        operator: inner_op,
                        left,
                        right,
                        ..
                    } = &arena[current]
                        && inner_op == "+"
                    {
                        rights.push(*right);
                        current = *left;
                    }
                    self.visit_expr(current);
                    for right in rights.into_iter().rev() {
                        self.visit_expr(right);
                    }
                    return;
                }
                let mut chain = Vec::new();
                let mut current = expr_id;
                while let Expr::BinaryExpr {
                    operator: inner_op,
                    left,
                    right,
                    ..
                } = &arena[current]
                    && inner_op == operator
                {
                    chain.push((current, *right));
                    current = *left;
                }
                if (self.mask & BINARY_RULES_MASK) != 0 && is_binary_rule_op(operator) {
                    for &(bin_id, _) in &chain {
                        self.check_binary_expr_rules(bin_id);
                    }
                }
                self.visit_expr(current);
                for (_, right) in chain.into_iter().rev() {
                    self.visit_expr(right);
                }
            }
            Expr::StructLit { data, .. } => {
                let check_shorthand = self.rule_enabled(RuleId::StructFieldShorthand);
                for field in &data.fields {
                    if check_shorthand {
                        self.check_struct_field_shorthand(field);
                    }
                    self.visit_expr(field.value);
                }
                if let Some(spread_expr) = data.spread {
                    self.visit_expr(spread_expr);
                }
            }
            Expr::ArrayLit { elements, .. } => {
                for &elem_id in elements {
                    self.visit_expr(elem_id);
                }
            }
            Expr::MatchExpr { pos, data, .. } => {
                self.visit_expr(data.subject);
                if self.rule_enabled(RuleId::NoDuplicateMatchArms) && self.ctx.is_user_pos(*pos) {
                    self.check_duplicate_match_arms(&data.arms);
                }
                let track_print = self.rule_enabled(RuleId::NoDebugPrint);
                for arm in &data.arms {
                    let mark = self.semantic.as_ref().map_or(0, SemanticRules::begin_scope);
                    self.visit_pattern(arm.pattern);
                    if let Some(sem) = &mut self.semantic {
                        sem.define_pattern_locals(arm.pattern);
                    }
                    let prev_shadow = self.print_shadow_depth;
                    if track_print && pattern_binds_name(arena, arm.pattern, "print") {
                        self.print_shadow_depth += 1;
                    }
                    if let Some(guard) = arm.guard {
                        self.visit_expr(guard);
                    }
                    if let Some(body) = arm.body {
                        self.visit_expr(body);
                    }
                    if let Some(block) = &arm.block {
                        self.check_empty_block(block);
                        self.visit_block(block);
                    }
                    self.print_shadow_depth = prev_shadow;
                    if let Some(sem) = &mut self.semantic {
                        sem.end_scope(mark);
                    }
                }
            }
            Expr::BlockExpr { block, .. } => {
                if !self.check_unneeded_boolean_block_expr(expr_id, block) {
                    self.visit_block(block);
                }
            }
            Expr::ArrowExpr { data, .. } => {
                let prev_shadow = self.print_shadow_depth;
                if self.rule_enabled(RuleId::NoDebugPrint)
                    && data.parameters.iter().any(|p| p.name == "print")
                {
                    self.print_shadow_depth += 1;
                }
                let (prev_loop, mark) = if let Some(sem) = &mut self.semantic {
                    let prev_l = sem.loop_depth;
                    sem.loop_depth = 0;
                    let m = sem.begin_scope();
                    for param in &data.parameters {
                        sem.define_local(&param.name);
                    }
                    (prev_l, m)
                } else {
                    (0, 0)
                };
                for param in &data.parameters {
                    if let Some(default) = param.default {
                        self.visit_expr(default);
                    }
                }
                if let Some(expr_body) = data.body {
                    self.visit_expr(expr_body);
                }
                if let Some(fn_block) = &data.block {
                    self.check_trailing_returns(fn_block);
                    self.visit_block(fn_block);
                }
                if let Some(sem) = &mut self.semantic {
                    sem.end_scope(mark);
                    sem.loop_depth = prev_loop;
                }
                self.print_shadow_depth = prev_shadow;
            }
            Expr::IntLit { .. }
            | Expr::CharLit { .. }
            | Expr::BoolLit { .. }
            | Expr::TemplateParts { .. }
            | Expr::Ident { .. } => {}
        }
    }

    fn check_binary_expr_rules(&mut self, expr_id: ExprId) {
        let arena = self.arena();
        let Expr::BinaryExpr {
            pos,
            operator,
            left,
            right,
            ..
        } = &arena[expr_id]
        else {
            return;
        };
        if self.ctx.is_user_pos(*pos) {
            if self.rule_enabled(RuleId::NoCompareNegZero)
                && matches!(operator.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">=")
                && (is_neg_zero(arena, *left) || is_neg_zero(arena, *right))
            {
                let (start, end) = self.ctx.expr_span(expr_id);
                self.out.push(RawLint::new(
                    "no-compare-neg-zero",
                    start,
                    end,
                    "do not compare against `-0`",
                ));
            }
            if self.rule_enabled(RuleId::Yoda)
                && matches!(operator.as_str(), "==" | "!=")
                && is_yoda_literal(arena, *left)
                && !is_yoda_literal(arena, *right)
            {
                self.report_yoda(*pos, operator, *left, *right);
            }
        }
        if let Some(sem) = &self.semantic {
            sem.check_binary_expr(expr_id, operator, *left, *right, &mut self.out);
        }
    }

    fn check_string_template_curly(&mut self, pos: Pos, end: Pos, in_map_key: bool) {
        if !self.ctx.is_user_pos(pos) || end <= pos {
            return;
        }
        let raw = self.ctx.slice_between(pos, end);
        let Some(inner) = raw.strip_prefix('"').and_then(|s| s.strip_suffix('"')) else {
            return;
        };
        if !has_unescaped_template_curly(inner) {
            return;
        }
        let template = to_template_literal(inner);
        let is_valid_template =
            nox_syntax::parser::parse(&format!("const _t = {template}\n"), 1).is_ok();
        let mut lint = RawLint::new(
            "no-template-curly-in-string",
            pos,
            end,
            "unexpected template expression `${...}` in string literal",
        );
        if is_valid_template {
            let replacement = if in_map_key && !is_bracketed_map_key(self.ctx, pos) {
                format!("[{template}]")
            } else {
                template
            };
            lint = lint.with_fix(LintFix::new(
                "convert to template literal",
                FixKind::Suggestion,
                vec![LintEdit::new(pos, end, replacement)],
            ));
        }
        self.out.push(lint);
    }

    fn check_duplicate_match_arms(&mut self, arms: &[MatchArm]) {
        let mut seen: FxHashSet<MatchArmKey> = FxHashSet::default();
        for arm in arms {
            if arm.guard.is_some() {
                continue;
            }
            collect_duplicate_arm_keys(self.ctx, arm.pattern, &mut seen, &mut self.out);
        }
    }

    fn check_unneeded_boolean_block_expr(&mut self, expr_id: ExprId, block: &Block) -> bool {
        if !self.rule_enabled(RuleId::NoUnneededBooleanIf) {
            return false;
        }
        let arena = self.arena();
        let Some(&first_id) = block.statements.first() else {
            return false;
        };
        let Stmt::IfStmt(if_data) = &arena[first_id] else {
            return false;
        };
        let Some(else_id) = if_data.or_else else {
            return false;
        };
        if block.statements.len() != 1 || block.pos != if_data.pos {
            return false;
        }
        let Stmt::BlockStmt(else_block) = &arena[else_id] else {
            return false;
        };
        let Some(then_bool) = extract_expr_branch_bool(arena, &if_data.then) else {
            return false;
        };
        let Some(else_bool) = extract_expr_branch_bool(arena, else_block) else {
            return false;
        };
        let expr_pos = arena[expr_id].pos();
        if then_bool == else_bool || !self.ctx.is_user_pos(expr_pos) {
            return false;
        }
        let span_start = expr_pos;
        let span_end = self.ctx.expr_end(expr_id);
        let is_if_value = block.pos == expr_pos;
        let cond_span = if is_if_value {
            find_if_condition_inner_span(
                self.ctx,
                if_data.pos,
                then_branch_start(arena, &if_data.then),
            )
        } else {
            Some(self.ctx.expr_span_before_op(if_data.condition, if_data.pos))
        };
        if let Some((cond_start, cond_end)) = cond_span {
            self.push_unneeded_bool_conditional(
                span_start,
                span_end,
                if_data.condition,
                cond_start,
                cond_end,
                then_bool,
            );
        } else {
            self.out.push(RawLint::new(
                "no-unneeded-boolean-if",
                span_start,
                span_end,
                "unnecessary boolean conditional; use the condition directly",
            ));
        }
        self.visit_expr(if_data.condition);
        true
    }

    fn report_yoda(&mut self, op_pos: Pos, operator: &str, left: ExprId, right: ExprId) {
        let (lhs_start, lhs_end) = self.ctx.expr_span_before_op(left, op_pos);
        let (rhs_start, rhs_end) = self.ctx.expr_span_after_op(op_pos, right);
        if rhs_end <= lhs_start {
            return;
        }
        let mut lint = RawLint::new(
            "yoda",
            lhs_start,
            rhs_end,
            format!("expected literal on the right side of `{operator}`"),
        );
        if !self.ctx.has_comment_between(lhs_start, rhs_end) {
            let lhs_text = self.ctx.slice_between(lhs_start, lhs_end);
            let rhs_text = self.ctx.slice_between(rhs_start, rhs_end);
            if !lhs_text.is_empty() && !rhs_text.is_empty() {
                lint = lint.with_fix(LintFix::new(
                    format!("swap operands of `{operator}`"),
                    FixKind::SafeFix,
                    vec![LintEdit::new(
                        lhs_start,
                        rhs_end,
                        format!("{rhs_text} {operator} {lhs_text}"),
                    )],
                ));
            }
        }
        self.out.push(lint);
    }

    fn check_struct_field_shorthand(&mut self, field: &FieldInit) {
        if field.is_shorthand || !self.ctx.is_user_pos(field.pos) {
            return;
        }
        let Expr::Ident {
            pos: val_pos,
            name: val_name,
            ..
        } = &self.arena()[field.value]
        else {
            return;
        };
        if *val_name != field.name {
            return;
        }
        let name_end = pos_after_chars(field.pos, &field.name);
        let val_end = pos_after_chars(*val_pos, val_name);
        let mut lint = RawLint::new(
            "struct-field-shorthand",
            field.pos,
            val_end,
            format!("use struct field shorthand `{}`", field.name),
        );
        if !self.ctx.has_comment_between(name_end, val_end)
            && is_colon_separator(self.ctx.slice_between(name_end, *val_pos))
        {
            lint = lint.with_fix(LintFix::new(
                format!("use shorthand `{}`", field.name),
                FixKind::SafeFix,
                vec![LintEdit::delete(name_end, val_end)],
            ));
        }
        self.out.push(lint);
    }

    fn visit_pattern(&mut self, pattern_id: PatId) {
        stacker::maybe_grow(STACK_RED_ZONE, STACK_GROW_SIZE, || {
            let arena = self.arena();
            match &arena[pattern_id] {
                Pattern::PatStruct { fields, .. } => {
                    let check_rename = self.rule_enabled(RuleId::NoUselessRename);
                    for field in fields {
                        if check_rename {
                            self.check_field_pattern_rename(field);
                        }
                        self.visit_pattern(field.pattern);
                    }
                }
                Pattern::PatCtor { data, .. } => {
                    for &arg in &data.arguments {
                        self.visit_pattern(arg);
                    }
                }
                Pattern::PatTuple { arguments, .. } => {
                    for &arg in arguments {
                        self.visit_pattern(arg);
                    }
                }
                Pattern::PatArray { elements, rest, .. } => {
                    for &elem in elements {
                        self.visit_pattern(elem);
                    }
                    if let Some(rest_pat) = *rest {
                        self.visit_pattern(rest_pat);
                    }
                }
                Pattern::PatOr { alternatives, .. } => {
                    for &alt in alternatives {
                        self.visit_pattern(alt);
                    }
                }
                Pattern::PatCompare { bound, .. } => self.visit_expr(*bound),
                // Literal patterns cannot be replaced by template strings
                Pattern::PatLit { .. } | Pattern::PatWildcard { .. } | Pattern::PatName { .. } => {}
            }
        });
    }

    fn check_field_pattern_rename(&mut self, field: &FieldPattern) {
        if !self.ctx.is_user_pos(field.pos) {
            return;
        }
        let Pattern::PatName {
            id,
            pos: pat_pos,
            name: pat_name,
        } = &self.arena()[field.pattern]
        else {
            return;
        };
        if *pat_name != field.name || self.ctx.file.facts.shorthand_ids.contains(id) {
            return;
        }
        let name_end = pos_after_chars(field.pos, &field.name);
        let pat_end = pos_after_chars(*pat_pos, pat_name);
        let mut lint = RawLint::new(
            "no-useless-rename",
            field.pos,
            pat_end,
            format!(
                "field pattern `{0}: {0}` can use shorthand `{0}`",
                field.name
            ),
        )
        .mark_unnecessary();
        if !self.ctx.has_comment_between(name_end, pat_end)
            && is_colon_separator(self.ctx.slice_between(name_end, *pat_pos))
        {
            lint = lint.with_fix(LintFix::new(
                format!("use shorthand `{}`", field.name),
                FixKind::SafeFix,
                vec![LintEdit::delete(name_end, pat_end)],
            ));
        }
        self.out.push(lint);
    }
}

#[inline]
fn is_binary_rule_op(operator: &str) -> bool {
    matches!(
        operator,
        "==" | "!=" | "===" | "!==" | "<" | "<=" | ">" | ">="
    )
}

fn file_shadows_print(ctx: &AstLintContext<'_>) -> bool {
    for import in &ctx.file.imports {
        if import.alias == "print" || import.names.iter().any(|item| item.local == "print") {
            return true;
        }
    }
    ctx.file.declarations.iter().any(|decl| match decl {
        Decl::Func(func) => func.name == "print",
        Decl::Const(constant) => constant.name == "print",
        _ => false,
    })
}

fn pattern_binds_name(arena: &AstArena, pattern_id: PatId, target: &str) -> bool {
    let mut stack = vec![pattern_id];
    while let Some(current) = stack.pop() {
        match &arena[current] {
            Pattern::PatName { name, .. } if name == target => return true,
            Pattern::PatStruct { fields, .. } => {
                stack.extend(fields.iter().map(|field| field.pattern));
            }
            Pattern::PatCtor { data, .. } => {
                stack.extend(data.arguments.iter().copied());
            }
            Pattern::PatTuple { arguments, .. } => {
                stack.extend(arguments.iter().copied());
            }
            Pattern::PatArray { elements, rest, .. } => {
                stack.extend(elements.iter().copied());
                if let Some(rest_pat) = *rest {
                    stack.push(rest_pat);
                }
            }
            Pattern::PatOr { alternatives, .. } => {
                stack.extend(alternatives.iter().copied());
            }
            Pattern::PatName { .. }
            | Pattern::PatWildcard { .. }
            | Pattern::PatLit { .. }
            | Pattern::PatCompare { .. } => {}
        }
    }
    false
}

fn block_declares_var(arena: &AstArena, block: &Block) -> bool {
    block
        .statements
        .iter()
        .any(|&stmt_id| match &arena[stmt_id] {
            Stmt::VarStmt(_) => true,
            Stmt::YieldStmt(data) => data.binding.is_some(),
            _ => false,
        })
}

fn is_if_expr_block(arena: &AstArena, block: &Block) -> bool {
    block.statements.len() == 1
        && matches!(
            &arena[block.statements[0]],
            Stmt::IfStmt(data) if data.pos == block.pos || block.pos == block.end
        )
}

fn pos_after_chars(start: Pos, text: &str) -> Pos {
    fixes::move_column(start, i32::try_from(text.chars().count()).unwrap_or(0))
}

fn is_colon_separator(between: &str) -> bool {
    between.trim() == ":"
}

fn starts_with_uppercase_acronym(title: &str) -> bool {
    let Some(first_word) = title.split_whitespace().next() else {
        return false;
    };
    let clean = first_word.trim_end_matches([':', ',', '-', '.', ';', '!', '?']);
    let mut upper_count = 0_usize;
    for ch in clean.chars() {
        if ch.is_alphabetic() {
            if !ch.is_uppercase() {
                return false;
            }
            upper_count += 1;
        }
    }
    upper_count >= 2
}

fn find_test_title_span(ctx: &AstLintContext<'_>, keyword_pos: Pos) -> (Pos, Pos) {
    let Some(idx) = ctx.token_index_at(keyword_pos) else {
        return (
            keyword_pos,
            ctx.token_end_at(keyword_pos).unwrap_or(keyword_pos),
        );
    };
    for token in &ctx.tokens[idx + 1..] {
        if token.kind == TokenKind::TokNewline {
            continue;
        }
        if token.kind == TokenKind::TokString {
            return (
                Pos {
                    line: token.line,
                    column: token.column,
                },
                Pos {
                    line: token.end_line,
                    column: token.end_column,
                },
            );
        }
        break;
    }
    (
        keyword_pos,
        ctx.token_end_at(keyword_pos).unwrap_or(keyword_pos),
    )
}

fn build_useless_return_delete_edit(
    ctx: &AstLintContext<'_>,
    ret_pos: Pos,
    ret_end: Pos,
) -> Option<LintEdit> {
    let line_idx = usize::try_from(ret_pos.line.checked_sub(1)?).ok()?;
    let line_range = ctx.line_index.line_range(line_idx);
    let ret_start_off = ctx.line_index.pos_to_offset(ctx.text, ret_pos);
    let ret_end_off = ctx.line_index.pos_to_offset(ctx.text, ret_end);
    let before = &ctx.text[line_range.start..ret_start_off];
    let after = &ctx.text[ret_end_off..line_range.end];
    if before.trim().is_empty() && after.trim().is_empty() {
        let mut del_start = line_range.start;
        let mut del_end = line_range.end;
        if ctx.text.as_bytes().get(del_end) == Some(&b'\n') {
            del_end += 1;
        } else if del_start > 0 && ctx.text.as_bytes().get(del_start - 1) == Some(&b'\n') {
            del_start -= 1;
        }
        return Some(LintEdit::delete(
            ctx.line_index.offset_to_pos(ctx.text, del_start),
            ctx.line_index.offset_to_pos(ctx.text, del_end),
        ));
    }
    let after_trimmed = after.trim_start();
    if after_trimmed.starts_with("//") || after_trimmed.starts_with("/*") {
        let trim_end = ret_end_off + (after.len() - after_trimmed.len());
        return Some(LintEdit::delete(
            ret_pos,
            ctx.line_index.offset_to_pos(ctx.text, trim_end),
        ));
    }
    if before.trim_end().ends_with('{') && after_trimmed.starts_with('}') {
        let before_trim_len = before.len() - before.trim_end().len();
        let after_trim_len = after.len() - after_trimmed.len();
        let del_start = ret_start_off - before_trim_len;
        let del_end = ret_end_off + after_trim_len;
        return Some(LintEdit::delete(
            ctx.line_index.offset_to_pos(ctx.text, del_start),
            ctx.line_index.offset_to_pos(ctx.text, del_end),
        ));
    }
    None
}

fn find_if_condition_inner_span(
    ctx: &AstLintContext<'_>,
    if_pos: Pos,
    then_start: Pos,
) -> Option<(Pos, Pos)> {
    let if_idx = ctx.token_index_at(if_pos)?;
    let mut open_idx = None;
    for (offset, tok) in ctx.tokens[if_idx + 1..].iter().enumerate() {
        if tok.kind == TokenKind::TokNewline {
            continue;
        }
        if tok.symbol == Symbol::LeftParen {
            open_idx = Some(if_idx + 1 + offset);
            break;
        }
        if (tok.line, tok.column) >= (then_start.line, then_start.column) {
            return None;
        }
    }
    let open = open_idx?;
    let mut depth = 0_usize;
    let mut close_idx = None;
    for (offset, tok) in ctx.tokens[open..].iter().enumerate() {
        match tok.symbol {
            Symbol::LeftParen => depth += 1,
            Symbol::RightParen => {
                depth -= 1;
                if depth == 0 {
                    close_idx = Some(open + offset);
                    break;
                }
            }
            _ => {}
        }
    }
    let close = close_idx?;
    let open_tok = &ctx.tokens[open];
    let close_tok = &ctx.tokens[close];
    let start_off = open_tok.end;
    let end_off = close_tok.start;
    if start_off >= end_off {
        return None;
    }
    let inner = &ctx.text[start_off..end_off];
    let lead = inner.len() - inner.trim_start().len();
    let trimmed_end = inner.trim_end().len();
    Some((
        ctx.line_index.offset_to_pos(ctx.text, start_off + lead),
        ctx.line_index
            .offset_to_pos(ctx.text, start_off + trimmed_end),
    ))
}

fn then_branch_start(arena: &AstArena, then_block: &Block) -> Pos {
    if let Some(&first_id) = then_block.statements.first()
        && let Stmt::ReturnStmt {
            value: Some(expr_id),
            ..
        } = &arena[first_id]
        && let Expr::BlockExpr { pos, .. } = &arena[*expr_id]
    {
        return *pos;
    }
    then_block.pos
}

fn extract_direct_return_bool(arena: &AstArena, block: &Block) -> Option<bool> {
    if block.statements.len() != 1 {
        return None;
    }
    let Stmt::ReturnStmt {
        value: Some(expr_id),
        ..
    } = &arena[block.statements[0]]
    else {
        return None;
    };
    let Expr::BoolLit { value, .. } = &arena[*expr_id] else {
        return None;
    };
    Some(*value)
}

fn extract_expr_branch_bool(arena: &AstArena, block: &Block) -> Option<bool> {
    if block.statements.len() != 1 {
        return None;
    }
    match &arena[block.statements[0]] {
        Stmt::ExprStmt { expression, .. } => match &arena[*expression] {
            Expr::BoolLit { value, .. } => Some(*value),
            _ => None,
        },
        Stmt::ReturnStmt {
            value: Some(expr_id),
            ..
        } => match &arena[*expr_id] {
            Expr::BoolLit { value, .. } => Some(*value),
            Expr::BlockExpr { block: inner, .. } => extract_expr_branch_bool(arena, inner),
            _ => None,
        },
        _ => None,
    }
}

fn expr_end_in_return_block(ctx: &AstLintContext<'_>, block: &Block) -> Option<Pos> {
    let &first_id = block.statements.first()?;
    let Stmt::ReturnStmt {
        value: Some(expr_id),
        ..
    } = ctx.stmt(first_id)
    else {
        return None;
    };
    Some(ctx.expr_end(*expr_id))
}

fn format_simplified_bool(
    ctx: &AstLintContext<'_>,
    condition: ExprId,
    cond_start: Pos,
    cond_end: Pos,
    then_is_true: bool,
) -> String {
    let cond_text = ctx.slice_between(cond_start, cond_end);
    if then_is_true {
        return cond_text.to_owned();
    }
    let cond_expr = ctx.expr(condition);
    if let Expr::UnaryExpr {
        pos,
        operator,
        operand,
        ..
    } = cond_expr
        && operator == "!"
    {
        let (inner_start, inner_end) = ctx.expr_span_after_op(*pos, *operand);
        let inner_slice = ctx.slice_between(inner_start, inner_end);
        if !inner_slice.is_empty() && !ctx.has_comment_between(cond_start, inner_start) {
            return inner_slice.to_owned();
        }
    }
    let atomic = matches!(
        cond_expr,
        Expr::BoolLit { .. }
            | Expr::Ident { .. }
            | Expr::FieldExpr { .. }
            | Expr::IndexExpr { .. }
            | Expr::CallExpr { .. }
            | Expr::UnaryExpr { .. }
    );
    if atomic || (cond_text.starts_with('(') && cond_text.ends_with(')')) {
        format!("!{cond_text}")
    } else {
        format!("!({cond_text})")
    }
}

fn same_pure_place(arena: &AstArena, mut left: ExprId, mut right: ExprId) -> bool {
    loop {
        match (&arena[left], &arena[right]) {
            (Expr::Ident { name: l, .. }, Expr::Ident { name: r, .. }) => return l == r,
            (
                Expr::FieldExpr {
                    target: lt,
                    name: ln,
                    ..
                },
                Expr::FieldExpr {
                    target: rt,
                    name: rn,
                    ..
                },
            ) if ln == rn => {
                left = *lt;
                right = *rt;
            }
            (
                Expr::IndexExpr {
                    target: lt,
                    index: li,
                    ..
                },
                Expr::IndexExpr {
                    target: rt,
                    index: ri,
                    ..
                },
            ) if same_pure_index_key(arena, *li, *ri) => {
                left = *lt;
                right = *rt;
            }
            _ => return false,
        }
    }
}

fn same_pure_index_key(arena: &AstArena, left: ExprId, right: ExprId) -> bool {
    if let (Expr::Ident { name: l, .. }, Expr::Ident { name: r, .. }) =
        (&arena[left], &arena[right])
    {
        return l == r;
    }
    match (
        extract_literal_key(arena, left),
        extract_literal_key(arena, right),
    ) {
        (Some(l), Some(r)) => l == r,
        _ => false,
    }
}

fn is_neg_zero(arena: &AstArena, expr_id: ExprId) -> bool {
    let Expr::UnaryExpr {
        operator, operand, ..
    } = &arena[expr_id]
    else {
        return false;
    };
    if operator != "-" {
        return false;
    }
    match &arena[*operand] {
        Expr::IntLit { text, .. } => parse_int_literal(text) == Some(0),
        Expr::FloatLit { text, .. } => parse_float_zero(text),
        _ => false,
    }
}

fn strip_underscores(text: &str) -> Cow<'_, str> {
    if text.contains('_') {
        Cow::Owned(text.replace('_', ""))
    } else {
        Cow::Borrowed(text)
    }
}

fn parse_float_zero(text: &str) -> bool {
    use std::str::FromStr;

    let slice = strip_underscores(text);
    f64::from_str(&slice).is_ok_and(|value| value == 0.0)
}

fn is_yoda_literal(arena: &AstArena, expr_id: ExprId) -> bool {
    match &arena[expr_id] {
        Expr::IntLit { .. }
        | Expr::FloatLit { .. }
        | Expr::StringLit { .. }
        | Expr::CharLit { .. }
        | Expr::BoolLit { .. } => true,
        Expr::TemplateLit { parts, .. } => parts
            .iter()
            .all(|&part_id| matches!(arena[part_id], Expr::StringLit { .. })),
        Expr::UnaryExpr {
            operator, operand, ..
        } => {
            operator == "-"
                && matches!(arena[*operand], Expr::IntLit { .. } | Expr::FloatLit { .. })
        }
        _ => false,
    }
}

fn extract_literal_key(arena: &AstArena, mut expr_id: ExprId) -> Option<LiteralKey> {
    let mut negate = false;
    while let Expr::UnaryExpr {
        operator, operand, ..
    } = &arena[expr_id]
    {
        if operator != "-" {
            return None;
        }
        negate = !negate;
        expr_id = *operand;
    }
    match &arena[expr_id] {
        Expr::BoolLit { value, .. } if !negate => Some(LiteralKey::Bool(*value)),
        Expr::StringLit { value, .. } if !negate => Some(LiteralKey::String(value.clone())),
        Expr::CharLit { value, .. } if !negate => Some(LiteralKey::Char(value.clone())),
        Expr::IntLit { text, .. } => parse_int_literal(text).map_or_else(
            || {
                if negate {
                    Some(LiteralKey::RawInt(SmolStr::new(format!("-{text}"))))
                } else {
                    Some(LiteralKey::RawInt(text.clone()))
                }
            },
            |val| {
                let val = if negate { val.wrapping_neg() } else { val };
                Some(LiteralKey::Int(val))
            },
        ),
        Expr::FloatLit { text, .. } => {
            use std::str::FromStr;

            let slice = strip_underscores(text);
            let mut val = f64::from_str(&slice).ok()?;
            if negate {
                val = -val;
            }
            let bits = if val == 0.0 {
                0.0_f64.to_bits()
            } else {
                val.to_bits()
            };
            Some(LiteralKey::FloatBits(bits))
        }
        _ => None,
    }
}

fn parse_int_literal(text: &str) -> Option<i128> {
    let slice = strip_underscores(text);
    match slice.as_bytes() {
        [b'0', b'x', ..] => i128::from_str_radix(&slice[2..], 16).ok(),
        [b'0', b'b', ..] => i128::from_str_radix(&slice[2..], 2).ok(),
        [b'0', b'o', ..] => i128::from_str_radix(&slice[2..], 8).ok(),
        _ => slice.parse::<i128>().ok(),
    }
}

fn collect_duplicate_arm_keys(
    ctx: &AstLintContext<'_>,
    pattern_id: PatId,
    seen: &mut FxHashSet<MatchArmKey>,
    out: &mut Vec<RawLint>,
) {
    let pattern = ctx.pattern(pattern_id);
    if let Pattern::PatOr { alternatives, .. } = pattern {
        for &alt_id in alternatives {
            collect_duplicate_arm_keys(ctx, alt_id, seen, out);
        }
        return;
    }
    let Some(key) = extract_arm_key(&ctx.file.arena, pattern_id) else {
        return;
    };
    if !seen.insert(key) && ctx.is_user_pos(pattern.pos()) {
        out.push(RawLint::new(
            "no-duplicate-match-arms",
            pattern.pos(),
            ctx.pattern_end(pattern_id),
            "duplicate match arm pattern",
        ));
    }
}

fn extract_arm_key(arena: &AstArena, pattern_id: PatId) -> Option<MatchArmKey> {
    stacker::maybe_grow(STACK_RED_ZONE, STACK_GROW_SIZE, || {
        match &arena[pattern_id] {
            Pattern::PatLit { literal, .. } => {
                extract_literal_key(arena, *literal).map(MatchArmKey::Literal)
            }
            Pattern::PatCtor { data, .. } if data.arguments.is_empty() => {
                let PatCtorData {
                    enum_name, name, ..
                } = data.as_ref();
                Some(MatchArmKey::UnitCtor {
                    enum_name: enum_name.clone(),
                    name: name.clone(),
                })
            }
            Pattern::PatTuple { arguments, .. } => arguments
                .iter()
                .map(|&arg| extract_arm_key(arena, arg))
                .collect::<Option<Vec<_>>>()
                .map(MatchArmKey::Tuple),
            _ => None,
        }
    })
}

fn float_loses_precision(text: &str) -> bool {
    use std::str::FromStr;

    let src = strip_underscores(text);
    let Ok(value) = f64::from_str(&src) else {
        return false;
    };
    if !value.is_finite() {
        return true;
    }
    if value == 0.0 {
        // Underflow to zero loses precision only if mantissa before exponent had nonzero digits
        let mantissa = src.split(['e', 'E']).next().unwrap_or(&src);
        return mantissa.bytes().any(|b| matches!(b, b'1'..=b'9'));
    }
    let rendered = format!("{value:e}");
    normalize_decimal_float(&src) != normalize_decimal_float(&rendered)
}

fn normalize_decimal_float(text: &str) -> Option<(String, i64)> {
    let (mantissa, exp_text) = text
        .split_once(['e', 'E'])
        .map_or((text, ""), |(m, e)| (m, e));
    let exp = if exp_text.is_empty() {
        0_i64
    } else {
        exp_text.parse::<i64>().ok()?
    };
    let (int_part, frac_part) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let mut digits = String::with_capacity(int_part.len() + frac_part.len());
    digits.push_str(int_part);
    digits.push_str(frac_part);
    let Some(first_nz) = digits.bytes().position(|b| matches!(b, b'1'..=b'9')) else {
        return Some((String::new(), 0));
    };
    let int_len = i64::try_from(int_part.len()).ok()?;
    let first_idx = i64::try_from(first_nz).ok()?;
    let normalized_exp = exp.checked_add(int_len - 1 - first_idx)?;
    let trimmed = digits[first_nz..].trim_end_matches('0').to_owned();
    Some((trimmed, normalized_exp))
}

fn has_unescaped_template_curly(inner: &str) -> bool {
    let bytes = inner.as_bytes();
    let mut idx = 0_usize;
    while idx < bytes.len() {
        if bytes[idx] == b'\\' {
            idx += 1;
            if idx < bytes.len()
                && let Some(ch) = inner[idx..].chars().next()
            {
                idx += ch.len_utf8();
            }
            continue;
        }
        if bytes[idx] == b'$' && bytes.get(idx + 1) == Some(&b'{') {
            if let Some(close_rel) = bytes[idx + 2..].iter().position(|&b| b == b'}')
                && close_rel > 0
            {
                return true;
            }
            idx += 2;
            continue;
        }
        if let Some(ch) = inner[idx..].chars().next() {
            idx += ch.len_utf8();
        } else {
            break;
        }
    }
    false
}

fn to_template_literal(inner: &str) -> String {
    let mut out = String::with_capacity(inner.len() + 2);
    out.push('`');
    let mut chars = inner.chars();
    while let Some(ch) = chars.next() {
        match ch {
            '\\' => {
                if let Some(next) = chars.next() {
                    if next == '"' {
                        out.push('"');
                    } else {
                        out.push('\\');
                        out.push(next);
                    }
                } else {
                    out.push('\\');
                }
            }
            '`' => out.push_str("\\`"),
            other => out.push(other),
        }
    }
    out.push('`');
    out
}

fn is_bracketed_map_key(ctx: &AstLintContext<'_>, key_pos: Pos) -> bool {
    let Some(idx) = ctx.token_index_at(key_pos) else {
        return false;
    };
    let mut scan = idx;
    while scan > 0 {
        scan -= 1;
        let tok = &ctx.tokens[scan];
        if tok.kind == TokenKind::TokNewline {
            continue;
        }
        return tok.symbol == Symbol::LeftBracket;
    }
    false
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use nox_syntax::ast::{Block, Decl, Pos, Stmt};
    use nox_syntax::line_index::LineIndex;
    use nox_syntax::{lexer, parser};

    use crate::catalog::AST_RULES_MASK;
    use crate::config::FixKind;
    use crate::rules::{AstLintContext, LintFix, RawLint};

    fn run(source: &str) -> Vec<RawLint> {
        let parsed =
            parser::parse(source, 1).unwrap_or_else(|err| panic!("parse failed: {}", err.message));
        let line_index = LineIndex::new(source);
        let comments = lexer::lex_with_comments(source).map_or_default(|(_, c)| c);
        let ctx = AstLintContext {
            file: &parsed.file,
            text: source,
            tokens: &parsed.tokens,
            comments: &comments,
            line_index: &line_index,
            file_path: "src/main.nra",
            user_line_count: i32::try_from(line_index.line_count()).unwrap_or(i32::MAX),
        };
        super::check_with_mask(&ctx, None, AST_RULES_MASK)
    }

    fn apply_single_fix(source: &str, fix: &LintFix) -> String {
        let line_index = LineIndex::new(source);
        let mut out = source.to_owned();
        let mut edits: Vec<_> = fix
            .edits
            .iter()
            .map(|edit| {
                (
                    line_index.pos_to_offset(source, edit.start),
                    line_index.pos_to_offset(source, edit.end),
                    edit.text.as_str(),
                )
            })
            .collect();
        edits.sort_by_key(|a| std::cmp::Reverse(a.0));
        for (start, end, text) in edits {
            out.replace_range(start..end, text);
        }
        out
    }

    fn by_rule<'a>(lints: &'a [RawLint], rule: &str) -> Vec<&'a RawLint> {
        lints.iter().filter(|l| l.rule == rule).collect()
    }

    #[test]
    fn no_self_assign_positive_and_negative() {
        let src = "\
function f(a: int) {
    let x = a
    let s = Point { x: 1, y: 2 }
    x = x
    s.x = s.x
    x += x
    x = a
}
struct Point { x: int, y: int }
";
        let lints = run(src);
        let hits = by_rule(&lints, "no-self-assign");
        assert_eq!(hits.len(), 2, "expected 2 self-assignments, got {hits:?}");
    }

    #[test]
    fn no_compare_neg_zero_checks_all_comparisons() {
        let src = "\
function f(x: float): bool {
    let a = x == -0
    let b = -0.0 != x
    let c = x == 0.0
    return a && b && c
}
";
        let lints = run(src);
        let hits = by_rule(&lints, "no-compare-neg-zero");
        assert_eq!(hits.len(), 2, "expected 2 -0 comparisons, got {hits:?}");
    }

    #[test]
    fn no_duplicate_match_arms_ignores_guarded() {
        let src = "\
enum Color { Red, Blue }
function f(c: Color, n: int): int {
    const a = match (c) {
        Color.Red if (n > 0) => 1
        Color.Red => 2
        Color.Red => 3
        Color.Blue => 4
    }
    return match (n) {
        1 | 2 => a
        2 => 9
        _ => 0
    }
}
";
        let lints = run(src);
        let hits = by_rule(&lints, "no-duplicate-match-arms");
        assert_eq!(
            hits.len(),
            2,
            "expected duplicate match arms (Color.Red and 2), got {hits:?}"
        );
    }

    #[test]
    fn no_dupe_keys_detects_literal_and_ignores_dynamic_keys() {
        let src = "\
function f(k: string): Map<string, int> {
    const d = Map { [k]: 1, [k]: 2 }
    return Map { \"a\": 1, \"b\": 2, \"a\": 3 }
}
";
        let lints = run(src);
        let hits = by_rule(&lints, "no-dupe-keys");
        assert_eq!(hits.len(), 1, "expected 1 duplicate map key, got {hits:?}");
    }

    #[test]
    fn no_loss_of_precision_precision_bounds() {
        let src = "\
function f() {
    const ok1 = 0.1
    const ok2 = 0.100
    const ok3 = 9007199254740992.0
    const bad1 = 9007199254740993.0
    const bad2 = 0.1234567890123456789
    const bad3 = 1e500
    const bad4 = 1e-400
    const ok_zero = 0.000
}
";
        let lints = run(src);
        let hits = by_rule(&lints, "no-loss-of-precision");
        assert_eq!(
            hits.len(),
            4,
            "expected 4 precision-loss floats, got {hits:?}"
        );
    }

    #[test]
    fn no_template_curly_in_string_respects_escapes_and_templates() {
        let src = "\
function greet(name: string, key: string): string {
    const escaped = \"hello \\${name}\"
    const real = `hello ${name} \\${name}`
    const bad = \"hello \\\"${name}\\\" `ok`\"
    const docs = \"check that every `${` has its `}`.\"
    const map = Map { \"${key}\": 1 }
    return match (key) {
        \"${name}\" => bad
        _ => real
    }
}
";
        let lints = run(src);
        let hits = by_rule(&lints, "no-template-curly-in-string");
        assert_eq!(
            hits.len(),
            3,
            "expected hits for string expr, docs prose, and map key: {hits:?}"
        );
        let fix = hits[0]
            .fix
            .as_ref()
            .unwrap_or_else(|| panic!("expected suggestion fix"));
        assert_eq!(fix.kind, FixKind::Suggestion, "fix must be Suggestion");
        let fixed = apply_single_fix(src, fix);
        assert!(
            fixed.contains("const bad = `hello \"${name}\" \\`ok\\``"),
            "unexpected fix output:\n{fixed}"
        );
        assert!(
            hits[1].fix.is_none(),
            "unparseable template literal fix must be omitted: {:?}",
            hits[1]
        );
        let map_fix = hits[2]
            .fix
            .as_ref()
            .unwrap_or_else(|| panic!("expected suggestion fix on map key"));
        let fixed_map = apply_single_fix(src, map_fix);
        assert!(
            fixed_map.contains("Map { [`${key}`]: 1 }"),
            "expected bracketed template map key:\n{fixed_map}"
        );
    }

    #[test]
    fn test_title_rules_cover_identical_acronym_and_unicode() {
        let src = "\
test \"Add numbers\" {
}
test \"HTTP client works\" {
}
test \"Add numbers\" {
}
test \"Äpfel test\" {
}
";
        let lints = run(src);
        let ident = by_rule(&lints, "test/no-identical-title");
        assert_eq!(
            ident.len(),
            1,
            "expected 1 identical test title, got {ident:?}"
        );

        let lower = by_rule(&lints, "test/prefer-lowercase-title");
        assert_eq!(
            lower.len(),
            3,
            "expected 3 non-acronym capitalized test titles, got {lower:?}"
        );
        let unicode_fix = lower[2]
            .fix
            .as_ref()
            .unwrap_or_else(|| panic!("expected suggestion fix on unicode title"));
        assert_eq!(unicode_fix.kind, FixKind::Suggestion, "must be Suggestion");
        let fixed = apply_single_fix(src, unicode_fix);
        assert!(
            fixed.contains("test \"äpfel test\""),
            "expected unicode lowercasing:\n{fixed}"
        );
    }

    #[test]
    fn no_debug_print_skips_tests_and_shadowed_print() {
        let src = "\
function helper() {
    print(\"debug\")
}
function custom(print: int) {
    // shadowed parameter is not the prelude print
}
test \"in test\" {
    print(\"allowed in tests\")
}
";
        let lints = run(src);
        let hits = by_rule(&lints, "no-debug-print");
        assert_eq!(hits.len(), 1, "expected only 1 debug print, got {hits:?}");

        let shadowed = "\
function print(msg: string) {}
function caller() {
    print(\"user func\")
}
";
        let shadowed_lints = run(shadowed);
        assert!(
            by_rule(&shadowed_lints, "no-debug-print").is_empty(),
            "user function `print` should shadow prelude print"
        );
    }

    #[test]
    fn no_empty_skips_blocks_with_comments() {
        let src = "\
function f(c: bool, xs: Array<int>): int {
    if (c) {} else {
        // intentional
    }
    while (false) {}
    for (const x of xs) {}
    return match (c) {
        true => {}
        false => {
            1
        }
    }
}
";
        let lints = run(src);
        let hits = by_rule(&lints, "no-empty");
        assert_eq!(
            hits.len(),
            4,
            "expected 4 empty uncommented blocks, got {hits:?}"
        );
        assert!(
            hits.iter().all(|h| h.unnecessary),
            "no-empty must set unnecessary = true"
        );
    }

    #[test]
    fn no_lone_blocks_checks_stmt_and_plain_block_expr_stmt() {
        let src = "\
function f() {
    unsafe {
        let a = 1
    }
    ({
        let b = 2
    })
    ({
        helper()
    })
}
function helper() {}
";
        let lints = run(src);
        let hits = by_rule(&lints, "no-lone-blocks");
        assert_eq!(
            hits.len(),
            1,
            "expected 1 lone block without VarStmt, got {hits:?}"
        );
        assert!(hits[0].unnecessary, "no-lone-blocks must set unnecessary");

        // Verify direct `Stmt::BlockStmt` AST form without `is_unsafe`
        let file = parser::parse("function f() {}\n", 1)
            .unwrap_or_else(|err| panic!("parse failed: {}", err.message))
            .file;
        let mut funcs = (*file).clone();
        let inner_stmt =
            Arc::make_mut(&mut funcs.arena).alloc_stmt(Stmt::BlockStmt(Box::new(Block {
                pos: Pos {
                    line: 1,
                    column: 14,
                },
                end: Pos {
                    line: 1,
                    column: 15,
                },
                is_unsafe: false,
                keyword_pos: None,
                statements: Vec::new(),
            })));
        let mut decls = funcs.declarations.to_vec();
        if let Decl::Func(func) = &mut decls[0] {
            let mut f = (**func).clone();
            f.body = Some(Block {
                pos: Pos {
                    line: 1,
                    column: 14,
                },
                end: Pos {
                    line: 1,
                    column: 15,
                },
                is_unsafe: false,
                keyword_pos: None,
                statements: vec![inner_stmt],
            });
            *func = Arc::new(f);
        }
        funcs.declarations = Arc::from(decls);
        let file = Arc::new(funcs);
        let line_index = LineIndex::new("function f() {}\n");
        let ctx = AstLintContext {
            file: &file,
            text: "function f() {}\n",
            tokens: &[],
            comments: &[],
            line_index: &line_index,
            file_path: "a.nra",
            user_line_count: 1,
        };
        let ast_raw = super::check_with_mask(&ctx, None, AST_RULES_MASK);
        let ast_hits = by_rule(&ast_raw, "no-lone-blocks");
        assert_eq!(
            ast_hits.len(),
            1,
            "direct Stmt::BlockStmt must trigger no-lone-blocks: {ast_hits:?}"
        );
    }

    #[test]
    fn no_unneeded_boolean_if_statement_and_expr_and_negation() {
        let src = "\
function f(a: bool, b: bool): bool {
    const t1 = a ? true : false
    const t2 = if (a && b) { return false } else { return true }
    if (!a) {
        return false
    } else {
        return true
    }
}
function g(a: bool, b: bool): bool {
    if (a) {
        return true
    } else if (b) {
        return true
    } else {
        return false
    }
}
function h(a: bool): bool {
    if (a) {
        // keep this branch comment
        return true
    } else {
        return false
    }
}
";
        let lints = run(src);
        let hits = by_rule(&lints, "no-unneeded-boolean-if");
        assert_eq!(hits.len(), 5, "expected 5 boolean-if hits, got {hits:?}");
        assert!(
            hits[..4]
                .iter()
                .all(|hit| hit.fix.as_ref().map(|f| f.kind) == Some(FixKind::SafeFix)),
            "expected SafeFix on uncommented cases: {:?}",
            &hits[..4]
        );
        assert!(
            hits[4].fix.is_none(),
            "expected no SafeFix when branch holds a comment: {:?}",
            hits[4]
        );
        let fixed_t2 = apply_single_fix(
            src,
            hits[1]
                .fix
                .as_ref()
                .unwrap_or_else(|| panic!("missing t2 fix")),
        );
        assert!(
            fixed_t2.contains("const t2 = !(a && b)"),
            "expected negated binary expression:\n{fixed_t2}"
        );
        let fixed_stmt = apply_single_fix(
            src,
            hits[2]
                .fix
                .as_ref()
                .unwrap_or_else(|| panic!("missing stmt fix")),
        );
        assert!(
            fixed_stmt.contains("    return a\n"),
            "expected double negation to simplify to `return a`:\n{fixed_stmt}"
        );
        let fixed_else_if = apply_single_fix(
            src,
            hits[3]
                .fix
                .as_ref()
                .unwrap_or_else(|| panic!("missing else-if fix")),
        );
        assert!(
            fixed_else_if.contains("else { return b }"),
            "expected `else if` branch fix to wrap in braces:\n{fixed_else_if}"
        );
    }

    #[test]
    fn no_useless_return_removes_trailing_bare_returns_only() {
        let src = "\
function f(c: bool) {
    if (c) {
        return
    }
    doWork()
    return
}
function branchGuard(a: bool, b: bool) {
    if (a) {
        doWork()
    } else if (b) {
        return
    } else {
        doWork()
        return
    }
}
function soloFn() {
    return
}
function doWork() {}
";
        let lints = run(src);
        let hits = by_rule(&lints, "no-useless-return");
        assert_eq!(
            hits.len(),
            3,
            "early/solo branch returns must be skipped; trailing & solo fn returns flagged: {hits:?}"
        );
        assert!(
            hits.iter().all(|h| h.unnecessary),
            "no-useless-return must be unnecessary"
        );
        let fix = hits[0]
            .fix
            .as_ref()
            .unwrap_or_else(|| panic!("expected SafeFix"));
        assert_eq!(fix.kind, FixKind::SafeFix, "must be SafeFix");
        let fixed = apply_single_fix(src, fix);
        assert!(
            !fixed.contains("    doWork()\n    return\n}\nfunction branchGuard"),
            "expected clean line deletion in f():\n{fixed}"
        );
        assert!(
            fixed.contains("    } else if (b) {\n        return\n    } else {"),
            "solo return in else-if must remain untouched:\n{fixed}"
        );
    }

    #[test]
    fn no_useless_rename_and_struct_field_shorthand() {
        let src = "\
import { foo as foo, bar as baz } from \"./mod\"
struct Point { x: int, y: int }
function f(x: int, p: Point) {
    const { x: x, y: wy } = p
    const { y } = p
    const q = Point { x: x, y: y + 1 }
    const r = Point { x, y: x }
}
";
        let lints = run(src);
        let rename = by_rule(&lints, "no-useless-rename");
        assert_eq!(
            rename.len(),
            2,
            "expected 2 useless renames, got {rename:?}"
        );
        assert!(
            rename.iter().all(|r| r.unnecessary),
            "no-useless-rename must be unnecessary"
        );
        assert_eq!(
            apply_single_fix(
                src,
                rename[0]
                    .fix
                    .as_ref()
                    .unwrap_or_else(|| panic!("missing import fix"))
            )
            .lines()
            .next(),
            Some("import { foo, bar as baz } from \"./mod\""),
            "import fix mismatch"
        );

        let shorthand = by_rule(&lints, "struct-field-shorthand");
        assert_eq!(
            shorthand.len(),
            1,
            "expected 1 struct-field-shorthand, got {shorthand:?}"
        );
        let fixed_shorthand = apply_single_fix(
            src,
            shorthand[0]
                .fix
                .as_ref()
                .unwrap_or_else(|| panic!("missing shorthand fix")),
        );
        assert!(
            fixed_shorthand.contains("Point { x, y: y + 1 }"),
            "expected shorthand fix:\n{fixed_shorthand}"
        );
    }

    #[test]
    fn yoda_handles_parens_and_unicode() {
        let src = "\
function f(x: int, s: string, flag: bool): bool {
    const a = 0 == x
    const b = \"条件\" != s && \"文字\" == s
    const c = (1) == (x + 2)
    const d = 1 == 2
    const e = 0 < x && x < 10
    return a && b && c && d && e && (true == flag)
}
";
        let lints = run(src);
        let hits = by_rule(&lints, "yoda");
        assert_eq!(hits.len(), 5, "expected 5 yoda hits, got {hits:?}");
        let fixed_b0 = apply_single_fix(
            src,
            hits[1]
                .fix
                .as_ref()
                .unwrap_or_else(|| panic!("missing first unicode yoda fix")),
        );
        assert!(
            fixed_b0.contains("s != \"条件\" && \"文字\" == s"),
            "expected unicode yoda swap:\n{fixed_b0}"
        );
        let fixed_b1 = apply_single_fix(
            src,
            hits[2]
                .fix
                .as_ref()
                .unwrap_or_else(|| panic!("missing second unicode yoda fix")),
        );
        assert!(
            fixed_b1.contains("\"条件\" != s && s == \"文字\""),
            "expected post-unicode column swap:\n{fixed_b1}"
        );
        let fixed_c = apply_single_fix(
            src,
            hits[3]
                .fix
                .as_ref()
                .unwrap_or_else(|| panic!("missing paren yoda fix")),
        );
        assert!(
            fixed_c.contains("(x + 2) == (1)"),
            "expected parenthesized yoda swap:\n{fixed_c}"
        );
    }

    #[test]
    fn deep_ast_lint_survives_2mib_stack() {
        let mut src = String::from("function f(x: int): int {\n    return ");
        for _ in 0..1800 {
            src.push_str("1 + ");
        }
        src.push_str("x\n}\n");
        let handle = std::thread::Builder::new()
            .stack_size(2 * 1024 * 1024)
            .spawn(move || run(&src))
            .unwrap_or_else(|err| panic!("thread spawn failed: {err}"));
        let lints = handle
            .join()
            .unwrap_or_else(|_| panic!("deep AST lint overflowed stack"));
        assert!(
            lints.is_empty(),
            "expected clean deep addition chain, got {lints:?}"
        );
    }
}
