//! Semantic and type-aware lint rules (`21` through `27`)

use indexmap::IndexMap;
use nox_check::check::check::{BodyInfo, BodyRef, BodyRoot};
use nox_check::types::Type;
use nox_syntax::arena::{AstArena, ExprId, PatId, StmtId};
use nox_syntax::ast::{
    Block, CallExprData, Expr, FuncDecl, ImportDecl, NodeId, Pattern, Pos, Stmt, TestDecl,
};
use nox_syntax::fixes;
use nox_syntax::lexer::{Symbol, TokenKind};
use rustc_hash::{FxHashMap, FxHashSet};
use smol_str::SmolStr;

use crate::catalog::{RuleId, TYPE_AWARE_RULES_MASK};
use crate::config::FixKind;
use crate::rules::{AstLintContext, LintEdit, LintFix, RawLint, SemanticContext};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum BodyKey {
    Func(Pos),
    Block(Pos),
    Expr(Pos),
}

pub(crate) struct SemanticRules<'a, 'b> {
    ctx: &'a AstLintContext<'b>,
    mask: u32,
    semantic: Option<SemanticContext<'a>>,
    bodies_by_root: FxHashMap<BodyKey, &'a BodyInfo>,
    active_body: Option<&'a BodyInfo>,
    local_names: Vec<SmolStr>,
    track_ast_locals: bool,
    pub(crate) loop_depth: usize,
    std_aliases: ImportAliases,
}

#[derive(Default)]
struct ImportAliases {
    str_aliases: FxHashSet<SmolStr>,
    bare_str: FxHashSet<SmolStr>,
    array_aliases: FxHashSet<SmolStr>,
    bare_array_index_of: bool,
    regex_aliases: FxHashSet<SmolStr>,
    bare_regex_compile: bool,
}

impl ImportAliases {
    fn from_imports(ctx: &AstLintContext<'_>) -> Self {
        let mut aliases = Self::default();
        for import in &ctx.file.imports {
            if !ctx.is_user_pos(import.pos) {
                continue;
            }
            match import.path.as_str() {
                "std/string" => {
                    if !import.alias.is_empty() {
                        aliases.str_aliases.insert(import.alias.clone());
                    }
                    for name in &import.names {
                        if matches!(name.name.as_str(), "indexOf" | "slice" | "length") {
                            aliases.bare_str.insert(name.name.clone());
                        }
                    }
                }
                "std/array" => {
                    if !import.alias.is_empty() {
                        aliases.array_aliases.insert(import.alias.clone());
                    }
                    if import.names.iter().any(|name| name.name == "indexOf") {
                        aliases.bare_array_index_of = true;
                    }
                }
                "std/regex" => {
                    if !import.alias.is_empty() {
                        aliases.regex_aliases.insert(import.alias.clone());
                    }
                    if import.names.iter().any(|name| name.name == "compile") {
                        aliases.bare_regex_compile = true;
                    }
                }
                _ => {}
            }
        }
        aliases
    }
}

impl<'a, 'b> SemanticRules<'a, 'b> {
    pub(crate) fn new(
        ctx: &'a AstLintContext<'b>,
        semantic: Option<SemanticContext<'a>>,
        mask: u32,
    ) -> Self {
        let mut bodies_by_root = FxHashMap::default();
        if let Some(sem) = semantic
            && (mask & TYPE_AWARE_RULES_MASK) != 0
        {
            for body in &sem.checker.bodies.0 {
                if body.module != sem.module.path || !body.type_arguments.is_empty() {
                    continue;
                }
                let key = match &body.root {
                    BodyRoot::RootFunc(root) => BodyKey::Func(root.pos),
                    BodyRoot::RootBlock(_, block) => BodyKey::Block(block.pos),
                    BodyRoot::RootExpr(arena, expr_id) => BodyKey::Expr(arena[*expr_id].pos()),
                };
                bodies_by_root.entry(key).or_insert(body);
            }
        }
        let needs_aliases = semantic.is_none()
            && (mask
                & (RuleId::PreferIncludes.bit()
                    | RuleId::PreferStringStartsEndsWith.bit()
                    | RuleId::PreferStaticRegex.bit()))
                != 0;
        let std_aliases = if needs_aliases {
            ImportAliases::from_imports(ctx)
        } else {
            ImportAliases::default()
        };
        let track_ast_locals =
            semantic.is_none() && (mask & RuleId::NoUnmodifiedLoopCondition.bit()) != 0;
        Self {
            ctx,
            mask,
            semantic,
            bodies_by_root,
            active_body: None,
            local_names: Vec::new(),
            track_ast_locals,
            loop_depth: 0,
            std_aliases,
        }
    }

    #[inline]
    fn arena(&self) -> &'b AstArena {
        &self.ctx.file.arena
    }

    #[inline]
    pub(crate) const fn begin_scope(&self) -> usize {
        self.local_names.len()
    }

    #[inline]
    pub(crate) fn end_scope(&mut self, mark: usize) {
        if self.track_ast_locals {
            self.local_names.truncate(mark);
        }
    }

    #[inline]
    pub(crate) fn define_local(&mut self, name: &str) {
        if self.track_ast_locals && !name.is_empty() {
            self.local_names.push(SmolStr::new(name));
        }
    }

    pub(crate) fn define_pattern_locals(&mut self, pattern_id: PatId) {
        if !self.track_ast_locals {
            return;
        }
        let arena = self.arena();
        let mut work = vec![pattern_id];
        while let Some(current) = work.pop() {
            match &arena[current] {
                Pattern::PatName { name, .. } => self.define_local(name),
                Pattern::PatCtor { data, .. } => {
                    work.extend(data.arguments.iter().copied());
                }
                Pattern::PatTuple { arguments, .. } => {
                    work.extend(arguments.iter().copied());
                }
                Pattern::PatStruct { fields, .. } => {
                    work.extend(fields.iter().map(|field| field.pattern));
                }
                Pattern::PatArray { elements, rest, .. } => {
                    work.extend(elements.iter().copied());
                    if let Some(rest_pat) = *rest {
                        work.push(rest_pat);
                    }
                }
                Pattern::PatOr { alternatives, .. } => {
                    work.extend(alternatives.iter().copied());
                }
                Pattern::PatWildcard { .. }
                | Pattern::PatLit { .. }
                | Pattern::PatCompare { .. } => {}
            }
        }
    }

    #[inline]
    fn is_defined_local(&self, name: &str) -> bool {
        self.local_names.iter().any(|local| local == name)
    }

    #[inline]
    pub(crate) const fn swap_body(&mut self, next: Option<&'a BodyInfo>) -> Option<&'a BodyInfo> {
        std::mem::replace(&mut self.active_body, next)
    }

    pub(crate) fn find_func_body(&self, func_decl: &FuncDecl) -> Option<&'a BodyInfo> {
        self.bodies_by_root
            .get(&BodyKey::Func(func_decl.pos))
            .copied()
    }

    pub(crate) fn find_test_body(&self, test_decl: &TestDecl) -> Option<&'a BodyInfo> {
        self.bodies_by_root
            .get(&BodyKey::Block(test_decl.body.pos))
            .copied()
    }

    pub(crate) fn find_expr_body(&self, expr_id: ExprId) -> Option<&'a BodyInfo> {
        let pos = self.arena()[expr_id].pos();
        self.bodies_by_root.get(&BodyKey::Expr(pos)).copied()
    }

    #[inline]
    fn node_type(&self, node_id: NodeId) -> Option<&'a Type> {
        let _sem = self.semantic?;
        let body = self.active_body?;
        SemanticContext::find_node_type(body, node_id)
    }

    #[inline]
    fn body_ref(&self, node_id: NodeId) -> Option<&'a BodyRef> {
        let _sem = self.semantic?;
        let body = self.active_body?;
        let found = SemanticContext::find_body_ref(body, node_id);
        (!matches!(found, BodyRef::Unresolved)).then_some(found)
    }

    pub(crate) fn check_duplicate_imports(&self, out: &mut Vec<RawLint>) {
        if (self.mask & RuleId::ImportNoDuplicates.bit()) == 0 {
            return;
        }
        let mut by_path: IndexMap<&str, Vec<&ImportDecl>> = IndexMap::new();
        for import in &self.ctx.file.imports {
            if !self.ctx.is_user_pos(import.pos) {
                continue;
            }
            if !import.alias.is_empty() || import.names.is_empty() {
                continue;
            }
            by_path
                .entry(import.path.as_str())
                .or_default()
                .push(import);
        }

        for group in by_path.into_values() {
            if group.len() < 2 {
                continue;
            }
            let fix = build_merge_imports_fix(self.ctx, &group);
            for (idx, dup) in group[1..].iter().enumerate() {
                let end_pos = named_import_span(self.ctx, dup.pos)
                    .map_or_else(|| line_end_pos(self.ctx, dup.pos.line), |(_, _, end)| end);
                let mut lint = RawLint::new(
                    "import/no-duplicates",
                    dup.pos,
                    end_pos,
                    format!("`\"{}\"` imported multiple times", dup.written_path),
                );
                if idx == 0
                    && let Some(merge_fix) = fix.clone()
                {
                    lint = lint.with_fix(merge_fix);
                }
                out.push(lint);
            }
        }
    }

    pub(crate) fn check_binary_expr(
        &self,
        expr_id: ExprId,
        operator: &str,
        left: ExprId,
        right: ExprId,
        out: &mut Vec<RawLint>,
    ) {
        if (self.mask & RuleId::NoSelfCompare.bit()) != 0 {
            self.check_self_compare(expr_id, operator, left, right, out);
        }
        let matched_starts_ends = (self.mask & RuleId::PreferStringStartsEndsWith.bit()) != 0
            && self.check_binary_starts_ends_with(expr_id, operator, left, right, out);
        if !matched_starts_ends && (self.mask & RuleId::PreferIncludes.bit()) != 0 {
            self.check_binary_includes(expr_id, operator, left, right, out);
        }
    }

    fn check_self_compare(
        &self,
        expr_id: ExprId,
        operator: &str,
        left: ExprId,
        right: ExprId,
        out: &mut Vec<RawLint>,
    ) {
        if !matches!(
            operator,
            "==" | "!=" | "===" | "!==" | "<" | "<=" | ">" | ">="
        ) {
            return;
        }
        let arena = self.arena();
        if !is_pure_comparable_expr(arena, left) || !exprs_equal(arena, left, right) {
            return;
        }
        let (start, end) = self.ctx.expr_span(expr_id);
        let mut lint = RawLint::new("no-self-compare", start, end, "comparing a value to itself");
        if matches!(operator, "==" | "!=")
            && matches!(
                self.node_type(arena[left].id()),
                Some(Type::TF64 | Type::TF32)
            )
        {
            lint = lint.with_hint("consider `Float.isNan(x)` to check for NaN");
        }
        out.push(lint);
    }

    pub(crate) fn check_unmodified_loop_condition(
        &self,
        condition: ExprId,
        body: &Block,
        out: &mut Vec<RawLint>,
    ) {
        if (self.mask & RuleId::NoUnmodifiedLoopCondition.bit()) == 0 {
            return;
        }
        let mut cond_reads = CondReads::default();
        collect_cond_reads(self, condition, &mut cond_reads);
        if cond_reads.aborted || cond_reads.is_empty() {
            return;
        }
        let mut body_effects = LoopBodySummary::default();
        scan_loop_block(self, body, 0, 0, &mut body_effects);
        if body_effects.exits_outer {
            return;
        }
        let modified = cond_reads
            .local_ids
            .iter()
            .any(|id| body_effects.modified_ids.contains(id))
            || cond_reads
                .names
                .iter()
                .any(|name| body_effects.modified_names.contains(name));
        if modified {
            return;
        }
        let (start, end) = self.ctx.expr_span(condition);
        out.push(RawLint::new(
            "no-unmodified-loop-condition",
            start,
            end,
            "loop condition depends only on locals not modified in the loop body",
        ));
    }

    pub(crate) fn check_prefer_template(&self, expr_id: ExprId, out: &mut Vec<RawLint>) -> bool {
        if (self.mask & RuleId::PreferTemplate.bit()) == 0 {
            return false;
        }
        let arena = self.arena();
        let parts = flatten_plus_chain(arena, expr_id);
        if parts.len() < 2 {
            return false;
        }
        let is_string_type = if self.semantic.is_some() {
            matches!(self.node_type(arena[expr_id].id()), Some(Type::TStr))
        } else {
            parts.iter().any(|&part_id| {
                matches!(
                    &arena[part_id],
                    Expr::StringLit { value, .. } if !value.is_empty()
                ) || matches!(arena[part_id], Expr::TemplateLit { .. })
            })
        };
        if !is_string_type {
            return false;
        }
        let has_non_empty_string_lit = parts.iter().any(|&part_id| {
            matches!(&arena[part_id], Expr::StringLit { value, .. } if !value.is_empty())
        });
        let has_dynamic_part = parts
            .iter()
            .any(|&part_id| !matches!(arena[part_id], Expr::StringLit { .. }));
        if !has_non_empty_string_lit || !has_dynamic_part {
            return false;
        }

        let (start, end) = self.ctx.expr_span(expr_id);
        let mut lint = RawLint::new(
            "prefer-template",
            start,
            end,
            "prefer a template string over string concatenation with `+`",
        );
        if !self.ctx.has_comment_between(start, end)
            && let Some(template_text) = build_template_replacement(self.ctx, &parts)
        {
            lint = lint.with_fix(LintFix::new(
                "use template literal",
                FixKind::SafeFix,
                vec![LintEdit::new(start, end, template_text)],
            ));
        }
        out.push(lint);
        true
    }

    pub(crate) fn check_is_expr(&self, expr_id: ExprId, out: &mut Vec<RawLint>) {
        let want_starts_ends = (self.mask & RuleId::PreferStringStartsEndsWith.bit()) != 0;
        let want_includes = (self.mask & RuleId::PreferIncludes.bit()) != 0;
        if !want_starts_ends && !want_includes {
            return;
        }
        let arena = self.arena();
        let Expr::IsExpr {
            subject, pattern, ..
        } = arena[expr_id]
        else {
            return;
        };
        if let Some(call) = self.classify_index_of(subject) {
            if call.kind == IndexOfKind::Str && is_some_zero_pattern(arena, pattern) {
                if want_starts_ends {
                    self.emit_call_rewrite(
                        "prefer-string-starts-ends-with",
                        expr_id,
                        call,
                        false,
                        "startsWith",
                        "prefer `Str.startsWith` over comparing `Str.indexOf` with `0`",
                        out,
                    );
                }
                return;
            }
            if want_includes {
                if is_some_wildcard_pattern(arena, pattern) {
                    self.emit_includes_lint(expr_id, call, false, out);
                } else if is_none_pattern(arena, pattern) {
                    self.emit_includes_lint(expr_id, call, true, out);
                }
            }
            return;
        }
        if want_starts_ends
            && let Some((slice_target, prefix_expr)) = self.classify_suffix_slice(subject)
            && is_some_ident_or_lit_matching(arena, pattern, prefix_expr)
        {
            self.emit_ends_with_lint(expr_id, slice_target, prefix_expr, subject, false, out);
        }
    }

    fn emit_ends_with_lint(
        &self,
        expr_id: ExprId,
        slice_target: ExprId,
        prefix_expr: ExprId,
        slice_call: ExprId,
        negated: bool,
        out: &mut Vec<RawLint>,
    ) {
        let haystack_text = self.expr_text(slice_target);
        let needle_text = self.expr_text(prefix_expr);
        if haystack_text.is_empty() || needle_text.is_empty() {
            return;
        }
        let (start, end) = self.ctx.expr_span(expr_id);
        let ends_with = self.replace_method_name(slice_call, "endsWith");
        let bang = if negated { "!" } else { "" };
        let mut lint = RawLint::new(
            "prefer-string-starts-ends-with",
            start,
            end,
            "prefer `Str.endsWith` over slicing the end of the string",
        );
        if !self.ctx.has_comment_between(start, end) {
            lint = lint.with_fix(LintFix::new(
                "use `Str.endsWith`",
                FixKind::SafeFix,
                vec![LintEdit::new(
                    start,
                    end,
                    format!("{bang}{ends_with}({haystack_text}, {needle_text})"),
                )],
            ));
        }
        out.push(lint);
    }

    fn check_binary_starts_ends_with(
        &self,
        expr_id: ExprId,
        operator: &str,
        left: ExprId,
        right: ExprId,
        out: &mut Vec<RawLint>,
    ) -> bool {
        if operator != "==" && operator != "!=" {
            return false;
        }
        let arena = self.arena();
        let negated = operator == "!=";
        if let Some((_call_expr, call, other)) = self.match_binary_index_of(left, right)
            && call.kind == IndexOfKind::Str
            && (is_int_zero(arena, other) || is_some_zero_expr(arena, other))
        {
            self.emit_call_rewrite(
                "prefer-string-starts-ends-with",
                expr_id,
                call,
                negated,
                "startsWith",
                "prefer `Str.startsWith` over comparing `Str.indexOf` with `0`",
                out,
            );
            return true;
        }
        if let Some((slice_target, prefix_expr, slice_call)) =
            self.match_binary_suffix_slice(left, right)
        {
            self.emit_ends_with_lint(expr_id, slice_target, prefix_expr, slice_call, negated, out);
            return true;
        }
        false
    }

    fn check_binary_includes(
        &self,
        expr_id: ExprId,
        operator: &str,
        left: ExprId,
        right: ExprId,
        out: &mut Vec<RawLint>,
    ) {
        let arena = self.arena();
        if let Some(call) = self.classify_index_of(left) {
            let negated = match operator {
                "!=" if is_minus_one(arena, right) || is_none_expr(arena, right) => Some(false),
                "==" if is_minus_one(arena, right) || is_none_expr(arena, right) => Some(true),
                ">=" if is_int_zero(arena, right) => Some(false),
                "<" if is_int_zero(arena, right) => Some(true),
                _ => None,
            };
            if let Some(is_negated) = negated {
                self.emit_includes_lint(expr_id, call, is_negated, out);
                return;
            }
        }
        if let Some(call) = self.classify_index_of(right) {
            let negated = match operator {
                "!=" if is_minus_one(arena, left) || is_none_expr(arena, left) => Some(false),
                "==" if is_minus_one(arena, left) || is_none_expr(arena, left) => Some(true),
                "<=" if is_int_zero(arena, left) => Some(false),
                ">" if is_int_zero(arena, left) => Some(true),
                _ => None,
            };
            if let Some(is_negated) = negated {
                self.emit_includes_lint(expr_id, call, is_negated, out);
            }
        }
    }

    fn emit_includes_lint(
        &self,
        expr_id: ExprId,
        call: IndexOfCall,
        negated: bool,
        out: &mut Vec<RawLint>,
    ) {
        let message = match call.kind {
            IndexOfKind::Str => "prefer `Str.contains` over checking `Str.indexOf`",
            IndexOfKind::Array => "prefer `Arrays.contains` over checking `Arrays.indexOf`",
        };
        self.emit_call_rewrite(
            "prefer-includes",
            expr_id,
            call,
            negated,
            "contains",
            message,
            out,
        );
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "shared rewrite builder for prefer-includes and prefer-string-starts-ends-with"
    )]
    fn emit_call_rewrite(
        &self,
        rule: &'static str,
        expr_id: ExprId,
        call: IndexOfCall,
        negated: bool,
        new_method: &str,
        message: &str,
        out: &mut Vec<RawLint>,
    ) {
        let (start, end) = self.ctx.expr_span(expr_id);
        let haystack = self.expr_text(call.first_arg);
        let needle = self.expr_text(call.second_arg);
        let mut lint = RawLint::new(rule, start, end, message);
        if !haystack.is_empty() && !needle.is_empty() && !self.ctx.has_comment_between(start, end) {
            let target_fn = self.replace_method_name(call.call_expr, new_method);
            let bang = if negated { "!" } else { "" };
            let replacement = format!("{bang}{target_fn}({haystack}, {needle})");
            lint = lint.with_fix(LintFix::new(
                format!("replace with `{bang}{target_fn}`"),
                FixKind::SafeFix,
                vec![LintEdit::new(start, end, replacement)],
            ));
        }
        out.push(lint);
    }

    pub(crate) fn check_prefer_static_regex(
        &self,
        expr_id: ExprId,
        call_id: NodeId,
        data: &CallExprData,
        out: &mut Vec<RawLint>,
    ) {
        if (self.mask & RuleId::PreferStaticRegex.bit()) == 0
            || self.loop_depth == 0
            || data.arguments.is_empty()
        {
            return;
        }
        let arena = self.arena();
        if !matches!(arena[data.arguments[0].value], Expr::StringLit { .. }) {
            return;
        }
        let is_regex_compile = self.semantic.map_or_else(
            || match &arena[data.callee] {
                Expr::FieldExpr { target, name, .. } if name == "compile" => {
                    matches!(
                        &arena[*target],
                        Expr::Ident { name: alias, .. }
                            if self.std_aliases.regex_aliases.contains(alias) || alias == "Regex"
                    )
                }
                Expr::Ident { name, .. } if name == "compile" => {
                    self.std_aliases.bare_regex_compile
                }
                _ => false,
            },
            |sem| {
                matches!(
                    self.body_ref(call_id),
                    Some(BodyRef::Function(func_index))
                        if sem.checker.functions[*func_index].module == "std/regex"
                            && sem.checker.functions[*func_index].declaration.name == "compile"
                )
            },
        );
        if !is_regex_compile {
            return;
        }
        let (start, end) = self.ctx.expr_span(expr_id);
        out.push(RawLint::new(
            "prefer-static-regex",
            start,
            end,
            "compiling a constant regex inside a loop repeats compilation on every iteration; hoist it to a top-level `const`",
        ));
    }

    fn match_binary_index_of(
        &self,
        left: ExprId,
        right: ExprId,
    ) -> Option<(ExprId, IndexOfCall, ExprId)> {
        if let Some(call) = self.classify_index_of(left) {
            return Some((left, call, right));
        }
        if let Some(call) = self.classify_index_of(right) {
            return Some((right, call, left));
        }
        None
    }

    fn classify_index_of(&self, expr_id: ExprId) -> Option<IndexOfCall> {
        let arena = self.arena();
        let Expr::CallExpr { id, data, .. } = &arena[expr_id] else {
            return None;
        };
        if data.arguments.len() != 2 || data.arguments.iter().any(|arg| arg.is_mutable) {
            return None;
        }
        let kind = if let Some(sem) = self.semantic {
            match self.body_ref(*id)? {
                BodyRef::Builtin(idx)
                    if sem.checker.registry.functions[*idx].name == "Str.indexOf" =>
                {
                    IndexOfKind::Str
                }
                BodyRef::Function(func_index)
                    if matches!(
                        sem.checker.functions[*func_index].module.as_str(),
                        "std/array" | "std/ext/array"
                    ) && sem.checker.functions[*func_index].declaration.name == "indexOf" =>
                {
                    IndexOfKind::Array
                }
                _ => return None,
            }
        } else {
            match &arena[data.callee] {
                Expr::FieldExpr { target, name, .. } if name == "indexOf" => {
                    let Expr::Ident { name: alias, .. } = &arena[*target] else {
                        return None;
                    };
                    if self.std_aliases.str_aliases.contains(alias) || alias == "Str" {
                        IndexOfKind::Str
                    } else if self.std_aliases.array_aliases.contains(alias) || alias == "Arrays" {
                        IndexOfKind::Array
                    } else {
                        return None;
                    }
                }
                Expr::Ident { name, .. } if name == "indexOf" => {
                    if self.std_aliases.bare_str.contains("indexOf") {
                        IndexOfKind::Str
                    } else if self.std_aliases.bare_array_index_of {
                        IndexOfKind::Array
                    } else {
                        return None;
                    }
                }
                _ => return None,
            }
        };
        Some(IndexOfCall {
            kind,
            call_expr: expr_id,
            first_arg: data.arguments[0].value,
            second_arg: data.arguments[1].value,
        })
    }

    fn match_binary_suffix_slice(
        &self,
        left: ExprId,
        right: ExprId,
    ) -> Option<(ExprId, ExprId, ExprId)> {
        let arena = self.arena();
        if let Some((target, prefix)) = self.classify_suffix_slice(left)
            && is_some_expr_matching(arena, right, prefix)
        {
            return Some((target, prefix, left));
        }
        if let Some((target, prefix)) = self.classify_suffix_slice(right)
            && is_some_expr_matching(arena, left, prefix)
        {
            return Some((target, prefix, right));
        }
        None
    }

    fn classify_suffix_slice(&self, expr_id: ExprId) -> Option<(ExprId, ExprId)> {
        let arena = self.arena();
        let Expr::CallExpr { id, data, .. } = &arena[expr_id] else {
            return None;
        };
        if data.arguments.len() != 3
            || !self.is_str_fn(
                *id,
                data.callee,
                "slice",
                self.std_aliases.bare_str.contains("slice"),
            )
        {
            return None;
        }
        let target = data.arguments[0].value;
        if !is_pure_comparable_expr(arena, target) {
            return None;
        }
        let Expr::BinaryExpr {
            operator,
            left: start_left,
            right: start_right,
            ..
        } = &arena[data.arguments[1].value]
        else {
            return None;
        };
        if operator != "-" {
            return None;
        }
        let len_arg_a = self.match_str_length(*start_left)?;
        let len_arg_b = self.match_str_length(*start_right)?;
        let end_arg = self.match_str_length(data.arguments[2].value)?;
        if exprs_equal(arena, len_arg_a, target)
            && exprs_equal(arena, end_arg, target)
            && is_pure_comparable_expr(arena, len_arg_b)
        {
            Some((target, len_arg_b))
        } else {
            None
        }
    }

    fn match_str_length(&self, expr_id: ExprId) -> Option<ExprId> {
        let arena = self.arena();
        let Expr::CallExpr { id, data, .. } = &arena[expr_id] else {
            return None;
        };
        if data.arguments.len() == 1
            && self.is_str_fn(
                *id,
                data.callee,
                "length",
                self.std_aliases.bare_str.contains("length"),
            )
        {
            Some(data.arguments[0].value)
        } else {
            None
        }
    }

    fn is_str_fn(
        &self,
        call_id: NodeId,
        callee: ExprId,
        method: &str,
        bare_imported: bool,
    ) -> bool {
        if let Some(sem) = self.semantic {
            return matches!(
                self.body_ref(call_id),
                Some(BodyRef::Builtin(idx))
                    if sem.checker.registry.functions[*idx].module == "std/string"
                        && sem.checker.registry.functions[*idx].key == method
            );
        }
        let arena = self.arena();
        match &arena[callee] {
            Expr::FieldExpr { target, name, .. } if name == method => {
                matches!(
                    &arena[*target],
                    Expr::Ident { name: alias, .. }
                        if self.std_aliases.str_aliases.contains(alias) || alias == "Str"
                )
            }
            Expr::Ident { name, .. } if name == method => bare_imported,
            _ => false,
        }
    }

    fn expr_text(&self, expr_id: ExprId) -> &'b str {
        let (start, end) = self.ctx.expr_span(expr_id);
        self.ctx.slice_between(start, end)
    }

    fn replace_method_name(&self, call_expr: ExprId, method: &str) -> String {
        let arena = self.arena();
        if let Expr::CallExpr { data, .. } = &arena[call_expr] {
            if let Expr::FieldExpr { target, .. } = &arena[data.callee] {
                let prefix = self.expr_text(*target);
                if !prefix.is_empty() {
                    return format!("{prefix}.{method}");
                }
            }
            return method.to_owned();
        }
        method.to_owned()
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum IndexOfKind {
    Str,
    Array,
}

#[derive(Clone, Copy)]
struct IndexOfCall {
    kind: IndexOfKind,
    call_expr: ExprId,
    first_arg: ExprId,
    second_arg: ExprId,
}

fn line_end_pos(ctx: &AstLintContext<'_>, line: i32) -> Pos {
    ctx.line_end(line)
}

fn named_import_span(ctx: &AstLintContext<'_>, start: Pos) -> Option<(Pos, Pos, Pos)> {
    let start_key = (start.line, start.column);
    let mut idx = ctx
        .tokens
        .partition_point(|token| (token.line, token.column) < start_key);
    while idx < ctx.tokens.len() && ctx.tokens[idx].symbol != Symbol::LeftBrace {
        idx += 1;
    }
    let brace_tok = ctx.tokens.get(idx)?;
    let open_pos = Pos {
        line: brace_tok.line,
        column: brace_tok.column,
    };
    let close_pos = ctx.matching_delimiter_end(open_pos, Symbol::RightBrace)?;
    let close_key = (close_pos.line, close_pos.column);
    let mut scan = ctx
        .tokens
        .partition_point(|token| (token.line, token.column) < close_key);
    // Walk past `}` to the path string so multi-line imports delete cleanly
    while scan < ctx.tokens.len() {
        let tok = &ctx.tokens[scan];
        if tok.kind == TokenKind::TokString {
            return Some((
                open_pos,
                close_pos,
                Pos {
                    line: tok.end_line,
                    column: tok.end_column,
                },
            ));
        }
        scan += 1;
    }
    None
}

fn delete_import_span_edit(ctx: &AstLintContext<'_>, start: Pos, end: Pos) -> Option<LintEdit> {
    let start_line_begin = Pos {
        line: start.line,
        column: 1,
    };
    let end_line_end = line_end_pos(ctx, end.line);
    if ctx.has_comment_between(start_line_begin, end_line_end) {
        return None;
    }
    if !ctx.slice_between(start_line_begin, start).trim().is_empty()
        || !ctx.slice_between(end, end_line_end).trim().is_empty()
    {
        return None;
    }
    let end_line_idx = usize::try_from(end.line - 1).unwrap_or(0);
    if end_line_idx + 1 < ctx.line_index.line_count() {
        Some(LintEdit::delete(
            start_line_begin,
            Pos {
                line: end.line + 1,
                column: 1,
            },
        ))
    } else {
        Some(LintEdit::delete(start_line_begin, end_line_end))
    }
}

fn build_merge_imports_fix(ctx: &AstLintContext<'_>, group: &[&ImportDecl]) -> Option<LintFix> {
    let first = group[0];
    let (open_pos, close_pos, _) = named_import_span(ctx, first.pos)?;
    if ctx.has_comment_between(open_pos, close_pos) {
        return None;
    }

    let mut seen: FxHashSet<(&str, &str)> = FxHashSet::default();
    let mut specifiers = Vec::new();
    for import in group {
        for spec in &import.names {
            if seen.insert((spec.name.as_str(), spec.local.as_str())) {
                if spec.local == spec.name {
                    specifiers.push(spec.name.to_string());
                } else {
                    specifiers.push(format!("{} as {}", spec.name, spec.local));
                }
            }
        }
    }

    let mut edits = vec![LintEdit::new(
        open_pos,
        close_pos,
        format!("{{ {} }}", specifiers.join(", ")),
    )];
    for dup in &group[1..] {
        let (_, _, dup_end) = named_import_span(ctx, dup.pos)?;
        let edit = delete_import_span_edit(ctx, dup.pos, dup_end)?;
        edits.push(edit);
    }
    Some(LintFix::new(
        "merge duplicate imports",
        FixKind::SafeFix,
        edits,
    ))
}

#[derive(Default)]
struct CondReads {
    local_ids: FxHashSet<i32>,
    names: FxHashSet<SmolStr>,
    aborted: bool,
}

impl CondReads {
    fn is_empty(&self) -> bool {
        self.local_ids.is_empty() && self.names.is_empty()
    }
}

fn collect_cond_reads(rules: &SemanticRules<'_, '_>, expr_id: ExprId, reads: &mut CondReads) {
    let arena = rules.arena();
    let mut work = vec![expr_id];
    while let Some(current) = work.pop() {
        if reads.aborted {
            return;
        }
        match &arena[current] {
            Expr::CallExpr { .. }
            | Expr::AwaitExpr { .. }
            | Expr::AsyncExpr { .. }
            | Expr::ArrowExpr { .. } => {
                reads.aborted = true;
                return;
            }
            Expr::Ident { id, name, .. } => {
                if let Some(body_ref) = rules.body_ref(*id) {
                    if let BodyRef::Local(local_idx) = *body_ref {
                        if matches!(rules.node_type(*id), Some(Type::TBox(_) | Type::TPtr(_))) {
                            reads.aborted = true;
                            return;
                        }
                        reads.local_ids.insert(local_idx);
                    }
                } else if rules.is_defined_local(name) {
                    reads.names.insert(name.clone());
                }
            }
            Expr::FieldExpr { target, .. } => work.push(*target),
            Expr::IndexExpr { target, index, .. } => {
                work.push(*index);
                work.push(*target);
            }
            Expr::UnaryExpr { operand, .. } => work.push(*operand),
            Expr::BinaryExpr { left, right, .. } => {
                work.push(*right);
                work.push(*left);
            }
            Expr::IsExpr { subject, .. } => work.push(*subject),
            _ => {}
        }
    }
}

#[derive(Default)]
struct LoopBodySummary {
    exits_outer: bool,
    modified_ids: FxHashSet<i32>,
    modified_names: FxHashSet<SmolStr>,
}

fn record_write_target(
    rules: &SemanticRules<'_, '_>,
    mut current: ExprId,
    summary: &mut LoopBodySummary,
) {
    let arena = rules.arena();
    loop {
        match &arena[current] {
            Expr::Ident { id, name, .. } => {
                if let Some(BodyRef::Local(local_idx)) = rules.body_ref(*id) {
                    summary.modified_ids.insert(*local_idx);
                } else if rules.track_ast_locals {
                    summary.modified_names.insert(name.clone());
                }
                return;
            }
            Expr::FieldExpr { target: base, .. } | Expr::IndexExpr { target: base, .. } => {
                current = *base;
            }
            _ => return,
        }
    }
}

fn scan_loop_block(
    rules: &SemanticRules<'_, '_>,
    block: &Block,
    inner_loops: usize,
    arrow_depth: usize,
    summary: &mut LoopBodySummary,
) {
    for &stmt_id in &block.statements {
        scan_loop_stmt(rules, stmt_id, inner_loops, arrow_depth, summary);
    }
}

fn scan_loop_stmt(
    rules: &SemanticRules<'_, '_>,
    stmt_id: StmtId,
    inner_loops: usize,
    arrow_depth: usize,
    summary: &mut LoopBodySummary,
) {
    let arena = rules.arena();
    match &arena[stmt_id] {
        Stmt::BlockStmt(block) => {
            scan_loop_block(rules, block, inner_loops, arrow_depth, summary);
        }
        Stmt::VarStmt(data) => {
            scan_loop_expr(rules, data.value, inner_loops, arrow_depth, summary);
        }
        Stmt::AssignStmt { target, value, .. } | Stmt::CompoundAssignStmt { target, value, .. } => {
            record_write_target(rules, *target, summary);
            scan_loop_expr(rules, *target, inner_loops, arrow_depth, summary);
            scan_loop_expr(rules, *value, inner_loops, arrow_depth, summary);
        }
        Stmt::ExprStmt { expression, .. } => {
            scan_loop_expr(rules, *expression, inner_loops, arrow_depth, summary);
        }
        Stmt::ReturnStmt { value, .. } => {
            if arrow_depth == 0 {
                summary.exits_outer = true;
            }
            if let Some(expr) = *value {
                scan_loop_expr(rules, expr, inner_loops, arrow_depth, summary);
            }
        }
        Stmt::YieldStmt(data) => {
            if arrow_depth == 0 {
                summary.exits_outer = true;
            }
            scan_loop_expr(rules, data.value, inner_loops, arrow_depth, summary);
        }
        Stmt::BreakStmt { label, .. } => {
            if !label.is_empty() || (inner_loops == 0 && arrow_depth == 0) {
                summary.exits_outer = true;
            }
        }
        Stmt::ContinueStmt { .. } => {}
        Stmt::IfStmt(data) => {
            let mut cur_data = data.as_ref();
            loop {
                scan_loop_expr(rules, cur_data.condition, inner_loops, arrow_depth, summary);
                scan_loop_block(rules, &cur_data.then, inner_loops, arrow_depth, summary);
                let Some(else_id) = cur_data.or_else else {
                    break;
                };
                if let Stmt::IfStmt(next_data) = &arena[else_id] {
                    cur_data = next_data.as_ref();
                    continue;
                }
                scan_loop_stmt(rules, else_id, inner_loops, arrow_depth, summary);
                break;
            }
        }
        Stmt::WhileStmt(data) => {
            scan_loop_expr(rules, data.condition, inner_loops, arrow_depth, summary);
            scan_loop_block(rules, &data.body, inner_loops + 1, arrow_depth, summary);
        }
        Stmt::CForStmt(data) => {
            if let Some(init_stmt) = data.init {
                scan_loop_stmt(rules, init_stmt, inner_loops, arrow_depth, summary);
            }
            if let Some(cond_expr) = data.condition {
                scan_loop_expr(rules, cond_expr, inner_loops, arrow_depth, summary);
            }
            scan_loop_block(rules, &data.body, inner_loops + 1, arrow_depth, summary);
            if let Some(step_stmt) = data.step {
                scan_loop_stmt(rules, step_stmt, inner_loops + 1, arrow_depth, summary);
            }
        }
        Stmt::ForStmt(data) => {
            scan_loop_expr(rules, data.iterable, inner_loops, arrow_depth, summary);
            scan_loop_block(rules, &data.body, inner_loops + 1, arrow_depth, summary);
        }
    }
}

fn scan_loop_expr(
    rules: &SemanticRules<'_, '_>,
    expr_id: ExprId,
    inner_loops: usize,
    arrow_depth: usize,
    summary: &mut LoopBodySummary,
) {
    let arena = rules.arena();
    let mut stack = vec![expr_id];
    while let Some(current) = stack.pop() {
        match &arena[current] {
            Expr::CallExpr { data, .. } => {
                stack.push(data.callee);
                for arg in &data.arguments {
                    if arg.is_mutable {
                        record_write_target(rules, arg.value, summary);
                    }
                    stack.push(arg.value);
                }
            }
            Expr::FieldExpr { target, .. } => stack.push(*target),
            Expr::IndexExpr { target, index, .. } => {
                stack.push(*index);
                stack.push(*target);
            }
            Expr::BinaryExpr { left, right, .. } => {
                stack.push(*right);
                stack.push(*left);
            }
            Expr::IsExpr { subject, .. } => stack.push(*subject),
            Expr::UnaryExpr { operand, .. } | Expr::AwaitExpr { operand, .. } => {
                stack.push(*operand);
            }
            Expr::AsyncExpr { body, .. } => stack.push(*body),
            Expr::BlockExpr { block, .. } => {
                scan_loop_block(rules, block, inner_loops, arrow_depth, summary);
            }
            Expr::MatchExpr { data, .. } => {
                stack.push(data.subject);
                for arm in &data.arms {
                    if let Some(guard) = arm.guard {
                        stack.push(guard);
                    }
                    if let Some(body) = arm.body {
                        stack.push(body);
                    }
                    if let Some(block) = &arm.block {
                        scan_loop_block(rules, block, inner_loops, arrow_depth, summary);
                    }
                }
            }
            Expr::ArrowExpr { data, .. } => {
                if let Some(body_expr) = data.body {
                    scan_loop_expr(rules, body_expr, inner_loops, arrow_depth + 1, summary);
                }
                if let Some(body_block) = &data.block {
                    scan_loop_block(rules, body_block, inner_loops, arrow_depth + 1, summary);
                }
            }
            Expr::TemplateLit { parts, .. }
            | Expr::ArrayLit {
                elements: parts, ..
            } => {
                stack.extend(parts.iter().copied());
            }
            Expr::StructLit { data, .. } => {
                for field in &data.fields {
                    stack.push(field.value);
                }
                if let Some(base) = data.spread {
                    stack.push(base);
                }
            }
            Expr::MapLit { data, .. } => {
                for (&k, &v) in data.keys.iter().zip(data.values.iter()) {
                    stack.push(k);
                    stack.push(v);
                }
            }
            _ => {}
        }
    }
}

fn flatten_plus_chain(arena: &AstArena, expr_id: ExprId) -> Vec<ExprId> {
    let mut reversed = Vec::new();
    let mut current = expr_id;
    while let Expr::BinaryExpr {
        operator,
        left,
        right,
        ..
    } = &arena[current]
        && operator == "+"
    {
        reversed.push(*right);
        current = *left;
    }
    reversed.push(current);
    reversed.reverse();
    reversed
}

fn build_template_replacement(ctx: &AstLintContext<'_>, parts: &[ExprId]) -> Option<String> {
    let mut out = String::from("`");
    for &part_id in parts {
        if let Expr::TemplateLit {
            parts: inner_parts, ..
        } = ctx.expr(part_id)
        {
            for &inner in inner_parts {
                append_template_part(ctx, inner, &mut out)?;
            }
        } else {
            append_template_part(ctx, part_id, &mut out)?;
        }
    }
    out.push('`');
    Some(out)
}

fn append_template_part(ctx: &AstLintContext<'_>, part_id: ExprId, out: &mut String) -> Option<()> {
    if let Expr::StringLit { value, .. } = ctx.expr(part_id) {
        out.push_str(&fixes::build_template_escape(value)?);
        return Some(());
    }
    let (start, end) = ctx.expr_span(part_id);
    let slice = ctx.slice_between(start, end);
    if slice.is_empty() || slice.contains('\n') {
        return None;
    }
    out.push_str("${");
    out.push_str(slice);
    out.push('}');
    Some(())
}

fn is_pure_comparable_expr(arena: &AstArena, expr_id: ExprId) -> bool {
    let mut stack = vec![expr_id];
    while let Some(current) = stack.pop() {
        match &arena[current] {
            Expr::IntLit { .. }
            | Expr::FloatLit { .. }
            | Expr::StringLit { .. }
            | Expr::CharLit { .. }
            | Expr::BoolLit { .. }
            | Expr::Ident { .. } => {}
            Expr::FieldExpr { target, .. } => stack.push(*target),
            Expr::IndexExpr { target, index, .. } => {
                stack.push(*index);
                stack.push(*target);
            }
            Expr::UnaryExpr { operand, .. } => stack.push(*operand),
            Expr::BinaryExpr { left, right, .. } => {
                stack.push(*right);
                stack.push(*left);
            }
            _ => return false,
        }
    }
    true
}

fn exprs_equal(arena: &AstArena, left: ExprId, right: ExprId) -> bool {
    let mut pairs = vec![(left, right)];
    while let Some((lhs_id, rhs_id)) = pairs.pop() {
        let matched = match (&arena[lhs_id], &arena[rhs_id]) {
            (Expr::BoolLit { value: a, .. }, Expr::BoolLit { value: b, .. }) => a == b,
            (Expr::IntLit { text: a, .. }, Expr::IntLit { text: b, .. })
            | (Expr::FloatLit { text: a, .. }, Expr::FloatLit { text: b, .. })
            | (Expr::StringLit { value: a, .. }, Expr::StringLit { value: b, .. })
            | (Expr::CharLit { value: a, .. }, Expr::CharLit { value: b, .. })
            | (Expr::Ident { name: a, .. }, Expr::Ident { name: b, .. }) => a == b,
            (
                Expr::FieldExpr {
                    target: ta,
                    name: na,
                    ..
                },
                Expr::FieldExpr {
                    target: tb,
                    name: nb,
                    ..
                },
            ) if na == nb => {
                pairs.push((*ta, *tb));
                true
            }
            (
                Expr::IndexExpr {
                    target: ta,
                    index: ia,
                    ..
                },
                Expr::IndexExpr {
                    target: tb,
                    index: ib,
                    ..
                },
            ) => {
                pairs.push((*ta, *tb));
                pairs.push((*ia, *ib));
                true
            }
            (
                Expr::UnaryExpr {
                    operator: oa,
                    operand: xa,
                    ..
                },
                Expr::UnaryExpr {
                    operator: ob,
                    operand: xb,
                    ..
                },
            ) if oa == ob => {
                pairs.push((*xa, *xb));
                true
            }
            (
                Expr::BinaryExpr {
                    operator: oa,
                    left: la,
                    right: ra,
                    ..
                },
                Expr::BinaryExpr {
                    operator: ob,
                    left: lb,
                    right: rb,
                    ..
                },
            ) if oa == ob => {
                pairs.push((*la, *lb));
                pairs.push((*ra, *rb));
                true
            }
            _ => false,
        };
        if !matched {
            return false;
        }
    }
    true
}

fn is_int_zero(arena: &AstArena, expr_id: ExprId) -> bool {
    matches!(&arena[expr_id], Expr::IntLit { text, .. } if text == "0")
}

fn is_minus_one(arena: &AstArena, expr_id: ExprId) -> bool {
    matches!(
        &arena[expr_id],
        Expr::UnaryExpr { operator, operand, .. }
            if operator == "-" && matches!(&arena[*operand], Expr::IntLit { text, .. } if text == "1")
    )
}

fn is_none_expr(arena: &AstArena, expr_id: ExprId) -> bool {
    match &arena[expr_id] {
        Expr::Ident { name, .. } => name == "None",
        Expr::FieldExpr { target, name, .. } => {
            name == "None"
                && matches!(&arena[*target], Expr::Ident { name: e, .. } if e == "Option")
        }
        _ => false,
    }
}

fn is_option_ctor_name(enum_name: &str, ctor_name: &str, wanted: &str) -> bool {
    ctor_name == wanted && (enum_name.is_empty() || enum_name == "Option")
}

fn is_some_wildcard_pattern(arena: &AstArena, pat_id: PatId) -> bool {
    matches!(
        &arena[pat_id],
        Pattern::PatCtor { data, .. }
            if is_option_ctor_name(&data.enum_name, &data.name, "Some")
                && data.arguments.len() == 1
                && matches!(arena[data.arguments[0]], Pattern::PatWildcard { .. })
    )
}

fn is_none_pattern(arena: &AstArena, pat_id: PatId) -> bool {
    match &arena[pat_id] {
        Pattern::PatName { name, .. } => name == "None",
        Pattern::PatCtor { data, .. } => {
            is_option_ctor_name(&data.enum_name, &data.name, "None") && data.arguments.is_empty()
        }
        _ => false,
    }
}

fn is_some_zero_pattern(arena: &AstArena, pat_id: PatId) -> bool {
    matches!(
        &arena[pat_id],
        Pattern::PatCtor { data, .. }
            if is_option_ctor_name(&data.enum_name, &data.name, "Some")
                && data.arguments.len() == 1
                && matches!(arena[data.arguments[0]], Pattern::PatLit { literal, .. } if is_int_zero(arena, literal))
    )
}

fn is_some_callee(arena: &AstArena, callee: ExprId) -> bool {
    match &arena[callee] {
        Expr::Ident { name, .. } => name == "Some",
        Expr::FieldExpr { target, name, .. } => {
            name == "Some"
                && matches!(&arena[*target], Expr::Ident { name: e, .. } if e == "Option")
        }
        _ => false,
    }
}

fn is_some_zero_expr(arena: &AstArena, expr_id: ExprId) -> bool {
    matches!(
        &arena[expr_id],
        Expr::CallExpr { data, .. }
            if is_some_callee(arena, data.callee)
                && data.arguments.len() == 1
                && !data.arguments[0].is_mutable
                && is_int_zero(arena, data.arguments[0].value)
    )
}

fn is_some_expr_matching(arena: &AstArena, expr_id: ExprId, wanted: ExprId) -> bool {
    matches!(
        &arena[expr_id],
        Expr::CallExpr { data, .. }
            if is_some_callee(arena, data.callee)
                && data.arguments.len() == 1
                && !data.arguments[0].is_mutable
                && exprs_equal(arena, data.arguments[0].value, wanted)
    )
}

fn is_some_ident_or_lit_matching(arena: &AstArena, pat_id: PatId, wanted: ExprId) -> bool {
    let Pattern::PatCtor { data, .. } = &arena[pat_id] else {
        return false;
    };
    if !is_option_ctor_name(&data.enum_name, &data.name, "Some") || data.arguments.len() != 1 {
        return false;
    }
    // PatName binds a new local rather than comparing equality
    matches!(arena[data.arguments[0]], Pattern::PatLit { literal, .. } if exprs_equal(arena, literal, wanted))
}
