//! Syntax-based semantic tokens (`textDocument/semanticTokens/full`) for Narra

use lsp_types::{
    SemanticToken, SemanticTokenModifier, SemanticTokenType, SemanticTokens, SemanticTokensLegend,
};
use nox_syntax::arena::{AstArena, ExprId, PatId, StmtId};
use nox_syntax::ast::{Block, Decl, Expr, File, FuncDecl, MatchArm, Pattern, Pos, Stmt, TypeExpr};
use nox_syntax::lexer::{Symbol, Token, TokenKind};
use nox_syntax::line_index::{LineIndex, PositionEncoding};
use rustc_hash::{FxHashMap, FxHashSet};
use smol_str::SmolStr;

use crate::{convert, symbols};

const TOKEN_TYPES: &[SemanticTokenType] = &[
    SemanticTokenType::NAMESPACE,
    SemanticTokenType::TYPE,
    SemanticTokenType::STRUCT,
    SemanticTokenType::ENUM,
    SemanticTokenType::INTERFACE,
    SemanticTokenType::ENUM_MEMBER,
    SemanticTokenType::TYPE_PARAMETER,
    SemanticTokenType::FUNCTION,
    SemanticTokenType::PARAMETER,
    SemanticTokenType::VARIABLE,
    SemanticTokenType::PROPERTY,
];

const TOKEN_MODIFIERS: &[SemanticTokenModifier] = &[
    SemanticTokenModifier::DECLARATION,
    SemanticTokenModifier::READONLY,
];

const TY_NAMESPACE: u32 = 0;
const TY_TYPE: u32 = 1;
const TY_STRUCT: u32 = 2;
const TY_ENUM: u32 = 3;
const TY_INTERFACE: u32 = 4;
const TY_ENUM_MEMBER: u32 = 5;
const TY_TYPE_PARAMETER: u32 = 6;
const TY_FUNCTION: u32 = 7;
const TY_PARAMETER: u32 = 8;
const TY_VARIABLE: u32 = 9;
const TY_PROPERTY: u32 = 10;

const MOD_DECLARATION: u32 = 1 << 0;
const MOD_READONLY: u32 = 1 << 1;

/// Legend advertised in `ServerCapabilities::semantic_tokens_provider`
#[must_use]
pub fn semantic_tokens_legend() -> SemanticTokensLegend {
    SemanticTokensLegend {
        token_types: TOKEN_TYPES.to_vec(),
        token_modifiers: TOKEN_MODIFIERS.to_vec(),
    }
}

#[derive(Clone, Copy, Debug)]
struct RawToken {
    pos: Pos,
    len_chars: usize,
    token_type: u32,
    modifiers: u32,
}

#[derive(Clone, Copy)]
struct LocalBinding {
    token_type: u32,
    modifiers: u32,
}

struct Collector<'a> {
    arena: &'a AstArena,
    tokens: &'a [Token],
    aliases: FxHashSet<SmolStr>,
    top_types: FxHashMap<SmolStr, u32>,
    top_functions: FxHashSet<SmolStr>,
    top_consts: FxHashSet<SmolStr>,
    type_params: FxHashSet<SmolStr>,
    scopes: Vec<FxHashMap<SmolStr, LocalBinding>>,
    entries: Vec<RawToken>,
}

impl<'a> Collector<'a> {
    fn new(file: &'a File, tokens: &'a [Token]) -> Self {
        let mut aliases = FxHashSet::default();
        for import in &file.imports {
            if !import.alias.is_empty() {
                aliases.insert(import.alias.clone());
            }
        }
        let mut top_types = FxHashMap::default();
        let mut top_functions = FxHashSet::default();
        let mut top_consts = FxHashSet::default();
        for decl in file.declarations.iter() {
            match decl {
                Decl::Struct(d) => {
                    top_types.insert(d.name.clone(), TY_STRUCT);
                }
                Decl::Enum(d) => {
                    top_types.insert(d.name.clone(), TY_ENUM);
                }
                Decl::Trait(d) => {
                    top_types.insert(d.name.clone(), TY_INTERFACE);
                }
                Decl::Distinct(d) => {
                    top_types.insert(d.name.clone(), TY_TYPE);
                }
                Decl::Alias(d) => {
                    top_types.insert(d.name.clone(), TY_TYPE);
                }
                Decl::Func(d) => {
                    top_functions.insert(d.name.clone());
                }
                Decl::Const(d) => {
                    top_consts.insert(d.name.clone());
                }
                Decl::Test(_) | Decl::Impl(_) => {}
            }
        }
        Self {
            arena: &file.arena,
            tokens,
            aliases,
            top_types,
            top_functions,
            top_consts,
            type_params: FxHashSet::default(),
            scopes: Vec::new(),
            entries: Vec::new(),
        }
    }

    fn push_raw(&mut self, pos: Pos, name: &str, token_type: u32, modifiers: u32) {
        let len_chars = name.chars().count();
        if pos.line > 0 && pos.column > 0 && len_chars > 0 {
            self.entries.push(RawToken {
                pos,
                len_chars,
                token_type,
                modifiers,
            });
        }
    }

    fn push_named(&mut self, start_hint: Pos, name: &str, token_type: u32, modifiers: u32) {
        let (start, _) = symbols::find_name_range(self.tokens, start_hint, name);
        self.push_raw(start, name, token_type, modifiers);
    }

    fn bind(&mut self, name: SmolStr, token_type: u32, modifiers: u32) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(
                name,
                LocalBinding {
                    token_type,
                    modifiers,
                },
            );
        }
    }

    fn lookup_local(&self, name: &str) -> Option<LocalBinding> {
        self.scopes
            .iter()
            .rev()
            .find_map(|scope| scope.get(name).copied())
    }

    fn collect_type_params(&mut self, after: Pos, names: &[SmolStr]) {
        if names.is_empty() {
            return;
        }
        let mut idx = symbols::find_first_token_at(self.tokens, after);
        while idx < self.tokens.len() && self.tokens[idx].symbol != Symbol::Less {
            if matches!(
                self.tokens[idx].symbol,
                Symbol::LeftParen | Symbol::LeftBrace
            ) {
                return;
            }
            idx += 1;
        }
        for name in names {
            for token in &self.tokens[idx..] {
                if token.symbol == Symbol::Greater {
                    break;
                }
                if token.kind == TokenKind::TokIdent && token.text == *name {
                    self.push_raw(
                        Pos {
                            line: token.line,
                            column: token.column,
                        },
                        name,
                        TY_TYPE_PARAMETER,
                        MOD_DECLARATION,
                    );
                    break;
                }
            }
        }
    }

    fn push_dotted(&mut self, pos: Pos, alias: &str, member: &str, member_kind: u32) {
        let (alias_start, alias_end) = symbols::find_name_range(self.tokens, pos, alias);
        self.push_raw(alias_start, alias, TY_NAMESPACE, 0);
        let (member_start, _) = symbols::find_name_range(self.tokens, alias_end, member);
        self.push_raw(member_start, member, member_kind, 0);
    }

    fn collect_type_expr(&mut self, ty: &TypeExpr, default_kind: u32) {
        if !ty.typeof_name.is_empty() {
            self.push_named(ty.pos, &ty.typeof_name, TY_VARIABLE, 0);
        } else if !ty.name.is_empty() && !ty.is_constant {
            if let Some((alias, member)) = ty.name.split_once('.') {
                self.push_dotted(ty.pos, alias, member, default_kind);
            } else {
                let kind = if self.type_params.contains(&ty.name) {
                    TY_TYPE_PARAMETER
                } else {
                    self.top_types
                        .get(&ty.name)
                        .copied()
                        .unwrap_or(default_kind)
                };
                self.push_raw(ty.pos, &ty.name, kind, 0);
            }
        }
        for arg in &ty.arguments {
            self.collect_type_expr(arg, TY_TYPE);
        }
        if let Some(res) = &ty.result {
            self.collect_type_expr(res, TY_TYPE);
        }
    }

    fn collect_func(&mut self, func: &FuncDecl) {
        let name_start = symbols::find_name_range(self.tokens, func.pos, &func.name).0;
        self.push_raw(name_start, &func.name, TY_FUNCTION, MOD_DECLARATION);

        let saved_type_params = self.type_params.clone();
        for tp in &func.type_parameters {
            self.type_params.insert(tp.clone());
        }
        for ep in &func.effect_parameters {
            self.type_params.insert(ep.clone());
        }
        self.collect_type_params(name_start, &func.type_parameters);
        self.collect_type_params(name_start, &func.effect_parameters);
        for bound_list in &func.bounds {
            for bound in bound_list {
                self.collect_type_expr(bound, TY_INTERFACE);
            }
        }

        self.scopes.push(FxHashMap::default());
        for param in &func.parameters {
            let mods = if param.is_mutable { 0 } else { MOD_READONLY };
            self.push_named(param.pos, &param.name, TY_PARAMETER, MOD_DECLARATION | mods);
            self.bind(param.name.clone(), TY_PARAMETER, mods);
            if let Some(ty) = &param.ty {
                self.collect_type_expr(ty, TY_TYPE);
            }
            if let Some(default) = param.default {
                self.collect_expr(default, false);
            }
        }
        if let Some(res) = &func.result {
            self.collect_type_expr(res, TY_TYPE);
        }
        for &req in &func.requires {
            self.collect_expr(req, false);
        }
        for &ens in &func.ensures {
            self.collect_pattern(ens, false);
        }
        if let Some(body) = &func.body {
            self.collect_block(body);
        }
        self.scopes.pop();
        self.type_params = saved_type_params;
    }

    fn collect_block(&mut self, block: &Block) {
        self.scopes.push(FxHashMap::default());
        for &stmt in &block.statements {
            self.collect_stmt(stmt);
        }
        self.scopes.pop();
    }

    fn collect_stmt(&mut self, stmt_id: StmtId) {
        match &self.arena[stmt_id] {
            Stmt::BlockStmt(block) => self.collect_block(block),
            Stmt::VarStmt(data) => {
                let mods = if data.is_mutable { 0 } else { MOD_READONLY };
                if !data.name.is_empty() {
                    self.push_named(data.pos, &data.name, TY_VARIABLE, MOD_DECLARATION | mods);
                    self.bind(data.name.clone(), TY_VARIABLE, mods);
                }
                if let Some(pat) = data.pattern {
                    self.collect_pattern(pat, true);
                }
                if let Some(annotation) = &data.ty {
                    self.collect_type_expr(annotation, TY_TYPE);
                }
                self.collect_expr(data.value, false);
            }
            Stmt::AssignStmt { target, value, .. }
            | Stmt::CompoundAssignStmt { target, value, .. } => {
                self.collect_expr(*target, false);
                self.collect_expr(*value, false);
            }
            Stmt::ExprStmt { expression, .. } => {
                self.collect_expr(*expression, false);
            }
            Stmt::YieldStmt(data) => {
                self.collect_expr(data.value, false);
            }
            Stmt::ReturnStmt { value, .. } => {
                if let Some(expr) = *value {
                    self.collect_expr(expr, false);
                }
            }
            Stmt::IfStmt(data) => {
                self.collect_expr(data.condition, false);
                self.collect_block(&data.then);
                if let Some(else_stmt) = data.or_else {
                    self.collect_stmt(else_stmt);
                }
            }
            Stmt::WhileStmt(data) => {
                self.collect_expr(data.condition, false);
                self.collect_block(&data.body);
            }
            Stmt::CForStmt(data) => {
                self.scopes.push(FxHashMap::default());
                if let Some(init_stmt) = data.init {
                    self.collect_stmt(init_stmt);
                }
                if let Some(cond) = data.condition {
                    self.collect_expr(cond, false);
                }
                if let Some(step_stmt) = data.step {
                    self.collect_stmt(step_stmt);
                }
                self.collect_block(&data.body);
                self.scopes.pop();
            }
            Stmt::ForStmt(data) => {
                self.collect_expr(data.iterable, false);
                self.scopes.push(FxHashMap::default());
                if let Some(marker) = &data.reference
                    && !marker.index_name.is_empty()
                {
                    self.push_named(
                        data.pos,
                        &marker.index_name,
                        TY_VARIABLE,
                        MOD_DECLARATION | MOD_READONLY,
                    );
                    self.bind(marker.index_name.clone(), TY_VARIABLE, MOD_READONLY);
                }
                if !data.name.starts_with("__for_") {
                    let mods = if data.reference.is_some() {
                        0
                    } else {
                        MOD_READONLY
                    };
                    self.push_named(data.pos, &data.name, TY_VARIABLE, MOD_DECLARATION | mods);
                    self.bind(data.name.clone(), TY_VARIABLE, mods);
                }
                self.collect_block(&data.body);
                self.scopes.pop();
            }
            Stmt::BreakStmt { .. } | Stmt::ContinueStmt { .. } => {}
        }
    }

    fn collect_expr(&mut self, expr_id: ExprId, is_callee: bool) {
        match &self.arena[expr_id] {
            Expr::Ident { pos, name, .. } => {
                if name.starts_with("__for_") {
                    return;
                }
                if let Some(binding) = self.lookup_local(name) {
                    self.push_raw(*pos, name, binding.token_type, binding.modifiers);
                } else if self.aliases.contains(name) {
                    self.push_raw(*pos, name, TY_NAMESPACE, 0);
                } else if self.top_consts.contains(name) {
                    self.push_raw(*pos, name, TY_VARIABLE, MOD_READONLY);
                } else if self.top_functions.contains(name) || is_callee {
                    self.push_raw(*pos, name, TY_FUNCTION, 0);
                } else if let Some(&ty_kind) = self.top_types.get(name) {
                    self.push_raw(*pos, name, ty_kind, 0);
                }
            }
            Expr::FieldExpr {
                pos, target, name, ..
            } => {
                self.collect_expr(*target, false);
                let qualifier = match &self.arena[*target] {
                    Expr::Ident { name: base, .. } if self.lookup_local(base).is_none() => {
                        Some(base)
                    }
                    _ => None,
                };
                let is_namespace = qualifier.is_some_and(|base| self.aliases.contains(base));
                let is_enum_qualifier =
                    qualifier.is_some_and(|base| self.top_types.get(base) == Some(&TY_ENUM));
                let kind = if is_callee {
                    TY_FUNCTION
                } else if is_enum_qualifier
                    || (is_namespace && name.starts_with(char::is_uppercase))
                {
                    TY_ENUM_MEMBER
                } else {
                    TY_PROPERTY
                };
                self.push_raw(*pos, name, kind, 0);
            }
            Expr::CallExpr { data, .. } => {
                self.collect_expr(data.callee, true);
                for ty in &data.type_arguments {
                    self.collect_type_expr(ty, TY_TYPE);
                }
                for arg in &data.arguments {
                    if let Some(label) = &arg.name {
                        self.push_raw(arg.pos, label, TY_PARAMETER, 0);
                    }
                    self.collect_expr(arg.value, false);
                }
            }
            Expr::StructLit { pos, data, .. } => {
                if !data.type_name.is_empty() {
                    if let Some((alias, member)) = data.type_name.split_once('.') {
                        self.push_dotted(*pos, alias, member, TY_STRUCT);
                    } else {
                        self.push_raw(*pos, &data.type_name, TY_STRUCT, 0);
                    }
                }
                for ty in &data.type_arguments {
                    self.collect_type_expr(ty, TY_TYPE);
                }
                for field in &data.fields {
                    if !field.is_shorthand {
                        self.push_raw(field.pos, &field.name, TY_PROPERTY, 0);
                    }
                    self.collect_expr(field.value, false);
                }
                if let Some(rest) = data.spread {
                    self.collect_expr(rest, false);
                }
            }
            Expr::TemplateLit { parts, .. } => {
                for &part in parts {
                    self.collect_expr(part, false);
                }
            }
            Expr::IsExpr {
                subject, pattern, ..
            } => {
                self.collect_expr(*subject, false);
                self.collect_pattern(*pattern, false);
            }
            Expr::IndexExpr { target, index, .. } => {
                self.collect_expr(*target, false);
                self.collect_expr(*index, false);
            }
            Expr::MapLit { data, .. } => {
                for ty in &data.type_arguments {
                    self.collect_type_expr(ty, TY_TYPE);
                }
                for &key in &data.keys {
                    self.collect_expr(key, false);
                }
                for &val in &data.values {
                    self.collect_expr(val, false);
                }
            }
            Expr::UnaryExpr { operand, .. }
            | Expr::AwaitExpr { operand, .. }
            | Expr::AsyncExpr { body: operand, .. } => self.collect_expr(*operand, false),
            Expr::BinaryExpr { left, right, .. } => {
                self.collect_expr(*left, false);
                self.collect_expr(*right, false);
            }
            Expr::ArrayLit { elements, .. } => {
                for &elem in elements {
                    self.collect_expr(elem, false);
                }
            }
            Expr::MatchExpr { data, .. } => {
                self.collect_expr(data.subject, false);
                for arm in &data.arms {
                    self.collect_arm(arm);
                }
            }
            Expr::BlockExpr { block, .. } => self.collect_block(block),
            Expr::ArrowExpr { data, .. } => {
                self.scopes.push(FxHashMap::default());
                for param in &data.parameters {
                    let mods = if param.is_mutable { 0 } else { MOD_READONLY };
                    self.push_named(param.pos, &param.name, TY_PARAMETER, MOD_DECLARATION | mods);
                    self.bind(param.name.clone(), TY_PARAMETER, mods);
                    if let Some(ty) = &param.ty {
                        self.collect_type_expr(ty, TY_TYPE);
                    }
                }
                if let Some(res) = &data.result {
                    self.collect_type_expr(res, TY_TYPE);
                }
                if let Some(body_expr) = data.body {
                    self.collect_expr(body_expr, false);
                }
                if let Some(body_block) = &data.block {
                    self.collect_block(body_block);
                }
                self.scopes.pop();
            }
            Expr::IntLit { .. }
            | Expr::FloatLit { .. }
            | Expr::StringLit { .. }
            | Expr::CharLit { .. }
            | Expr::BoolLit { .. }
            | Expr::TemplateParts { .. } => {}
        }
    }

    fn collect_arm(&mut self, arm: &MatchArm) {
        self.scopes.push(FxHashMap::default());
        self.collect_pattern(arm.pattern, false);
        if let Some(guard) = arm.guard {
            self.collect_expr(guard, false);
        }
        if let Some(body) = arm.body {
            self.collect_expr(body, false);
        }
        if let Some(block) = &arm.block {
            self.collect_block(block);
        }
        self.scopes.pop();
    }

    fn collect_pattern(&mut self, pat_id: PatId, is_var_binding: bool) {
        match &self.arena[pat_id] {
            Pattern::PatName { pos, name, .. } => {
                if !is_var_binding && name.starts_with(char::is_uppercase) {
                    self.push_raw(*pos, name, TY_ENUM_MEMBER, 0);
                } else {
                    self.push_raw(*pos, name, TY_VARIABLE, MOD_DECLARATION | MOD_READONLY);
                    self.bind(name.clone(), TY_VARIABLE, MOD_READONLY);
                }
            }
            Pattern::PatCtor { pos, data, .. } => {
                if !data.enum_name.is_empty() {
                    self.push_raw(*pos, &data.enum_name, TY_ENUM, 0);
                }
                self.push_named(*pos, &data.name, TY_ENUM_MEMBER, 0);
                for &arg in &data.arguments {
                    self.collect_pattern(arg, is_var_binding);
                }
            }
            Pattern::PatStruct { fields, .. } => {
                for field in fields {
                    let is_shorthand = matches!(
                        &self.arena[field.pattern],
                        Pattern::PatName { pos, .. } if *pos == field.pos
                    );
                    if !is_shorthand {
                        self.push_raw(field.pos, &field.name, TY_PROPERTY, 0);
                    }
                    self.collect_pattern(field.pattern, is_var_binding);
                }
            }
            Pattern::PatTuple { arguments, .. } => {
                for &arg in arguments {
                    self.collect_pattern(arg, is_var_binding);
                }
            }
            Pattern::PatArray { elements, rest, .. } => {
                for &elem in elements {
                    self.collect_pattern(elem, is_var_binding);
                }
                if let Some(rest_pat) = *rest {
                    self.collect_pattern(rest_pat, is_var_binding);
                }
            }
            Pattern::PatOr { alternatives, .. } => {
                for &alt in alternatives {
                    self.collect_pattern(alt, is_var_binding);
                }
            }
            Pattern::PatLit { literal, .. } | Pattern::PatCompare { bound: literal, .. } => {
                self.collect_expr(*literal, false);
            }
            Pattern::PatWildcard { .. } => {}
        }
    }
}

/// Syntax-only semantic tokens for `file`
#[must_use]
pub(crate) fn semantic_tokens_with_index(
    file: &File,
    tokens: &[Token],
    text: &str,
    line_index: &LineIndex,
    encoding: PositionEncoding,
) -> SemanticTokens {
    let mut collector = Collector::new(file, tokens);

    for import in &file.imports {
        if !import.alias.is_empty() {
            collector.push_raw(
                import.alias_pos,
                &import.alias,
                TY_NAMESPACE,
                MOD_DECLARATION,
            );
        }
        for name in &import.names {
            let kind = if name.name.starts_with(char::is_uppercase) {
                TY_TYPE
            } else {
                TY_FUNCTION
            };
            collector.push_raw(name.pos, &name.name, kind, MOD_DECLARATION);
            if name.local != name.name {
                collector.push_named(name.end, &name.local, kind, MOD_DECLARATION);
            }
        }
    }

    for decl in file.declarations.iter() {
        match decl {
            Decl::Func(func) => collector.collect_func(func),
            Decl::Const(decl) => {
                collector.push_named(
                    decl.pos,
                    &decl.name,
                    TY_VARIABLE,
                    MOD_DECLARATION | MOD_READONLY,
                );
                if let Some(ty) = &decl.ty {
                    collector.collect_type_expr(ty, TY_TYPE);
                }
                collector.collect_expr(decl.value, false);
            }
            Decl::Struct(decl) => {
                let start = symbols::find_name_range(tokens, decl.pos, &decl.name).0;
                collector.push_raw(start, &decl.name, TY_STRUCT, MOD_DECLARATION);
                let saved = collector.type_params.clone();
                for tp in &decl.type_parameters {
                    collector.type_params.insert(tp.clone());
                }
                collector.collect_type_params(start, &decl.type_parameters);
                for bound_list in &decl.bounds {
                    for bound in bound_list {
                        collector.collect_type_expr(bound, TY_INTERFACE);
                    }
                }
                for tr in &decl.implementations {
                    collector.collect_type_expr(tr, TY_INTERFACE);
                }
                for tr in &decl.derived {
                    collector.collect_type_expr(tr, TY_INTERFACE);
                }
                for field in &decl.fields {
                    collector.push_raw(field.pos, &field.name, TY_PROPERTY, MOD_DECLARATION);
                    collector.collect_type_expr(&field.ty, TY_TYPE);
                    if let Some(def) = field.default {
                        collector.collect_expr(def, false);
                    }
                }
                collector.type_params = saved;
            }
            Decl::Enum(decl) => {
                let start = symbols::find_name_range(tokens, decl.pos, &decl.name).0;
                collector.push_raw(start, &decl.name, TY_ENUM, MOD_DECLARATION);
                let saved = collector.type_params.clone();
                for tp in &decl.type_parameters {
                    collector.type_params.insert(tp.clone());
                }
                collector.collect_type_params(start, &decl.type_parameters);
                for variant in &decl.variants {
                    collector.push_named(
                        variant.pos,
                        &variant.name,
                        TY_ENUM_MEMBER,
                        MOD_DECLARATION,
                    );
                    for field in &variant.fields {
                        collector.push_raw(field.pos, &field.name, TY_PROPERTY, MOD_DECLARATION);
                        collector.collect_type_expr(&field.ty, TY_TYPE);
                    }
                }
                collector.type_params = saved;
            }
            Decl::Distinct(decl) => {
                collector.push_named(decl.pos, &decl.name, TY_TYPE, MOD_DECLARATION);
                collector.collect_type_expr(&decl.base, TY_TYPE);
                for &pat in &decl.refinement {
                    collector.collect_pattern(pat, false);
                }
            }
            Decl::Alias(decl) => {
                let start = symbols::find_name_range(tokens, decl.pos, &decl.name).0;
                collector.push_raw(start, &decl.name, TY_TYPE, MOD_DECLARATION);
                let saved = collector.type_params.clone();
                for tp in &decl.type_parameters {
                    collector.type_params.insert(tp.clone());
                }
                collector.collect_type_params(start, &decl.type_parameters);
                collector.collect_type_expr(&decl.body, TY_TYPE);
                collector.type_params = saved;
            }
            Decl::Trait(decl) => {
                collector.push_named(decl.pos, &decl.name, TY_INTERFACE, MOD_DECLARATION);
                for func in &decl.functions {
                    collector.collect_func(func);
                }
            }
            Decl::Impl(decl) => {
                collector.collect_type_expr(&decl.trait_type, TY_INTERFACE);
                collector.collect_type_expr(&decl.ty, TY_TYPE);
                for func in &decl.functions {
                    collector.collect_func(func);
                }
            }
            Decl::Test(decl) => collector.collect_block(&decl.body),
        }
    }

    collector.entries.sort_by_key(|entry| entry.pos);
    let mut data = Vec::with_capacity(collector.entries.len());
    let mut prev_line = 0_u32;
    let mut prev_start = 0_u32;
    let mut last_end = Pos::default();

    for entry in collector.entries {
        if entry.pos < last_end {
            continue;
        }
        let end_pos = Pos {
            line: entry.pos.line,
            column: entry.pos.column + i32::try_from(entry.len_chars).unwrap_or(0),
        };
        let start = convert::to_lsp_position(line_index, text, entry.pos, encoding);
        let end = convert::to_lsp_position(line_index, text, end_pos, encoding);
        let length = end.character.saturating_sub(start.character);
        if length == 0 {
            continue;
        }
        let delta_line = start.line - prev_line;
        let delta_start = if delta_line == 0 {
            start.character - prev_start
        } else {
            start.character
        };
        data.push(SemanticToken {
            delta_line,
            delta_start,
            length,
            token_type: entry.token_type,
            token_modifiers_bitset: entry.modifiers,
        });
        prev_line = start.line;
        prev_start = start.character;
        last_end = end_pos;
    }

    SemanticTokens {
        result_id: None,
        data,
    }
}

#[cfg(test)]
mod tests {
    use nox_db::AnalysisHost;
    use nox_syntax::line_index::PositionEncoding;

    use super::{TY_FUNCTION, TY_NAMESPACE, TY_PARAMETER, TY_STRUCT, TY_VARIABLE};

    #[test]
    fn delta_encodes_namespaces_types_params_locals_and_calls() {
        let source = "\
import * as Str from \"std/string\"
struct Box { value: int }
function wrap(x: int): Box {
  const n = Str.length(\"é😀\")
  return Box { value: x + n }
}
";
        let mut host = AnalysisHost::new();
        host.open_document("file:///tmp/sem.nra", 1, source);
        let snap = host.snapshot();
        let tokens = crate::semantic_tokens(&snap, "file:///tmp/sem.nra", PositionEncoding::Utf16)
            .expect("ok")
            .expect("some");
        assert!(!tokens.data.is_empty(), "emits semantic tokens");
        let kinds: Vec<u32> = tokens.data.iter().map(|t| t.token_type).collect();
        assert!(kinds.contains(&TY_NAMESPACE), "namespace alias Str");
        assert!(kinds.contains(&TY_STRUCT), "struct Box");
        assert!(kinds.contains(&TY_FUNCTION), "function wrap");
        assert!(kinds.contains(&TY_PARAMETER), "parameter x");
        assert!(kinds.contains(&TY_VARIABLE), "const n");
        // Ensure every token has positive length and non-negative delta encoding
        assert!(
            tokens.data.iter().all(|t| t.length > 0),
            "positive token lengths"
        );
    }
}
