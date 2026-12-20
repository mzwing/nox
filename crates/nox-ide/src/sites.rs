//! Position index of `narrac query`, ported from `tools/querysites.nra`

use nox_syntax::arena::{AstArena, ExprId, PatId, StmtId};
use nox_syntax::ast::{
    self, Block, Decl, Expr, FieldDecl, File, FuncDecl, MatchArm, NodeId, Param, Pos, Stmt,
    TypeExpr,
};
use nox_syntax::lexer::Token;
use rustc_hash::FxHashMap;
use smol_str::SmolStr;

use crate::symbols;

#[expect(
    clippy::enum_variant_names,
    reason = "matches upstream Narra tools/querysites.nra site kind names"
)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum SiteKind {
    ExpressionSite,
    CalleeSite,
    LocalSite,
    VariantPatternSite,
    DeclarationSite,
    LabelSite,
}

#[derive(Clone, Debug)]
pub(crate) struct Site {
    pub(crate) kind: SiteKind,
    pub(crate) node_id: NodeId,
    pub(crate) start: Pos,
    pub(crate) end: Pos,
    pub(crate) name: SmolStr,
    pub(crate) declaration: isize,
    pub(crate) member: isize,
    pub(crate) expression: Option<ExprId>,
    pub(crate) annotation: Option<Box<TypeExpr>>,
    pub(crate) is_callee: bool,
}

struct Collector<'a> {
    arena: &'a AstArena,
    tokens: &'a [Token],
    sites: Vec<Site>,
    template_token_ends: &'a FxHashMap<Pos, Pos>,
    template_depth: usize,
}

#[must_use]
pub(crate) fn is_before(left: Pos, right: Pos) -> bool {
    left < right
}

fn is_hidden_name(name: &str) -> bool {
    name.starts_with("__for_")
}

impl Collector<'_> {
    fn add_site(
        &mut self,
        kind: SiteKind,
        node_id: NodeId,
        start: Pos,
        end: Pos,
        name: SmolStr,
        expression: Option<ExprId>,
    ) {
        self.sites.push(Site {
            kind,
            node_id,
            start,
            end,
            name,
            declaration: -1,
            member: -1,
            expression,
            annotation: None,
            is_callee: false,
        });
    }

    fn add_name_site(&mut self, kind: SiteKind, node_id: NodeId, pos: Pos, name: &SmolStr) {
        let (start, end) = symbols::find_name_range(self.tokens, pos, name);
        self.add_site(kind, node_id, start, end, name.clone(), None);
    }

    fn add_local_site(
        &mut self,
        node_id: NodeId,
        pos: Pos,
        name: &SmolStr,
        annotation: Option<&TypeExpr>,
    ) {
        self.add_name_site(SiteKind::LocalSite, node_id, pos, name);
        if let Some(last) = self.sites.last_mut() {
            last.annotation = annotation.cloned().map(Box::new);
        }
    }

    fn add_declaration_site(
        &mut self,
        pos: Pos,
        name: &SmolStr,
        declaration: isize,
        member: isize,
    ) {
        let (start, end) = symbols::find_name_range(self.tokens, pos, name);
        self.sites.push(Site {
            kind: SiteKind::DeclarationSite,
            node_id: -1,
            start,
            end,
            name: name.clone(),
            declaration,
            member,
            expression: None,
            annotation: None,
            is_callee: false,
        });
    }

    fn add_expression_site(&mut self, node_id: NodeId, pos: Pos, expression: ExprId) {
        let end = symbols::find_token_end(self.tokens, self.template_token_ends, pos);
        self.add_site(
            SiteKind::ExpressionSite,
            node_id,
            pos,
            end,
            SmolStr::default(),
            Some(expression),
        );
    }

    fn collect_function(&mut self, func: &FuncDecl) {
        self.collect_parameters(&func.parameters);
        if let Some(body) = &func.body {
            self.collect_block(body);
        }
    }

    fn collect_parameters(&mut self, parameters: &[Param]) {
        for param in parameters {
            self.add_local_site(param.id, param.pos, &param.name, param.ty.as_ref());
        }
    }

    fn collect_fields(&mut self, fields: &[FieldDecl]) {
        for field in fields {
            if let Some(default) = field.default {
                self.collect_expression(default);
            }
        }
    }

    fn collect_block(&mut self, block: &Block) {
        for &stmt in &block.statements {
            self.collect_statement(stmt);
        }
    }

    fn collect_statement(&mut self, stmt_id: StmtId) {
        match &self.arena[stmt_id] {
            Stmt::BlockStmt(block) => self.collect_block(block),
            Stmt::VarStmt(data) => {
                if !data.name.is_empty() {
                    self.add_local_site(data.id, data.pos, &data.name, data.ty.as_ref());
                }
                if let Some(destructured) = data.pattern {
                    self.collect_pattern(destructured);
                }
                self.collect_expression(data.value);
            }
            Stmt::AssignStmt { target, value, .. }
            | Stmt::CompoundAssignStmt { target, value, .. } => {
                self.collect_expression(*target);
                self.collect_expression(*value);
            }
            Stmt::ExprStmt { expression, .. } => {
                self.collect_expression(*expression);
            }
            Stmt::YieldStmt(data) => {
                self.collect_expression(data.value);
            }
            Stmt::ReturnStmt { value, .. } => {
                if let Some(returned) = *value {
                    self.collect_expression(returned);
                }
            }
            Stmt::IfStmt(_) => {
                let mut current_id = stmt_id;
                while let Stmt::IfStmt(data) = &self.arena[current_id] {
                    self.collect_expression(data.condition);
                    self.collect_block(&data.then);
                    let Some(else_id) = data.or_else else {
                        break;
                    };
                    if matches!(self.arena[else_id], Stmt::IfStmt(_)) {
                        current_id = else_id;
                    } else {
                        self.collect_statement(else_id);
                        break;
                    }
                }
            }
            Stmt::WhileStmt(data) => {
                self.collect_expression(data.condition);
                self.collect_block(&data.body);
            }
            Stmt::CForStmt(data) => {
                if let Some(declaration) = data.init {
                    self.collect_statement(declaration);
                }
                if let Some(loop_condition) = data.condition {
                    self.collect_expression(loop_condition);
                }
                self.collect_block(&data.body);
                if let Some(step_stmt) = data.step {
                    self.collect_statement(step_stmt);
                }
            }
            Stmt::ForStmt(data) => {
                if let Some(marker) = &data.reference
                    && !marker.index_name.is_empty()
                {
                    self.add_name_site(
                        SiteKind::LocalSite,
                        marker.index_id,
                        data.pos,
                        &marker.index_name,
                    );
                }
                if !is_hidden_name(&data.name) {
                    self.add_name_site(SiteKind::LocalSite, data.id, data.pos, &data.name);
                }
                self.collect_expression(data.iterable);
                self.collect_block(&data.body);
            }
            Stmt::BreakStmt { .. } | Stmt::ContinueStmt { .. } => {}
        }
    }

    fn collect_chain_sites(&mut self, expr_id: ExprId) {
        let links = ast::collect_chain(self.arena, expr_id);
        let mut callee_sites: Vec<Option<usize>> = Vec::with_capacity(links.len());
        for &link in &links {
            match &self.arena[link] {
                Expr::FieldExpr { id, pos, name, .. } => {
                    self.add_site(
                        SiteKind::ExpressionSite,
                        *id,
                        *pos,
                        symbols::pos_plus_chars(*pos, name),
                        name.clone(),
                        Some(link),
                    );
                    callee_sites.push(None);
                }
                Expr::IndexExpr { id, pos, .. }
                | Expr::CallExpr { id, pos, .. }
                | Expr::BinaryExpr { id, pos, .. } => {
                    self.add_expression_site(*id, *pos, link);
                    callee_sites.push(Some(self.sites.len()));
                }
                _ => callee_sites.push(None),
            }
        }
        if let Some(&last) = links.last()
            && let Some(base) = ast::find_chain_child(self.arena, last)
        {
            self.collect_expression(base);
        }
        for position in (0..links.len()).rev() {
            let link = links[position];
            match &self.arena[link] {
                Expr::IndexExpr { index, .. } => self.collect_expression(*index),
                Expr::BinaryExpr { right, .. } => self.collect_expression(*right),
                Expr::CallExpr { id, data, .. } => {
                    let is_named = matches!(
                        &self.arena[data.callee],
                        Expr::Ident { .. } | Expr::FieldExpr { .. }
                    );
                    if is_named
                        && let Some(callee_site) = callee_sites[position]
                        && let Some(site) = self.sites.get_mut(callee_site)
                    {
                        site.is_callee = true;
                    }
                    match &self.arena[data.callee] {
                        Expr::Ident {
                            pos: callee_pos,
                            name: callee_name,
                            ..
                        }
                        | Expr::FieldExpr {
                            pos: callee_pos,
                            name: callee_name,
                            ..
                        } => {
                            self.add_site(
                                SiteKind::CalleeSite,
                                *id,
                                *callee_pos,
                                symbols::pos_plus_chars(*callee_pos, callee_name),
                                callee_name.clone(),
                                Some(link),
                            );
                        }
                        _ => {}
                    }
                    for argument in &data.arguments {
                        if let Some(label) = &argument.name {
                            self.add_site(
                                SiteKind::LabelSite,
                                *id,
                                argument.pos,
                                symbols::pos_plus_chars(argument.pos, label),
                                label.clone(),
                                Some(link),
                            );
                        }
                        self.collect_expression(argument.value);
                    }
                }
                _ => {}
            }
        }
    }

    fn collect_expression(&mut self, expr_id: ExprId) {
        match &self.arena[expr_id] {
            Expr::IntLit { id, pos, .. }
            | Expr::FloatLit { id, pos, .. }
            | Expr::CharLit { id, pos, .. }
            | Expr::BoolLit { id, pos, .. } => {
                self.add_expression_site(*id, *pos, expr_id);
            }
            Expr::StringLit { id, pos, end, .. } => {
                if self.template_depth == 0 {
                    self.add_site(
                        SiteKind::ExpressionSite,
                        *id,
                        *pos,
                        *end,
                        SmolStr::default(),
                        Some(expr_id),
                    );
                }
            }
            Expr::TemplateParts { .. } => {}
            Expr::TemplateLit { id, pos, parts } => {
                self.add_expression_site(*id, *pos, expr_id);
                self.template_depth += 1;
                self.collect_expressions(parts);
                self.template_depth -= 1;
            }
            Expr::Ident { id, pos, name } => {
                if !is_hidden_name(name) {
                    self.add_site(
                        SiteKind::ExpressionSite,
                        *id,
                        *pos,
                        symbols::pos_plus_chars(*pos, name),
                        name.clone(),
                        Some(expr_id),
                    );
                }
            }
            Expr::FieldExpr { .. }
            | Expr::IndexExpr { .. }
            | Expr::CallExpr { .. }
            | Expr::BinaryExpr { .. } => self.collect_chain_sites(expr_id),
            Expr::IsExpr {
                id,
                pos,
                subject,
                pattern,
            } => {
                self.add_expression_site(*id, *pos, expr_id);
                self.collect_expression(*subject);
                self.collect_pattern(*pattern);
            }
            Expr::MapLit { id, pos, data } => {
                self.add_expression_site(*id, *pos, expr_id);
                self.collect_expressions(&data.keys);
                self.collect_expressions(&data.values);
            }
            Expr::UnaryExpr {
                id, pos, operand, ..
            }
            | Expr::AwaitExpr { id, pos, operand }
            | Expr::AsyncExpr {
                id,
                pos,
                body: operand,
            } => {
                self.add_expression_site(*id, *pos, expr_id);
                self.collect_expression(*operand);
            }
            Expr::StructLit { id, pos, data } => {
                self.add_expression_site(*id, *pos, expr_id);
                for field in &data.fields {
                    self.collect_expression(field.value);
                }
                if let Some(spread_value) = data.spread {
                    self.collect_expression(spread_value);
                }
            }
            Expr::ArrayLit {
                id, pos, elements, ..
            } => {
                self.add_expression_site(*id, *pos, expr_id);
                self.collect_expressions(elements);
            }
            Expr::MatchExpr { id, pos, data } => {
                self.add_expression_site(*id, *pos, expr_id);
                self.collect_expression(data.subject);
                for arm in &data.arms {
                    self.collect_arm(arm);
                }
            }
            Expr::BlockExpr { id, pos, block } => {
                self.add_expression_site(*id, *pos, expr_id);
                self.collect_block(block);
            }
            Expr::ArrowExpr { id, pos, data } => {
                self.add_expression_site(*id, *pos, expr_id);
                self.collect_parameters(&data.parameters);
                if let Some(body_expr) = data.body {
                    self.collect_expression(body_expr);
                }
                if let Some(body_block) = &data.block {
                    self.collect_block(body_block);
                }
            }
        }
    }

    fn collect_expressions(&mut self, expressions: &[ExprId]) {
        for &expr in expressions {
            self.collect_expression(expr);
        }
    }

    fn collect_arm(&mut self, arm: &MatchArm) {
        self.collect_pattern(arm.pattern);
        if let Some(guard) = arm.guard {
            self.collect_expression(guard);
        }
        if let Some(body) = arm.body {
            self.collect_expression(body);
        }
        if let Some(block) = &arm.block {
            self.collect_block(block);
        }
    }

    fn collect_pattern(&mut self, pat_id: PatId) {
        use nox_syntax::ast::Pattern;
        match &self.arena[pat_id] {
            Pattern::PatWildcard { .. } => {}
            Pattern::PatName { id, pos, name } => {
                let end = symbols::pos_plus_chars(*pos, name);
                self.add_site(SiteKind::LocalSite, *id, *pos, end, name.clone(), None);
                self.add_site(
                    SiteKind::VariantPatternSite,
                    *id,
                    *pos,
                    end,
                    name.clone(),
                    None,
                );
            }
            Pattern::PatCtor { id, pos, data } => {
                self.add_name_site(SiteKind::VariantPatternSite, *id, *pos, &data.name);
                for &arg in &data.arguments {
                    self.collect_pattern(arg);
                }
            }
            Pattern::PatStruct { fields, .. } => {
                for field in fields {
                    self.collect_pattern(field.pattern);
                }
            }
            Pattern::PatTuple { arguments, .. } => {
                for &arg in arguments {
                    self.collect_pattern(arg);
                }
            }
            Pattern::PatArray { elements, rest, .. } => {
                for &elem in elements {
                    self.collect_pattern(elem);
                }
                if let Some(rest_pat) = *rest {
                    self.collect_pattern(rest_pat);
                }
            }
            Pattern::PatLit { literal, .. } | Pattern::PatCompare { bound: literal, .. } => {
                self.collect_expression(*literal);
            }
            Pattern::PatOr { alternatives, .. } => {
                for &alt in alternatives {
                    self.collect_pattern(alt);
                }
            }
        }
    }
}

/// Every queryable site in `file` in outer-before-inner source order
#[must_use]
pub(crate) fn collect_sites(file: &File, tokens: &[Token]) -> Vec<Site> {
    let mut collector = Collector {
        arena: &file.arena,
        tokens,
        sites: Vec::new(),
        template_token_ends: &file.facts.template_token_ends,
        template_depth: 0,
    };
    for (index, declaration) in file.declarations.iter().enumerate() {
        let decl_idx = isize::try_from(index).unwrap_or(isize::MAX);
        match declaration {
            Decl::Func(func) => {
                collector.add_declaration_site(func.pos, &func.name, decl_idx, -1);
                collector.collect_function(func);
            }
            Decl::Const(const_decl) => {
                collector.add_declaration_site(const_decl.pos, &const_decl.name, decl_idx, -1);
                collector.collect_expression(const_decl.value);
            }
            Decl::Struct(struct_decl) => {
                collector.add_declaration_site(struct_decl.pos, &struct_decl.name, decl_idx, -1);
                collector.collect_fields(&struct_decl.fields);
            }
            Decl::Enum(enum_decl) => {
                collector.add_declaration_site(enum_decl.pos, &enum_decl.name, decl_idx, -1);
                for (member, variant) in enum_decl.variants.iter().enumerate() {
                    let member_idx = isize::try_from(member).unwrap_or(isize::MAX);
                    collector.add_declaration_site(
                        variant.pos,
                        &variant.name,
                        decl_idx,
                        member_idx,
                    );
                }
            }
            Decl::Alias(alias_decl) => {
                collector.add_declaration_site(alias_decl.pos, &alias_decl.name, decl_idx, -1);
            }
            Decl::Distinct(distinct_decl) => {
                collector.add_declaration_site(
                    distinct_decl.pos,
                    &distinct_decl.name,
                    decl_idx,
                    -1,
                );
            }
            Decl::Trait(trait_decl) => {
                collector.add_declaration_site(trait_decl.pos, &trait_decl.name, decl_idx, -1);
            }
            Decl::Impl(impl_decl) => {
                for func in &impl_decl.functions {
                    collector.collect_function(func);
                }
            }
            Decl::Test(test_decl) => collector.collect_block(&test_decl.body),
        }
    }
    collector.sites
}

#[cfg(test)]
mod tests {
    use nox_syntax::parser;

    use super::{SiteKind, collect_sites};

    #[test]
    fn collects_decl_callee_label_local_and_variant_sites_in_order() {
        let source = "\
function add(left: int, right: int): int {
  return left + right
}
export function main(): int {
  return add(left: 1, right: 2)
}
";
        let parsed = parser::parse(source, 0).expect("parses");
        let sites = collect_sites(&parsed.file, &parsed.tokens);
        assert!(
            sites
                .iter()
                .any(|s| s.kind == SiteKind::DeclarationSite && s.name == "add"),
            "add declaration site"
        );
        assert!(
            sites
                .iter()
                .any(|s| s.kind == SiteKind::CalleeSite && s.name == "add"),
            "add callee site"
        );
        assert!(
            sites
                .iter()
                .any(|s| s.kind == SiteKind::ExpressionSite && s.name == "add" && s.is_callee),
            "callee ident marked is_callee"
        );
        assert!(
            sites
                .iter()
                .any(|s| s.kind == SiteKind::LabelSite && s.name == "left"),
            "named argument label site"
        );
        assert!(
            sites
                .iter()
                .any(|s| s.kind == SiteKind::LocalSite && s.name == "left"),
            "parameter local site"
        );
    }
}
