//! Node id walker, ported from `syntax/idcheck.nra`

use crate::arena::{AstArena, ExprId, PatId, StmtId};
use crate::ast::{
    self, Block, Decl, Expr, FieldDecl, File, FuncDecl, MatchArm, NodeId, Param, Pattern, Stmt,
};

/// Collects every AST `NodeId` reachable from top-level declarations in parser allocation order
#[must_use]
pub fn collect_ids(file: &File) -> Vec<NodeId> {
    let arena = &file.arena;
    let mut ids = Vec::new();
    for declaration in file.declarations.iter() {
        match declaration {
            Decl::Func(func_decl) => collect_func_ids(&mut ids, arena, func_decl),
            Decl::Const(const_decl) => collect_expression_ids(&mut ids, arena, const_decl.value),
            Decl::Struct(struct_decl) => collect_field_ids(&mut ids, arena, &struct_decl.fields),
            Decl::Enum(enum_decl) => {
                for variant in &enum_decl.variants {
                    collect_field_ids(&mut ids, arena, &variant.fields);
                }
            }
            Decl::Test(test_decl) => collect_block_ids(&mut ids, arena, &test_decl.body),
            Decl::Trait(trait_decl) => {
                for func_decl in &trait_decl.functions {
                    collect_func_ids(&mut ids, arena, func_decl);
                }
            }
            Decl::Impl(impl_decl) => {
                for func_decl in &impl_decl.functions {
                    collect_func_ids(&mut ids, arena, func_decl);
                }
            }
            Decl::Distinct(_) | Decl::Alias(_) => {}
        }
    }
    ids
}

/// # Errors
/// Returns a message if any id lies outside `[first, end)` or appears more than once
pub fn check_id_list(ids: &[NodeId], first: NodeId, end: NodeId) -> Result<usize, String> {
    if end < first {
        return Err(format!("ids bad: range {first}..{end}"));
    }
    let span = usize::try_from(end - first).unwrap_or(0);
    let mut seen = vec![false; span];
    for &node_id in ids {
        if node_id < first || node_id >= end {
            return Err(format!("ids bad: id {node_id} is outside {first}..{end}"));
        }
        let slot = usize::try_from(node_id - first).unwrap_or(0);
        if seen[slot] {
            return Err(format!("ids bad: id {node_id} is used twice"));
        }
        seen[slot] = true;
    }
    Ok(ids.len())
}

/// Appends every `NodeId` belonging to `func_decl`'s parameters, contracts, and body
pub fn collect_func_ids(ids: &mut Vec<NodeId>, arena: &AstArena, func_decl: &FuncDecl) {
    collect_parameter_ids(ids, &func_decl.parameters);
    collect_expression_list_ids(ids, arena, &func_decl.requires);
    for &pattern in &func_decl.ensures {
        collect_pattern_ids(ids, arena, pattern);
    }
    if let Some(body) = &func_decl.body {
        collect_block_ids(ids, arena, body);
    }
}

fn collect_parameter_ids(ids: &mut Vec<NodeId>, parameters: &[Param]) {
    for parameter in parameters {
        ids.push(parameter.id);
    }
}

fn collect_field_ids(ids: &mut Vec<NodeId>, arena: &AstArena, fields: &[FieldDecl]) {
    for field in fields {
        if let Some(value) = field.default {
            collect_expression_ids(ids, arena, value);
        }
    }
}

/// Appends every `NodeId` contained within the statements of `block`
pub fn collect_block_ids(ids: &mut Vec<NodeId>, arena: &AstArena, block: &Block) {
    stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
        for &statement in &block.statements {
            collect_statement_ids(ids, arena, statement);
        }
    });
}

fn collect_statement_ids(ids: &mut Vec<NodeId>, arena: &AstArena, statement_id: StmtId) {
    stacker::maybe_grow(64 * 1024, 1024 * 1024, || match &arena[statement_id] {
        Stmt::BlockStmt(block) => collect_block_ids(ids, arena, block),
        Stmt::VarStmt(data) => {
            ids.push(data.id);
            if let Some(destructured) = data.pattern {
                collect_pattern_ids(ids, arena, destructured);
            }
            collect_expression_ids(ids, arena, data.value);
        }
        Stmt::AssignStmt { target, value, .. } | Stmt::CompoundAssignStmt { target, value, .. } => {
            collect_expression_ids(ids, arena, *target);
            collect_expression_ids(ids, arena, *value);
        }
        Stmt::ExprStmt { expression, .. } => collect_expression_ids(ids, arena, *expression),
        Stmt::ReturnStmt { value, .. } => {
            if let Some(returned) = *value {
                collect_expression_ids(ids, arena, returned);
            }
        }
        Stmt::IfStmt(_) => {
            let mut current = statement_id;
            while let Stmt::IfStmt(data) = &arena[current] {
                collect_expression_ids(ids, arena, data.condition);
                collect_block_ids(ids, arena, &data.then);
                match data.or_else {
                    Some(next) if matches!(arena[next], Stmt::IfStmt(_)) => current = next,
                    Some(other) => {
                        collect_statement_ids(ids, arena, other);
                        break;
                    }
                    None => break,
                }
            }
        }
        Stmt::WhileStmt(data) => {
            collect_expression_ids(ids, arena, data.condition);
            collect_block_ids(ids, arena, &data.body);
        }
        Stmt::CForStmt(data) => {
            if let Some(declaration) = data.init {
                collect_statement_ids(ids, arena, declaration);
            }
            if let Some(loop_condition) = data.condition {
                collect_expression_ids(ids, arena, loop_condition);
            }
            if let Some(step_statement) = data.step {
                collect_statement_ids(ids, arena, step_statement);
            }
            collect_block_ids(ids, arena, &data.body);
        }
        Stmt::ForStmt(data) => {
            ids.push(data.id);
            if let Some(marker) = &data.reference
                && !marker.index_name.is_empty()
            {
                ids.push(marker.index_id);
            }
            collect_expression_ids(ids, arena, data.iterable);
            collect_block_ids(ids, arena, &data.body);
        }
        Stmt::YieldStmt(data) => {
            if let Some(bound) = &data.binding {
                ids.push(bound.id);
            }
            collect_expression_ids(ids, arena, data.value);
        }
        Stmt::BreakStmt { .. } | Stmt::ContinueStmt { .. } => {}
    });
}

fn collect_chain_ids(ids: &mut Vec<NodeId>, arena: &AstArena, root: ExprId) {
    let links = ast::collect_chain(arena, root);
    for &link in &links {
        ids.push(arena[link].id());
    }
    if let Some(&last) = links.last()
        && let Some(base) = ast::find_chain_child(arena, last)
    {
        collect_expression_ids(ids, arena, base);
    }
    for &link in links.iter().rev() {
        match &arena[link] {
            Expr::IndexExpr { index, .. } => collect_expression_ids(ids, arena, *index),
            Expr::BinaryExpr { right, .. } => collect_expression_ids(ids, arena, *right),
            Expr::CallExpr { data, .. } => {
                for argument in &data.arguments {
                    collect_expression_ids(ids, arena, argument.value);
                }
            }
            _ => {}
        }
    }
}

/// Appends the `NodeId` of `id` and all nested expressions, patterns, and statements beneath it
pub fn collect_expression_ids(ids: &mut Vec<NodeId>, arena: &AstArena, id: ExprId) {
    stacker::maybe_grow(64 * 1024, 1024 * 1024, || match &arena[id] {
        Expr::IntLit { id, .. }
        | Expr::FloatLit { id, .. }
        | Expr::StringLit { id, .. }
        | Expr::CharLit { id, .. }
        | Expr::BoolLit { id, .. }
        | Expr::TemplateParts { id, .. }
        | Expr::Ident { id, .. } => ids.push(*id),
        Expr::TemplateLit { id, parts, .. } => {
            ids.push(*id);
            collect_expression_list_ids(ids, arena, parts);
        }
        Expr::FieldExpr { .. }
        | Expr::IndexExpr { .. }
        | Expr::CallExpr { .. }
        | Expr::BinaryExpr { .. } => collect_chain_ids(ids, arena, id),
        Expr::IsExpr {
            id,
            subject,
            pattern,
            ..
        } => {
            ids.push(*id);
            collect_expression_ids(ids, arena, *subject);
            collect_pattern_ids(ids, arena, *pattern);
        }
        Expr::MapLit { id, data, .. } => {
            ids.push(*id);
            collect_expression_list_ids(ids, arena, &data.keys);
            collect_expression_list_ids(ids, arena, &data.values);
        }
        Expr::UnaryExpr { id, operand, .. } | Expr::AwaitExpr { id, operand, .. } => {
            ids.push(*id);
            collect_expression_ids(ids, arena, *operand);
        }
        Expr::StructLit { id, data, .. } => {
            ids.push(*id);
            for field in &data.fields {
                collect_expression_ids(ids, arena, field.value);
            }
            if let Some(spread_value) = data.spread {
                collect_expression_ids(ids, arena, spread_value);
            }
        }
        Expr::ArrayLit { id, elements, .. } => {
            ids.push(*id);
            collect_expression_list_ids(ids, arena, elements);
        }
        Expr::MatchExpr { id, data, .. } => {
            ids.push(*id);
            collect_expression_ids(ids, arena, data.subject);
            for arm in &data.arms {
                collect_arm_ids(ids, arena, arm);
            }
        }
        Expr::BlockExpr { id, block, .. } => {
            ids.push(*id);
            collect_block_ids(ids, arena, block);
        }
        Expr::ArrowExpr { id, data, .. } => {
            ids.push(*id);
            collect_parameter_ids(ids, &data.parameters);
            if let Some(body_expr) = data.body {
                collect_expression_ids(ids, arena, body_expr);
            }
            if let Some(body_block) = &data.block {
                collect_block_ids(ids, arena, body_block);
            }
        }
        Expr::AsyncExpr { id, body, .. } => {
            ids.push(*id);
            collect_expression_ids(ids, arena, *body);
        }
    });
}

fn collect_expression_list_ids(ids: &mut Vec<NodeId>, arena: &AstArena, expressions: &[ExprId]) {
    for &expression in expressions {
        collect_expression_ids(ids, arena, expression);
    }
}

fn collect_arm_ids(ids: &mut Vec<NodeId>, arena: &AstArena, arm: &MatchArm) {
    collect_pattern_ids(ids, arena, arm.pattern);
    if let Some(guard) = arm.guard {
        collect_expression_ids(ids, arena, guard);
    }
    if let Some(body) = arm.body {
        collect_expression_ids(ids, arena, body);
    }
    if let Some(block) = &arm.block {
        collect_block_ids(ids, arena, block);
    }
}

fn collect_pattern_ids(ids: &mut Vec<NodeId>, arena: &AstArena, pattern_id: PatId) {
    stacker::maybe_grow(64 * 1024, 1024 * 1024, || match &arena[pattern_id] {
        Pattern::PatWildcard { id, .. } | Pattern::PatName { id, .. } => ids.push(*id),
        Pattern::PatCtor { id, data, .. } => {
            ids.push(*id);
            for &argument in &data.arguments {
                collect_pattern_ids(ids, arena, argument);
            }
        }
        Pattern::PatStruct { id, fields, .. } => {
            ids.push(*id);
            for field in fields {
                collect_pattern_ids(ids, arena, field.pattern);
            }
        }
        Pattern::PatTuple { id, arguments, .. } => {
            ids.push(*id);
            for &argument in arguments {
                collect_pattern_ids(ids, arena, argument);
            }
        }
        Pattern::PatArray {
            id, elements, rest, ..
        } => {
            ids.push(*id);
            for &element in elements {
                collect_pattern_ids(ids, arena, element);
            }
            if let Some(rest_pattern) = *rest {
                collect_pattern_ids(ids, arena, rest_pattern);
            }
        }
        Pattern::PatLit { id, literal, .. } => {
            ids.push(*id);
            collect_expression_ids(ids, arena, *literal);
        }
        Pattern::PatOr {
            id, alternatives, ..
        } => {
            ids.push(*id);
            for &alternative in alternatives {
                collect_pattern_ids(ids, arena, alternative);
            }
        }
        Pattern::PatCompare { id, bound, .. } => {
            ids.push(*id);
            collect_expression_ids(ids, arena, *bound);
        }
    });
}
