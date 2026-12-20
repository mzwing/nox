//! Control-flow return-path analysis shared by body checks and dead-code detection (`check/pathends.nra`)

use nox_syntax::arena::{AstArena, ExprId, StmtId};
use nox_syntax::ast::{Block, Expr, MatchArm, Stmt};

use crate::check::check::{BodyRef, Checker, find_body_slot, report_error, type_string};
use crate::types::Type;

#[must_use]
pub(crate) fn is_path_ending_call(
    checker: &Checker,
    body_index: i32,
    arena: &AstArena,
    expr_id: ExprId,
) -> bool {
    if let Expr::CallExpr { id, .. } = &arena[expr_id] {
        let info = &checker.bodies[body_index];
        let slot = find_body_slot(info, *id);
        if slot >= 0
            && let BodyRef::Builtin(index) = info.refs[slot]
        {
            let name = checker.registry.functions[index].name.as_str();
            return name == "panic" || name == "Process.exit";
        }
    }
    false
}

pub(crate) fn check_every_path_returns(
    checker: &mut Checker,
    arena: &AstArena,
    block: &Block,
    result: &Type,
    arrow: bool,
) {
    if *result == Type::TVoid {
        return;
    }
    if let Some(reason) = find_block_open_path(checker, checker.body, arena, block) {
        let text = type_string(checker, result);
        if arrow {
            report_error(
                checker,
                block.end,
                "E0970",
                &format!("this arrow function must return {text} on every path, but {reason}"),
            );
        } else {
            report_error(
                checker,
                block.end,
                "E0969",
                &format!("this function must return {text} on every path, but {reason}"),
            );
        }
    }
}

#[must_use]
pub(crate) fn find_block_open_path(
    checker: &Checker,
    body_index: i32,
    arena: &AstArena,
    block: &Block,
) -> Option<String> {
    let mut reason = "the body is empty".to_owned();
    for &statement in &block.statements {
        reason = find_statement_open_path(checker, body_index, arena, statement)?;
    }
    Some(reason)
}

fn find_statement_open_path(
    checker: &Checker,
    body_index: i32,
    arena: &AstArena,
    stmt_id: StmtId,
) -> Option<String> {
    match &arena[stmt_id] {
        Stmt::ReturnStmt { .. } => None,
        Stmt::BlockStmt(block) => find_block_open_path(checker, body_index, arena, block),
        Stmt::IfStmt(data) => {
            find_if_open_path(checker, body_index, arena, &data.then, data.or_else)
        }
        Stmt::ExprStmt { expression, .. } => {
            find_expression_open_path(checker, body_index, arena, *expression)
        }
        Stmt::WhileStmt(data) => {
            find_while_open_path(arena, &data.label, data.condition, &data.body)
        }
        Stmt::CForStmt(data) => {
            find_c_for_open_path(arena, &data.label, data.condition, &data.body)
        }
        Stmt::ForStmt(_) => Some("a `for` loop can finish without returning".to_owned()),
        _ => Some("the last statement is not a `return`".to_owned()),
    }
}

fn find_if_open_path(
    checker: &Checker,
    body_index: i32,
    arena: &AstArena,
    then: &Block,
    or_else: Option<StmtId>,
) -> Option<String> {
    let mut current_then = then;
    let mut current_else = or_else;
    while let Some(other) = current_else {
        let then_open = find_block_open_path(checker, body_index, arena, current_then);
        if then_open.is_some() {
            return then_open;
        }
        if let Stmt::IfStmt(data) = &arena[other] {
            current_then = &data.then;
            current_else = data.or_else;
            continue;
        }
        return find_statement_open_path(checker, body_index, arena, other);
    }
    Some(
        "the `if` has no `else`, so the path where its condition is false does not return"
            .to_owned(),
    )
}

fn find_expression_open_path(
    checker: &Checker,
    body_index: i32,
    arena: &AstArena,
    expr_id: ExprId,
) -> Option<String> {
    if is_path_ending_call(checker, body_index, arena, expr_id) {
        return None;
    }
    if let Expr::MatchExpr { data, .. } = &arena[expr_id] {
        return find_match_open_path(checker, body_index, arena, &data.arms);
    }
    Some("the last statement is not a `return`".to_owned())
}

fn find_match_open_path(
    checker: &Checker,
    body_index: i32,
    arena: &AstArena,
    arms: &[MatchArm],
) -> Option<String> {
    if arms.is_empty() {
        return Some("the `match` has no arms".to_owned());
    }
    for arm in arms {
        if let Some(arm_block) = &arm.block {
            if find_block_open_path(checker, body_index, arena, arm_block).is_some() {
                return Some("a `match` arm does not return".to_owned());
            }
        } else if let Some(arm_body) = arm.body {
            if find_expression_open_path(checker, body_index, arena, arm_body).is_some() {
                return Some("a `match` arm does not return".to_owned());
            }
        } else {
            return Some("a `match` arm does not return".to_owned());
        }
    }
    None
}

#[must_use]
pub(crate) fn find_while_open_path(
    arena: &AstArena,
    label: &str,
    condition: ExprId,
    body: &Block,
) -> Option<String> {
    if let Expr::BoolLit { value: true, .. } = &arena[condition] {
        return find_loop_open_path(arena, label, body);
    }
    Some("a `while` loop can finish without returning".to_owned())
}

#[must_use]
pub(crate) fn find_c_for_open_path(
    arena: &AstArena,
    label: &str,
    condition: Option<ExprId>,
    body: &Block,
) -> Option<String> {
    if let Some(loop_condition) = condition {
        if let Expr::BoolLit { value: true, .. } = &arena[loop_condition] {
            return find_loop_open_path(arena, label, body);
        }
        return Some("a `for` loop can finish without returning".to_owned());
    }
    find_loop_open_path(arena, label, body)
}

fn find_loop_open_path(arena: &AstArena, label: &str, body: &Block) -> Option<String> {
    if has_leaving_break(arena, label, &body.statements, false) {
        return Some("a `break` leaves the loop without returning".to_owned());
    }
    None
}

fn has_leaving_break(arena: &AstArena, label: &str, statements: &[StmtId], nested: bool) -> bool {
    statements
        .iter()
        .any(|&statement| statement_has_leaving_break(arena, label, statement, nested))
}

fn statement_has_leaving_break(
    arena: &AstArena,
    label: &str,
    stmt_id: StmtId,
    nested: bool,
) -> bool {
    match &arena[stmt_id] {
        Stmt::BreakStmt { label: target, .. } => break_leaves_loop(label, target, nested),
        Stmt::BlockStmt(block) => has_leaving_break(arena, label, &block.statements, nested),
        Stmt::IfStmt(data) => if_has_leaving_break(arena, label, &data.then, data.or_else, nested),
        Stmt::WhileStmt(data) => has_leaving_break(arena, label, &data.body.statements, true),
        Stmt::CForStmt(data) => has_leaving_break(arena, label, &data.body.statements, true),
        Stmt::ForStmt(data) => has_leaving_break(arena, label, &data.body.statements, true),
        Stmt::ExprStmt { expression, .. } => {
            expression_has_leaving_break(arena, label, *expression, nested)
        }
        _ => false,
    }
}

fn break_leaves_loop(label: &str, target: &str, nested: bool) -> bool {
    if target.is_empty() {
        !nested
    } else {
        target == label
    }
}

fn if_has_leaving_break(
    arena: &AstArena,
    label: &str,
    then: &Block,
    or_else: Option<StmtId>,
    nested: bool,
) -> bool {
    let mut current_then = then;
    let mut current_else = or_else;
    loop {
        if has_leaving_break(arena, label, &current_then.statements, nested) {
            return true;
        }
        let Some(other) = current_else else {
            return false;
        };
        if let Stmt::IfStmt(data) = &arena[other] {
            current_then = &data.then;
            current_else = data.or_else;
            continue;
        }
        return statement_has_leaving_break(arena, label, other, nested);
    }
}

fn expression_has_leaving_break(
    arena: &AstArena,
    label: &str,
    expr_id: ExprId,
    nested: bool,
) -> bool {
    if let Expr::MatchExpr { data, .. } = &arena[expr_id] {
        for arm in &data.arms {
            if let Some(arm_block) = &arm.block
                && has_leaving_break(arena, label, &arm_block.statements, nested)
            {
                return true;
            }
        }
    }
    false
}
