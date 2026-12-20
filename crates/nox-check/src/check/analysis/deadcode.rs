//! Unreachable statement detection and removal fix (E1500) (`check/deadcode.nra`)

use nox_syntax::arena::{AstArena, ExprId, StmtId};
use nox_syntax::ast::{Block, Expr, Pos, Stmt};
use nox_syntax::fixes::{create_edit, create_fix};

use crate::check::check::{Checker, report_error_fix};
use crate::check::pathends::{find_c_for_open_path, find_while_open_path, is_path_ending_call};

pub(crate) fn check_dead_code(checker: &mut Checker, arena: &AstArena, block: &Block) {
    // The first statement after one that leaves is dead; the fix removes it and every
    // statement after it, up to the closing brace
    let count = block.statements.len();
    let mut index = 0;
    while index + 1 < count {
        if is_leaving(checker, arena, block.statements[index]) {
            let start = arena[block.statements[index + 1]].pos();
            let (edit_start, edit_end) = if start.line > arena[block.statements[index]].pos().line
                && block.end.line > start.line
            {
                (
                    Pos {
                        line: start.line,
                        column: 1,
                    },
                    Pos {
                        line: block.end.line,
                        column: 1,
                    },
                )
            } else {
                (start, block.end)
            };
            report_error_fix(
                checker,
                start,
                "E1500",
                vec![create_fix(
                    "remove the unreachable statements",
                    vec![create_edit(edit_start, edit_end, "")],
                )],
                "this statement is unreachable: the statement before it always leaves the block",
            );
            return;
        }
        index += 1;
    }
}

fn is_block_leaving(checker: &Checker, arena: &AstArena, block: &Block) -> bool {
    block
        .statements
        .iter()
        .any(|&statement| is_leaving(checker, arena, statement))
}

fn is_leaving(checker: &Checker, arena: &AstArena, statement: StmtId) -> bool {
    match &arena[statement] {
        Stmt::ReturnStmt { .. } | Stmt::BreakStmt { .. } | Stmt::ContinueStmt { .. } => true,
        Stmt::BlockStmt(block) => is_block_leaving(checker, arena, block),
        Stmt::IfStmt(data) => is_if_leaving(checker, arena, &data.then, data.or_else),
        Stmt::ExprStmt { expression, .. } => {
            is_path_ending_call(checker, checker.body, arena, *expression)
                || is_match_leaving(checker, arena, *expression)
        }
        Stmt::WhileStmt(data) => {
            find_while_open_path(arena, &data.label, data.condition, &data.body).is_none()
        }
        Stmt::CForStmt(data) => {
            find_c_for_open_path(arena, &data.label, data.condition, &data.body).is_none()
        }
        _ => false,
    }
}

fn is_if_leaving(
    checker: &Checker,
    arena: &AstArena,
    then: &Block,
    or_else: Option<StmtId>,
) -> bool {
    let mut current_then = then;
    let mut current_else = or_else;
    while let Some(other) = current_else {
        if !is_block_leaving(checker, arena, current_then) {
            return false;
        }
        if let Stmt::IfStmt(data) = &arena[other] {
            current_then = &data.then;
            current_else = data.or_else;
            continue;
        }
        return is_leaving(checker, arena, other);
    }
    false
}

fn is_match_leaving(checker: &Checker, arena: &AstArena, expression: ExprId) -> bool {
    let Expr::MatchExpr { data, .. } = &arena[expression] else {
        return false;
    };
    if data.arms.is_empty() {
        return false;
    }
    for arm in &data.arms {
        if let Some(arm_block) = &arm.block {
            if !is_block_leaving(checker, arena, arm_block) {
                return false;
            }
        } else if let Some(arm_body) = arm.body {
            if !is_path_ending_call(checker, checker.body, arena, arm_body) {
                return false;
            }
        } else {
            return false;
        }
    }
    true
}
