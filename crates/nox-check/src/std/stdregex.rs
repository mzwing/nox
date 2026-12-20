//! Regex checked-literal validation (`std/stdregex.nra`)

use nox_syntax::arena::{AstArena, ExprId};
use nox_syntax::ast::{Expr, Pos};

use crate::check::check::{CONST_BUSY, Checker, report_error};

#[must_use]
pub(crate) fn find_callee_alias(arena: &AstArena, callee: ExprId) -> &str {
    if let Expr::FieldExpr { target, .. } = &arena[callee]
        && let Expr::Ident { name, .. } = &arena[*target]
    {
        return name;
    }
    ""
}

pub(crate) fn check_regex_checked_use(
    checker: &mut Checker,
    pos: Pos,
    func_index: i32,
    alias: &str,
    name: &str,
    is_call: bool,
) {
    let info = &checker.functions[func_index];
    if info.module != "std/regex" || info.name != "checked" {
        return;
    }
    if is_call && is_constant_body(checker) {
        return;
    }
    let (written, compile) = if alias.is_empty() {
        (name.to_owned(), "compile from std/regex".to_owned())
    } else {
        (format!("{alias}.{name}"), format!("{alias}.compile"))
    };
    report_error(
        checker,
        pos,
        "E1360",
        &format!("{written} can only be the value of a top-level const; use {compile}"),
    );
}

fn is_constant_body(checker: &Checker) -> bool {
    if checker.body < 0 {
        return false;
    }
    let body = &checker.bodies[checker.body];
    if body.kind != "const" {
        return false;
    }
    checker.consts.iter().any(|info| {
        info.state == CONST_BUSY && info.name == body.name && info.scope == checker.current
    })
}
