//! Call checks for `std/box` (`std/stdbox.nra`)

use std::sync::Arc;

use nox_syntax::arena::AstArena;
use nox_syntax::ast::{Arg, Pos};

use crate::check::check::{Checker, Walker, intern_composite};
use crate::std::stdcheckhelp::check_argument_count;
use crate::types::Type;

fn check_box_new(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    want: Option<&Type>,
) -> Type {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 1) {
        return Type::TVoid;
    }
    let hint = match want {
        Some(Type::TBox(element)) => Some(element.as_ref()),
        _ => None,
    };
    let element = walker.check_expression(checker, arena, arguments[0].value, hint);

    intern_composite(checker, Type::TBox(Arc::new(element)))
}

/// Checks a call into `std/box`, returning its resolved [`Type`]
///
/// # Panics
///
/// Panics if `kind` is not a `std/box` builtin check
#[expect(
    clippy::too_many_arguments,
    reason = "checks builtin call with arena-allocated argument expressions"
)]
pub(crate) fn check_box_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    kind: &str,
    want: Option<&Type>,
) -> Type {
    if kind == "checkBoxNew" {
        return check_box_new(checker, walker, arena, pos, arguments, name, want);
    }
    panic!("checkStdCall: no port of the check {kind} ({name})")
}
