//! Call checks for internal cell and coroutine runtime helpers (`std/stdinternal.nra`)

use nox_syntax::arena::AstArena;
use nox_syntax::ast::{Arg, Pos};

use crate::check::check::{Checker, Walker};
use crate::std::stdcheckhelp::{check_argument_against, check_argument_count, make_prelude_enum};
use crate::types::Type;

fn check_co_resume(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    let count = if name == "Co.resume" { 2 } else { 1 };
    if !check_argument_count(checker, walker, arena, pos, arguments, name, count) {
        return Type::TVoid;
    }
    let found = walker.check_expression(checker, arena, arguments[0].value, None);
    if let Type::TGenerator(gen_ty) = found {
        walker.check_mutable_argument(checker, arena, arguments[0].value);
        if count == 2 {
            check_argument_against(checker, walker, arena, arguments[1].value, &gen_ty.input);
        }
        walker.check_exclusive(checker, arena, arguments, &[0]);

        return make_prelude_enum(checker, "Option", vec![gen_ty.element.clone()]);
    }
    // Only std/coroutine calls these, with the right arguments
    panic!("internal error: {name} needs a generator")
}

fn check_cell_store(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 2) {
        return Type::TVoid;
    }
    let found = walker.check_expression(checker, arena, arguments[0].value, None);
    if let Type::TBox(element) = found {
        check_argument_against(checker, walker, arena, arguments[1].value, &element);

        return Type::TVoid;
    }
    // Only std/cell calls this, with a box
    panic!("internal error: {name} needs a box")
}

/// Checks an internal cell or coroutine call
///
/// # Panics
///
/// Panics if `kind` is not an internal cell/coroutine builtin check
pub(crate) fn check_internal_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    kind: &str,
) -> Type {
    match kind {
        "checkCellStore" => check_cell_store(checker, walker, arena, pos, arguments, name),
        "checkCoResume" => check_co_resume(checker, walker, arena, pos, arguments, name),
        _ => panic!("checkStdCall: no port of the check {kind} ({name})"),
    }
}
