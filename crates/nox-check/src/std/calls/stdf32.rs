//! Call checks for `std/f32` and `Float.from` (`std/stdf32.nra`)

use nox_syntax::arena::AstArena;
use nox_syntax::ast::{Arg, Pos};

use crate::check::check::{Checker, Walker, get_expression_pos, report_error, type_string};
use crate::std::stdcheckhelp::check_argument_count;
use crate::types::{Type, is_integer};

/// Checks `F32.from` and `Float.from`, returning `f32` or `f64`
pub(crate) fn check_f32_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    kind: &str,
) -> Type {
    let (result_type, accepted, accepted_text) = if kind == "checkF32FloatFrom" {
        (Type::TF64, Type::TF32, "an f32")
    } else {
        (Type::TF32, Type::TF64, "an f64")
    };
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 1) {
        return result_type;
    }
    let found = walker.check_expression(checker, arena, arguments[0].value, None);
    // Anything other than the expected float type or an integer is E0941
    if found != accepted && !is_integer(&found) {
        let found_text = type_string(checker, &found);
        report_error(
            checker,
            get_expression_pos(arena, arguments[0].value),
            "E0941",
            &format!("{name} takes {accepted_text} or an integer, found {found_text}"),
        );
    }

    result_type
}
