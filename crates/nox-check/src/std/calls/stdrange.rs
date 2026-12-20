//! Call checks for `std/range` (`std/stdrange.nra`)

use nox_syntax::arena::AstArena;
use nox_syntax::ast::{Arg, Pos};

use crate::check::check::{Checker, Walker, get_expression_pos, report_error};
use crate::check::operands::find_typed_constant;
use crate::std::stdcheckhelp::{check_argument_against, check_argument_count};
use crate::types::Type;

fn check_int_arguments(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    count: usize,
) -> bool {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, count) {
        return false;
    }
    for argument in arguments {
        check_argument_against(checker, walker, arena, argument.value, &Type::TInt);
    }

    true
}

/// Checks a call into `std/range`, returning [`Type::TRange`]
///
/// # Panics
///
/// Panics if `kind` is not a `std/range` builtin check
pub(crate) fn check_range_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    kind: &str,
) -> Type {
    match kind {
        "checkRangeUpTo" => {
            check_int_arguments(checker, walker, arena, pos, arguments, name, 1);
            Type::TRange
        }
        "checkRangeBetween" => {
            check_int_arguments(checker, walker, arena, pos, arguments, name, 2);
            Type::TRange
        }
        "checkRangeStepped" => {
            if check_int_arguments(checker, walker, arena, pos, arguments, name, 3)
                // A step that is zero at compile time never makes progress
                && find_typed_constant(checker, arena, arguments[2].value, &Type::TInt) == Some(0)
            {
                report_error(
                    checker,
                    get_expression_pos(arena, arguments[2].value),
                    "E1270",
                    "the step of Ranges.stepped is 0, so the range is always empty; use a step other than 0",
                );
            }
            Type::TRange
        }
        _ => panic!("checkStdCall: no port of the check {kind} ({name})"),
    }
}
