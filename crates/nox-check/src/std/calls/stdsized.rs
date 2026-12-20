//! Call checks for `std/i8`..`std/u64` and `std/int` conversions (`std/stdsized.nra`)

use nox_syntax::arena::AstArena;
use nox_syntax::ast::{Arg, Pos};

use crate::check::check::{Checker, Walker, get_expression_pos, report_error, type_string};
use crate::std::stdcheckhelp::check_argument_count;
use crate::std::stdsized::{SizedRow, converts_losslessly, find_row};
use crate::std::stdtypes::std_type;
use crate::types::{Type, is_integer};

fn read_prefix(name: &str) -> &str {
    name.split_once('.').map_or(name, |(prefix, _)| prefix)
}

fn find_type_row(ty: &Type) -> &'static SizedRow {
    let prefix = match ty {
        Type::TI8 => "I8",
        Type::TI16 => "I16",
        Type::TI32 => "I32",
        Type::TU8 => "U8",
        Type::TU16 => "U16",
        Type::TU32 => "U32",
        Type::TU64 => "U64",
        _ => "Int",
    };

    find_row(prefix)
}

fn check_sized_conversion(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    is_from: bool,
) -> Type {
    let target = find_row(read_prefix(name));
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 1) {
        return std_type(checker, target.type_text);
    }
    let found = walker.check_expression(checker, arena, arguments[0].value, None);
    let argument_pos = get_expression_pos(arena, arguments[0].value);
    let found_text = type_string(checker, &found);
    // `from` also requires a source type that converts without loss (E0940)
    if !is_integer(&found) {
        report_error(
            checker,
            argument_pos,
            "E0941",
            &format!("{name} takes an integer, found {found_text}"),
        );
    } else if is_from && !converts_losslessly(find_type_row(&found), target) {
        report_error(
            checker,
            argument_pos,
            "E0940",
            &format!(
                "{name} cannot take {found_text} without loss; use {}.tryFrom or {}.wrap",
                target.prefix, target.prefix
            ),
        );
    }

    std_type(checker, target.type_text)
}

/// Checks an integer conversion call (`from`, `tryFrom`, `wrap`)
///
/// # Panics
///
/// Panics if `kind` is not an integer conversion builtin check
pub(crate) fn check_sized_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    kind: &str,
) -> Type {
    match kind {
        "checkSizedFrom" => {
            check_sized_conversion(checker, walker, arena, pos, arguments, name, true)
        }
        "checkSizedWrap" => {
            check_sized_conversion(checker, walker, arena, pos, arguments, name, false)
        }
        "checkSizedTryFrom" => {
            check_sized_conversion(checker, walker, arena, pos, arguments, name, false);
            let target = find_row(read_prefix(name));
            std_type(checker, &format!("Option<{}>", target.type_text))
        }
        _ => panic!("checkStdCall: no port of the check {kind} ({name})"),
    }
}
