//! Call checks for `std/array` (`std/stdarray.nra`)

use std::sync::Arc;

use nox_syntax::arena::AstArena;
use nox_syntax::ast::{Arg, Pos};

use crate::check::check::{Checker, Walker, intern_composite, report_error, type_string};
use crate::check::resolve::find_tuple_type;
use crate::std::stdcheckhelp::{check_argument_against, check_argument_count, make_prelude_enum};
use crate::types::Type;

fn check_array_length(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 1) {
        return Type::TVoid;
    }
    let found = walker.check_expression(checker, arena, arguments[0].value, None);
    if let Type::TArray(element) = &found {
        if name == "Array.length" {
            return Type::TInt;
        }
        if checker.for_source_line != pos.line || checker.for_source_column != pos.column {
            report_error(
                checker,
                pos,
                "E0920",
                &format!(
                    "{name} can only be the source of a for ... of loop; use the array itself"
                ),
            );
            return Type::TVoid;
        }
        if name == "Array.entries" {
            let tuple_type = find_tuple_type(checker, vec![Type::TInt, element.as_ref().clone()]);
            return intern_composite(checker, Type::TArray(Arc::new(tuple_type)));
        }
        return found;
    }
    let message = format!(
        "{name} needs an array, found {}",
        type_string(checker, &found)
    );
    report_error(checker, pos, "E0904", &message);

    Type::TVoid
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks array mutating call with arena-allocated argument expressions"
)]
fn check_array_mutate(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    usage: &str,
    fixed_second: Option<&Type>,
) -> Type {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 2) {
        return Type::TVoid;
    }
    if !arguments[0].is_mutable {
        report_error(checker, pos, "E0905", usage);
    }
    let found = walker.check_expression(checker, arena, arguments[0].value, None);
    if let Type::TArray(element) = &found {
        // The argument is checked before check_mutable_argument reads its local
        walker.check_mutable_argument(checker, arena, arguments[0].value);
        let expected = fixed_second.unwrap_or(element);
        check_argument_against(checker, walker, arena, arguments[1].value, expected);
        walker.check_exclusive(checker, arena, arguments, &[0]);

        return Type::TVoid;
    }
    let message = format!(
        "{name} needs an array, found {}",
        type_string(checker, &found)
    );
    report_error(checker, pos, "E0906", &message);

    Type::TVoid
}

fn check_array_filled(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    want: Option<&Type>,
) -> Type {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 2) {
        return Type::TVoid;
    }
    // The expected Option<Array<T>> type hints the element expression
    let hint = match want {
        Some(Type::TEnum(enum_index)) => {
            let wanted = &checker.enums[*enum_index];
            if wanted.name == "Option"
                && wanted.arguments.len() == 1
                && let Type::TArray(want_element) = &wanted.arguments[0]
            {
                Some(want_element.as_ref().clone())
            } else {
                None
            }
        }
        _ => None,
    };
    let element = walker.check_expression(checker, arena, arguments[0].value, hint.as_ref());
    check_argument_against(checker, walker, arena, arguments[1].value, &Type::TInt);
    let array_type = intern_composite(checker, Type::TArray(Arc::new(element)));

    make_prelude_enum(checker, "Option", vec![array_type])
}

fn check_array_with_capacity(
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
    check_argument_against(checker, walker, arena, arguments[0].value, &Type::TInt);
    // Only the expected type determines the element type
    if let Some(want_type @ Type::TArray(_)) = want {
        return want_type.clone();
    }
    report_error(
        checker,
        pos,
        "E0302",
        "cannot tell the type of the elements of Array.withCapacity here; add a type annotation",
    );

    Type::TVoid
}

/// Checks a call into `std/array`
///
/// # Panics
///
/// Panics if `kind` is not a `std/array` builtin check
#[expect(
    clippy::too_many_arguments,
    reason = "checks builtin call with arena-allocated argument expressions"
)]
pub(crate) fn check_array_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    kind: &str,
    want: Option<&Type>,
) -> Type {
    match kind {
        "checkArrayLength" => check_array_length(checker, walker, arena, pos, arguments, name),
        "checkArrayPush" => check_array_mutate(
            checker,
            walker,
            arena,
            pos,
            arguments,
            name,
            "Array.push changes the array; write Array.push(mutable items, value)",
            None,
        ),
        "checkArrayTruncate" => check_array_mutate(
            checker,
            walker,
            arena,
            pos,
            arguments,
            name,
            "Array.truncate changes the array; write Array.truncate(mutable items, length)",
            Some(&Type::TInt),
        ),
        "checkArrayFilled" => {
            check_array_filled(checker, walker, arena, pos, arguments, name, want)
        }
        "checkArrayWithCapacity" => {
            check_array_with_capacity(checker, walker, arena, pos, arguments, name, want)
        }
        _ => panic!("checkStdCall: no port of the check {kind} ({name})"),
    }
}
