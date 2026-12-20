//! Call checks for `std/result` and shared callback helper (`std/stdresult.nra`)

use std::sync::Arc;

use nox_syntax::arena::AstArena;
use nox_syntax::ast::{Arg, Pos};

use crate::check::check::{
    Checker, Walker, get_expression_pos, intern_composite, report_error, type_string,
};
use crate::std::stdcheckhelp::{check_argument_against, check_argument_count, make_prelude_enum};
use crate::types::{FuncType, Type};

fn check_result_with_default(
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
    if let Some(enum_type) = check_result_argument(checker, walker, arena, arguments, name, 0) {
        let element = list_enum_arguments(checker, &enum_type)[0].clone();
        check_argument_against(checker, walker, arena, arguments[1].value, &element);

        return element;
    }
    walker.check_expression(checker, arena, arguments[1].value, None);

    Type::TVoid
}

fn check_result_map(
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
    if let Some(result_type) = check_result_argument(checker, walker, arena, arguments, name, 0) {
        let result_args = list_enum_arguments(checker, &result_type).to_vec();
        let is_err_map = name == "Result.mapErr";
        let input = if is_err_map {
            &result_args[1]
        } else {
            &result_args[0]
        };
        if let Some(mapped) = check_callback(
            checker,
            walker,
            arena,
            pos,
            arguments,
            name,
            1,
            vec![input.clone()],
            None,
        ) {
            let pair = if is_err_map {
                vec![result_args[0].clone(), mapped]
            } else {
                vec![mapped, result_args[1].clone()]
            };
            return make_prelude_enum(checker, "Result", pair);
        }
        return Type::TVoid;
    }
    walker.check_expression(checker, arena, arguments[1].value, None);

    Type::TVoid
}

fn check_result_and_then(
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
    if let Some(result_type) = check_result_argument(checker, walker, arena, arguments, name, 0) {
        let result_args = list_enum_arguments(checker, &result_type).to_vec();
        // When the expected Result shares the argument's error type, pass it as a callback hint
        // so `Err("e")` inside the callback needs no annotation
        let want_result = want
            .and_then(|want_type| find_result_enum(checker, want_type))
            .filter(|want_enum| list_enum_arguments(checker, want_enum)[1] == result_args[1]);
        let callback_result = check_callback(
            checker,
            walker,
            arena,
            pos,
            arguments,
            name,
            1,
            vec![result_args[0].clone()],
            want_result,
        );
        if let Some(returned) =
            check_callback_returns_result(checker, arena, arguments, name, callback_result.as_ref())
        {
            // Keep the original error type: an Err passes through unchanged
            let returned_error = &list_enum_arguments(checker, &returned)[1];
            if *returned_error != result_args[1] {
                let message = format!(
                    "expected {}, found {}",
                    type_string(checker, &result_args[1]),
                    type_string(checker, returned_error),
                );
                report_error(
                    checker,
                    get_expression_pos(arena, arguments[1].value),
                    "E0119",
                    &message,
                );
            }
            return returned;
        }
        return Type::TVoid;
    }
    walker.check_expression(checker, arena, arguments[1].value, None);

    Type::TVoid
}

fn check_result_to_option(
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
    if let Some(result_type) = check_result_argument(checker, walker, arena, arguments, name, 0) {
        let result_args = list_enum_arguments(checker, &result_type);
        let element = if name == "Result.err" {
            result_args[1].clone()
        } else {
            result_args[0].clone()
        };
        return make_prelude_enum(checker, "Option", vec![element]);
    }

    Type::TVoid
}

fn find_result_enum(checker: &Checker, found: &Type) -> Option<Type> {
    if let Type::TEnum(index) = found {
        let info = &checker.enums[*index];
        // A user enum of the same name is not accepted
        if info.name != "Result" || info.arguments.is_empty() {
            return None;
        }
        if checker.scopes[0].generics.get("Result") == Some(&info.generic) {
            return Some(found.clone());
        }
    }

    None
}

fn list_enum_arguments<'a>(checker: &'a Checker, enum_type: &Type) -> &'a [Type] {
    if let Type::TEnum(index) = enum_type {
        return &checker.enums[*index].arguments;
    }

    &[]
}

fn check_result_argument(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    arguments: &[Arg],
    name: &str,
    index: usize,
) -> Option<Type> {
    let found = walker.check_expression(checker, arena, arguments[index].value, None);
    if let Some(enum_type) = find_result_enum(checker, &found) {
        return Some(enum_type);
    }
    if found == Type::TVoid {
        return None;
    }
    let argument_pos = get_expression_pos(arena, arguments[index].value);
    let message = format!(
        "{name} needs a Result<T, E>, found {}",
        type_string(checker, &found)
    );
    report_error(checker, argument_pos, "E0910", &message);

    None
}

/// Checks a callback argument passed to a std helper such as `Result.map` or `Map.update`
#[expect(
    clippy::too_many_arguments,
    reason = "faithful 1:1 port of upstream stdresult::checkCallback"
)]
pub(crate) fn check_callback(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    index: usize,
    parameters: Vec<Type>,
    result: Option<Type>,
) -> Option<Type> {
    let argument = arguments[index].value;
    if arguments[index].is_mutable {
        report_error(
            checker,
            pos,
            "E0313",
            &format!("{name} does not change its arguments; remove `mutable`"),
        );
    }
    let errors_before = checker.errors.len();
    // An arrow receives parameter hints and a stack environment since the builtin never stores it
    let found = walker.check_arrow_argument(checker, arena, argument, &parameters, result.as_ref());
    // The callback may assign a variable read by another argument
    walker.check_borrowed(checker, arena, arguments);
    let argument_pos = get_expression_pos(arena, argument);
    if let Type::TFunc(func) = &found {
        if func.result == Type::TVoid {
            // Skip E0913 when checking the arrow body already emitted a diagnostic
            if checker.errors.len() == errors_before {
                report_error(
                    checker,
                    argument_pos,
                    "E0913",
                    &format!("{name} needs a function that returns a value"),
                );
            }
            return None;
        }
        let expected_result = result.unwrap_or_else(|| func.result.clone());
        let expected_type = intern_composite(
            checker,
            Type::TFunc(Arc::new(FuncType {
                parameters: parameters.into_boxed_slice(),
                result: expected_result.clone(),
                effects: Box::default(),
                binder: -1,
                shared: -1,
            })),
        );
        checker.loose_functions = true;
        walker.expect_type(checker, argument_pos, Some(&expected_type), &found);
        checker.loose_functions = false;

        return Some(expected_result);
    }
    if found != Type::TVoid {
        let message = format!(
            "{name} needs a function as argument {}, found {}",
            index + 1,
            type_string(checker, &found),
        );
        report_error(checker, argument_pos, "E0911", &message);
    }

    None
}

fn check_callback_returns_result(
    checker: &mut Checker,
    arena: &AstArena,
    arguments: &[Arg],
    name: &str,
    callback_result: Option<&Type>,
) -> Option<Type> {
    let result_type = callback_result?;
    if let Some(enum_type) = find_result_enum(checker, result_type) {
        return Some(enum_type);
    }
    let message = format!(
        "{name} needs a function that returns Result, found one that returns {}",
        type_string(checker, result_type),
    );
    report_error(
        checker,
        get_expression_pos(arena, arguments[1].value),
        "E0912",
        &message,
    );

    None
}

/// Checks a call into `std/result`
///
/// # Panics
///
/// Panics if `kind` is not a `std/result` builtin check
#[expect(
    clippy::too_many_arguments,
    reason = "checks builtin call with arena-allocated argument expressions"
)]
pub(crate) fn check_result_call(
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
        "checkResultMap" => check_result_map(checker, walker, arena, pos, arguments, name),
        "checkResultAndThen" => {
            check_result_and_then(checker, walker, arena, pos, arguments, name, want)
        }
        "checkResultWithDefault" => {
            check_result_with_default(checker, walker, arena, pos, arguments, name)
        }
        "checkResultToOption" => {
            check_result_to_option(checker, walker, arena, pos, arguments, name)
        }
        _ => panic!("checkStdCall: no port of the check {kind} ({name})"),
    }
}
