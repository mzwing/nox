//! Call checks for `std/test` (`std/stdtest.nra`)

use std::sync::Arc;

use nox_syntax::arena::AstArena;
use nox_syntax::ast::{Arg, Pos};

use crate::check::check::{Checker, Walker, lookup_trait, report_error, type_string};
use crate::check::traits::type_implements;
use crate::std::stdcheckhelp::{check_argument_against, check_argument_count};
use crate::types::{FuncType, Type};

fn check_test_only(checker: &mut Checker, pos: Pos, name: &str) {
    if !checker.in_test {
        report_error(
            checker,
            pos,
            "E0907",
            &format!("{name} can only be called inside a `test` block"),
        );
    }
}

fn check_test_compare(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    check_test_only(checker, pos, name);
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 2) {
        return Type::TVoid;
    }
    for argument in arguments {
        if argument.is_mutable {
            report_error(
                checker,
                pos,
                "E0313",
                &format!("{name} does not change its arguments; remove `mutable`"),
            );
        }
    }
    let first = walker.check_expression(checker, arena, arguments[0].value, None);
    check_argument_against(checker, walker, arena, arguments[1].value, &first);
    if first == Type::TVoid {
        return Type::TVoid;
    }
    // Both values need Equatable and Show
    for trait_name in ["Equatable", "Show"] {
        let trait_index = lookup_trait(checker, trait_name);
        if !type_implements(checker, &first, trait_index) {
            let message = format!(
                "{} does not implement {trait_name}",
                type_string(checker, &first)
            );
            report_error(checker, pos, "E0524", &message);
        }
    }

    Type::TVoid
}

fn check_test_panics(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    check_test_only(checker, pos, name);
    let callback = Type::TFunc(Arc::new(FuncType {
        parameters: Box::default(),
        result: Type::TVoid,
        effects: Box::default(),
        binder: -1,
        shared: -1,
    }));
    let mut parameters = vec![callback];
    if name == "Test.panicsWith" {
        parameters.push(Type::TStr);
    }

    walker.check_fixed_call(
        checker,
        arena,
        pos,
        arguments,
        name,
        &parameters,
        &Type::TVoid,
    )
}

fn check_test_golden(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    check_test_only(checker, pos, name);

    walker.check_fixed_call(
        checker,
        arena,
        pos,
        arguments,
        name,
        &[Type::TStr, Type::TStr],
        &Type::TVoid,
    )
}

/// Checks a call into `std/test`
///
/// # Panics
///
/// Panics if `kind` is not a `std/test` builtin check
pub(crate) fn check_test_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    kind: &str,
) -> Type {
    match kind {
        "checkTestCompare" => check_test_compare(checker, walker, arena, pos, arguments, name),
        "checkTestPanics" => check_test_panics(checker, walker, arena, pos, arguments, name),
        "checkTestGolden" => check_test_golden(checker, walker, arena, pos, arguments, name),
        _ => panic!("checkStdCall: no port of the check {kind} ({name})"),
    }
}
