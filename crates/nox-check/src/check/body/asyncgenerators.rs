//! Async generator yield and `Async.next` checks (`check/asyncgenerators.nra`)

use std::sync::Arc;

use nox_syntax::arena::{AstArena, ExprId};
use nox_syntax::ast::{Arg, Pos, YieldBinding};

use crate::check::body::exprs::{check_expression, expect_type};
use crate::check::check::{
    Checker, Walker, declare_local, get_expression_pos, intern_composite, report_error, type_string,
};
use crate::check::contracts::{prove_result, reject_delegated_results};
use crate::std::stdcheckhelp::{check_argument_count, make_prelude_enum};
use crate::types::{AsyncGeneratorType, Type};

/// Registers the prelude `Option<T>` instantiation for an `AsyncGenerator<T>` body
pub fn prepare_stream_body(checker: &mut Checker, result: &Type) {
    // Emit each step's Option<T> even when nothing in the program calls Async.next
    if let Type::TAsyncGenerator(gen_ty) = result {
        make_prelude_enum(checker, "Option", vec![gen_ty.element.clone()]);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "stream yield check takes arena, span, value, delegate flag, binding, and element type"
)]
/// Checks a `yield` expression inside an `async function*` stream body
pub fn check_stream_yield(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    value: ExprId,
    delegate: bool,
    binding: Option<&YieldBinding>,
    element: &Type,
) {
    if let Some(bound) = binding {
        report_error(
            checker,
            pos,
            "E1115",
            &format!(
                "`const {} = yield value` needs a coroutine, and an async generator has no input; write `yield value`",
                bound.name
            ),
        );
        declare_local(
            checker,
            bound.id,
            bound.pos,
            &bound.name,
            Type::TVoid,
            bound.is_mutable,
            false,
        );
    }
    if !delegate {
        let errors_before = checker.errors.len();
        let found = check_expression(checker, walker, arena, value, Some(element));
        expect_type(
            checker,
            get_expression_pos(arena, value),
            Some(element),
            &found,
        );
        if checker.errors.len() == errors_before {
            prove_result(checker, arena, value);
        }
        return;
    }
    reject_delegated_results(checker, pos);
    let found = check_expression(checker, walker, arena, value, None);
    let matches = matches!(
        &found,
        Type::TAsyncGenerator(other) if other.element == *element
    );
    if matches || found == Type::TVoid {
        return;
    }
    let wanted = type_string(
        checker,
        &Type::TAsyncGenerator(Arc::new(AsyncGeneratorType {
            element: element.clone(),
            effects: Box::from([]),
            binder: -1,
            origin: -1,
        })),
    );
    let text = type_string(checker, &found);
    if matches!(found, Type::TGenerator(_)) {
        report_error(
            checker,
            get_expression_pos(arena, value),
            "E1116",
            &format!(
                "yield* in an async generator needs a {wanted}, found {text}; write `for (const x of g) {{ yield x }}`"
            ),
        );
        return;
    }
    report_error(
        checker,
        get_expression_pos(arena, value),
        "E1116",
        &format!("yield* in an async generator needs a {wanted}, found {text}"),
    );
}

/// # Panics
///
/// Panics if the argument does not have an `AsyncGenerator` type
pub fn check_stream_next(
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
    let found = check_expression(checker, walker, arena, arguments[0].value, None);
    if let Type::TAsyncGenerator(gen_ty) = found {
        let option = make_prelude_enum(checker, "Option", vec![gen_ty.element.clone()]);
        return intern_composite(checker, Type::TAsync(Arc::new(option)));
    }
    panic!("internal error: {name} needs an AsyncGenerator")
}
