//! Checks for `for await` loops over async generators (`check/forawait.nra`)

use nox_syntax::arena::{AstArena, ExprId};
use nox_syntax::ast::Pos;

use crate::check::check::{Checker, get_expression_pos, note_async_use, report_error, type_string};
use crate::std::stdcheckhelp::make_prelude_enum;
use crate::types::Type;

/// Reports an error if `for await` appears outside an async body
pub fn check_for_await_place(checker: &mut Checker, pos: Pos) {
    note_async_use(checker);
    if checker.async_body {
        return;
    }
    let place = if checker.generator {
        "in a function* body that is not async"
    } else if checker.bodies[checker.body].arrow_depth > 0 {
        "in an arrow function that is not async"
    } else {
        "outside an async body"
    };
    report_error(
        checker,
        pos,
        "E1122",
        &format!(
            "for await is allowed only in an async function, an async arrow, an async block or an async generator, not {place}"
        ),
    );
}

/// Extracts the yielded element type from an `AsyncGenerator` iterable and registers `Option<T>`
pub fn find_stream_element(
    checker: &mut Checker,
    arena: &AstArena,
    iterable: ExprId,
    iterable_type: &Type,
) -> Type {
    if let Type::TAsyncGenerator(gen_ty) = iterable_type {
        make_prelude_enum(checker, "Option", vec![gen_ty.element.clone()]);
        return gen_ty.element.clone();
    }
    if *iterable_type == Type::TVoid {
        return Type::TVoid;
    }
    let pos = get_expression_pos(arena, iterable);
    let text = type_string(checker, iterable_type);
    if matches!(iterable_type, Type::TGenerator(_)) {
        report_error(
            checker,
            pos,
            "E1123",
            &format!(
                "for await reads an AsyncGenerator<T>, found {text}; read a Generator<T> with `for (const x of g)`, which works in an async body"
            ),
        );
    } else if let Type::TArray(element) = iterable_type
        && matches!(**element, Type::TAsync(_))
    {
        report_error(
            checker,
            pos,
            "E1123",
            &format!(
                "for await reads an AsyncGenerator<T>, found {text}; loop with `for (const handle of handles)` and `await handle` in the body"
            ),
        );
    } else {
        report_error(
            checker,
            pos,
            "E1123",
            &format!("for await reads an AsyncGenerator<T>, found {text}"),
        );
    }
    Type::TVoid
}

/// Reports an error when a plain `for` loop iterates over an `AsyncGenerator`
pub fn report_plain_stream_loop(
    checker: &mut Checker,
    arena: &AstArena,
    iterable: ExprId,
    iterable_type: &Type,
) {
    let text = type_string(checker, iterable_type);
    report_error(
        checker,
        get_expression_pos(arena, iterable),
        "E1124",
        &format!(
            "for ... of cannot read {text}, whose values may wait; write `for await (const x of stream)` in an async body"
        ),
    );
}

/// Reports `E1105` when `for await` declares a `mutable` loop variable
pub fn report_mutable_stream_loop(checker: &mut Checker, pos: Pos) {
    report_error(
        checker,
        pos,
        "E1105",
        "`for await (mutable ...)` is not allowed: a stream's values are not elements to change in place; write `for await (const x of stream)`",
    );
}
