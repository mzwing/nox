//! Call checks for `std/internal/async` (`std/stdasync.nra`)

use std::sync::Arc;

use nox_syntax::arena::AstArena;
use nox_syntax::ast::{Arg, Pos};

use crate::check::check::{Checker, Walker};
use crate::std::stdcheckhelp::{check_argument_against, check_argument_count};
use crate::types::{FuncType, Type};

fn check_handle(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    arguments: &[Arg],
    index: usize,
    name: &str,
) -> Type {
    let found = walker.check_expression(checker, arena, arguments[index].value, None);
    if let Type::TAsync(value) = found {
        return value.as_ref().clone();
    }
    // Only std/async calls these, with handles
    panic!("internal error: {name} needs a handle")
}

/// Checks an internal `Tasks.*` call
pub(crate) fn check_tasks_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    if name == "Tasks.then" {
        if !check_argument_count(checker, walker, arena, pos, arguments, name, 2) {
            return Type::TVoid;
        }
        let value = check_handle(checker, walker, arena, arguments, 0, name);
        let callback = Type::TFunc(Arc::new(FuncType {
            parameters: Box::from([Type::TAsync(Arc::new(value))]),
            result: Type::TVoid,
            effects: Box::default(),
            binder: -1,
            shared: -1,
        }));
        check_argument_against(checker, walker, arena, arguments[1].value, &callback);

        return Type::TVoid;
    }
    if name == "Tasks.next" {
        return walker.check_stream_next(checker, arena, pos, arguments, name);
    }
    if name == "Tasks.watch" {
        if !check_argument_count(checker, walker, arena, pos, arguments, name, 3) {
            return Type::TVoid;
        }
        let int_handle = Type::TAsync(Arc::new(Type::TInt));
        check_argument_against(checker, walker, arena, arguments[0].value, &int_handle);
        check_handle(checker, walker, arena, arguments, 1, name);
        check_argument_against(checker, walker, arena, arguments[2].value, &Type::TInt);

        return Type::TVoid;
    }
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 1) {
        return Type::TVoid;
    }
    let value = check_handle(checker, walker, arena, arguments, 0, name);
    if name == "Tasks.finished" {
        return Type::TBool;
    }
    if name == "Tasks.value" || name == "Tasks.runUntilDone" {
        return value;
    }

    Type::TVoid
}
