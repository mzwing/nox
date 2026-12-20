//! Call checks for `std/internal/thread` (`std/stdthread.nra`)

use std::sync::Arc;

use nox_syntax::arena::AstArena;
use nox_syntax::ast::{Arg, Pos};

use crate::check::check::{Checker, Walker};
use crate::std::stdcheckhelp::{check_argument_against, check_argument_count};
use crate::types::{FuncType, Type};

// The atomic primitives: name and number of value arguments after the box
struct AtomicPrimitive {
    name: &'static str,
    values: usize,
}

const ATOMIC_PRIMITIVES: &[AtomicPrimitive] = &[
    AtomicPrimitive {
        name: "Threads.atomicLoad",
        values: 0,
    },
    AtomicPrimitive {
        name: "Threads.atomicStore",
        values: 1,
    },
    AtomicPrimitive {
        name: "Threads.atomicExchange",
        values: 1,
    },
    AtomicPrimitive {
        name: "Threads.atomicAdd",
        values: 1,
    },
    AtomicPrimitive {
        name: "Threads.atomicCompareExchange",
        values: 2,
    },
];

fn find_atomic_primitive(name: &str) -> Option<&'static AtomicPrimitive> {
    ATOMIC_PRIMITIVES
        .iter()
        .find(|primitive| primitive.name == name)
}

fn check_option_box(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    // Threads.take gives the Option<T> of a Box<Option<T>>, Threads.result/peek its T
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 1) {
        return Type::TVoid;
    }
    let found = walker.check_expression(checker, arena, arguments[0].value, None);
    if let Type::TBox(inner) = found
        && let Type::TEnum(enum_index) = *inner
    {
        let info = &checker.enums[enum_index];
        if info.module.is_empty() && info.name == "Option" && info.arguments.len() == 1 {
            if name == "Threads.take" {
                return Type::TEnum(enum_index);
            }
            return info.arguments[0].clone();
        }
    }
    // Only std modules call these, with a box of an Option
    panic!("internal error: {name} needs a Box<Option<T>>")
}

fn check_atomic_primitive(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    primitive: &AtomicPrimitive,
) -> Type {
    // A Box<T> first, then the values of type T; std/atomic restricts T to bool and integers
    let count = primitive.values + 1;
    if !check_argument_count(
        checker,
        walker,
        arena,
        pos,
        arguments,
        primitive.name,
        count,
    ) {
        return Type::TVoid;
    }
    let found = walker.check_expression(checker, arena, arguments[0].value, None);
    if let Type::TBox(value_type) = found {
        for argument in &arguments[1..count] {
            check_argument_against(checker, walker, arena, argument.value, &value_type);
        }
        if primitive.name == "Threads.atomicStore" {
            return Type::TVoid;
        }
        if primitive.name == "Threads.atomicCompareExchange" {
            return Type::TBool;
        }
        return value_type.as_ref().clone();
    }
    // Only std/atomic calls these, with a box
    panic!("internal error: {} needs a Box<T>", primitive.name)
}

/// Checks an internal `Threads.*` call
pub(crate) fn check_threads_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    if matches!(name, "Threads.take" | "Threads.result" | "Threads.peek") {
        return check_option_box(checker, walker, arena, pos, arguments, name);
    }
    if let Some(primitive) = find_atomic_primitive(name) {
        return check_atomic_primitive(checker, walker, arena, pos, arguments, primitive);
    }
    if name == "Threads.share" {
        // Any value; only std modules call it
        if check_argument_count(checker, walker, arena, pos, arguments, name, 1) {
            walker.check_expression(checker, arena, arguments[0].value, None);
        }
        return Type::TVoid;
    }
    // Threads.start takes a parameterless function; only std/thread calls it
    if check_argument_count(checker, walker, arena, pos, arguments, name, 1) {
        let work_type = Type::TFunc(Arc::new(FuncType {
            parameters: Box::default(),
            result: Type::TVoid,
            effects: Box::default(),
            binder: -1,
            shared: -1,
        }));
        check_argument_against(checker, walker, arena, arguments[0].value, &work_type);
    }

    Type::TInt
}
