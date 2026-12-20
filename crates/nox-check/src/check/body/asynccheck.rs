//! Await checks and unused task handle detection (`check/asynccheck.nra`)

use std::sync::Arc;

use nox_syntax::arena::{AstArena, ExprId, PatId};
use nox_syntax::ast::{NodeId, Pattern, Pos};

use crate::check::check::{
    Checker, Walker, get_node_type, intern_composite, note_async_use, report_error, type_string,
};
use crate::collections::Set;
use crate::types::{Type, type_key};

/// Checks an `await` expression and returns its unwrapped result type
pub fn check_await(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    operand: ExprId,
    want: Option<&Type>,
) -> Type {
    note_async_use(checker);
    if !checker.async_body {
        report_await_place(checker, pos);
    }
    let handle_want = want
        .filter(|wanted| **wanted != Type::TVoid)
        .map(|wanted| intern_composite(checker, Type::TAsync(Arc::new(wanted.clone()))));
    let found = walker.check_expression(checker, arena, operand, handle_want.as_ref());
    if let Type::TAsync(value) = found {
        return (*value).clone();
    }
    if found != Type::TVoid {
        let shown = type_string(checker, &found);
        report_error(
            checker,
            pos,
            "E1102",
            &format!(
                "await takes an Async<T>, found {shown}; only the handle of a task can be awaited"
            ),
        );
    }
    Type::TVoid
}

fn report_await_place(checker: &mut Checker, pos: Pos) {
    let place = if checker.generator {
        "in a function* body"
    } else if checker.bodies[checker.body].arrow_depth > 0 {
        "in an arrow function that is not async"
    } else {
        "outside an async body"
    };
    report_error(
        checker,
        pos,
        "E1100",
        &format!(
            "await is allowed only in an async function, an async arrow or an async block, not {place}"
        ),
    );
}

#[must_use]
/// Returns whether `ty` contains an `Async` or thread handle that must not be silently dropped
pub fn holds_handle(checker: &Checker, ty: &Type) -> bool {
    let mut seen = Set::default();
    search_handle(checker, ty, &mut seen)
}

fn search_handle(checker: &Checker, ty: &Type, seen: &mut Set<String>) -> bool {
    let key = type_key(ty);
    if !seen.insert(key) {
        return false;
    }
    match ty {
        Type::TAsync(_) => true,
        Type::TArray(element) | Type::TBox(element) => search_handle(checker, element, seen),
        Type::TFixedArray(pair) => search_handle(checker, &pair.0, seen),
        Type::TMap(pair) => {
            search_handle(checker, &pair.0, seen) || search_handle(checker, &pair.1, seen)
        }
        Type::TStruct(index) => checker.structs[*index]
            .fields
            .iter()
            .any(|field| search_handle(checker, &field.ty, seen)),
        Type::TEnum(index) => checker.enums[*index].variants.iter().any(|variant| {
            variant
                .fields
                .iter()
                .any(|field| search_handle(checker, &field.ty, seen))
        }),
        Type::TDistinct(index) => checker.distincts[*index]
            .base
            .as_ref()
            .is_some_and(|base| search_handle(checker, base, seen)),
        _ => false,
    }
}

/// Reports `E1103` when a `_`-prefixed binding discards a type holding a handle
pub fn check_discarded_name(checker: &mut Checker, pos: Pos, name: &str, ty: &Type) {
    if name.starts_with('_') && holds_handle(checker, ty) {
        report_unused_handle(checker, pos);
    }
}

/// Walks a pattern and reports `E1103` for any discarded binding holding a handle
pub fn check_discarded_pattern(checker: &mut Checker, arena: &AstArena, pat_id: PatId) {
    match &arena[pat_id] {
        Pattern::PatWildcard { id, pos } => check_discarded_part(checker, *id, *pos, "_"),
        Pattern::PatName { id, pos, name } => check_discarded_part(checker, *id, *pos, name),
        Pattern::PatCtor { data, .. } => {
            for &argument in &data.arguments {
                check_discarded_pattern(checker, arena, argument);
            }
        }
        Pattern::PatTuple { arguments, .. } => {
            for &argument in arguments {
                check_discarded_pattern(checker, arena, argument);
            }
        }
        Pattern::PatStruct { fields, .. } => {
            for field in fields {
                check_discarded_pattern(checker, arena, field.pattern);
            }
        }
        Pattern::PatArray { elements, rest, .. } => {
            for &element in elements {
                check_discarded_pattern(checker, arena, element);
            }
            if let Some(rest_pattern) = rest {
                check_discarded_pattern(checker, arena, *rest_pattern);
            }
        }
        Pattern::PatOr { alternatives, .. } => {
            for &alternative in alternatives {
                check_discarded_pattern(checker, arena, alternative);
            }
        }
        Pattern::PatLit { .. } | Pattern::PatCompare { .. } => {}
    }
}

fn check_discarded_part(checker: &mut Checker, node_id: NodeId, pos: Pos, name: &str) {
    if let Some(part_type) = get_node_type(checker, node_id).cloned() {
        check_discarded_name(checker, pos, name, &part_type);
    }
}

/// Reports `E1103` for a dropped `Async` or handle value
pub fn report_unused_handle(checker: &mut Checker, pos: Pos) {
    report_error(
        checker,
        pos,
        "E1103",
        "this Async handle is not used; await it, keep it, pass it on, or let the task run with Async.detach(handle)",
    );
}
