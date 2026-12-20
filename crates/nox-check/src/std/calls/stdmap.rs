//! Call checks for `std/map` (`std/stdmap.nra`)

use std::sync::Arc;

use nox_syntax::arena::AstArena;
use nox_syntax::ast::{Arg, Pos};

use crate::check::check::{Checker, Walker, intern_composite, report_error, type_string};
use crate::check::resolve::find_tuple_type;
use crate::std::calls::stdresult::check_callback;
use crate::std::stdcheckhelp::{check_argument_against, check_argument_count};
use crate::types::Type;

fn check_map_argument(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    index: usize,
) -> Option<(Type, Type)> {
    let found = walker.check_expression(checker, arena, arguments[index].value, None);
    if let Type::TMap(pair) = found {
        return Some(pair.as_ref().clone());
    }
    let message = format!("{name} needs a map, found {}", type_string(checker, &found));
    report_error(checker, pos, "E0902", &message);

    None
}

fn check_map_size(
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
    check_map_argument(checker, walker, arena, pos, arguments, name, 0);

    Type::TInt
}

fn check_map_remove(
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
    if !arguments[0].is_mutable {
        report_error(
            checker,
            pos,
            "E0903",
            "Map.remove changes the map; write Map.remove(mutable m, key)",
        );
    }
    let map_type = check_map_argument(checker, walker, arena, pos, arguments, name, 0);
    walker.check_mutable_argument(checker, arena, arguments[0].value);
    if let Some((key_type, _)) = map_type {
        check_argument_against(checker, walker, arena, arguments[1].value, &key_type);
        walker.check_exclusive(checker, arena, arguments, &[0]);

        return Type::TBool;
    }
    walker.check_expression(checker, arena, arguments[1].value, None);

    Type::TVoid
}

fn check_map_update(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 4) {
        return Type::TVoid;
    }
    if !arguments[0].is_mutable {
        report_error(
            checker,
            pos,
            "E0903",
            "Map.update changes the map; write Map.update(mutable m, key, initial, change)",
        );
    }
    let map_type = check_map_argument(checker, walker, arena, pos, arguments, name, 0);
    walker.check_mutable_argument(checker, arena, arguments[0].value);
    if let Some((key_type, value_type)) = map_type {
        check_argument_against(checker, walker, arena, arguments[1].value, &key_type);
        check_argument_against(checker, walker, arena, arguments[2].value, &value_type);
        check_callback(
            checker,
            walker,
            arena,
            pos,
            arguments,
            name,
            3,
            vec![value_type.clone()],
            Some(value_type),
        );
        walker.check_exclusive(checker, arena, arguments, &[0]);

        return Type::TVoid;
    }
    for argument in &arguments[1..4] {
        walker.check_expression(checker, arena, argument.value, None);
    }

    Type::TVoid
}

fn check_map_iter(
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
    if let Some((key_type, value_type)) =
        check_map_argument(checker, walker, arena, pos, arguments, name, 0)
    {
        if name == "Map.keys" {
            return intern_composite(checker, Type::TArray(Arc::new(key_type)));
        }
        let tuple_type = find_tuple_type(checker, vec![key_type, value_type]);
        return intern_composite(checker, Type::TArray(Arc::new(tuple_type)));
    }

    Type::TVoid
}

/// Checks a call into `std/map`
///
/// # Panics
///
/// Panics if `kind` is not a `std/map` builtin check
pub(crate) fn check_map_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    kind: &str,
) -> Type {
    match kind {
        "checkMapSize" => check_map_size(checker, walker, arena, pos, arguments, name),
        "checkMapUpdate" => check_map_update(checker, walker, arena, pos, arguments, name),
        "checkMapRemove" => check_map_remove(checker, walker, arena, pos, arguments, name),
        "checkMapIter" => check_map_iter(checker, walker, arena, pos, arguments, name),
        _ => panic!("checkStdCall: no port of the check {kind} ({name})"),
    }
}
