//! Void type parameter binding checks for async and thread handles (`check/asyncvoid.nra`)

use nox_syntax::ast::{NodeId, Pos};

use crate::check::check::{Checker, find_body_slot, report_error};
use crate::collections::Map;
use crate::types::Type;

fn holds_void_value(checker: &Checker, ty: &Type, parameter: i32) -> bool {
    match ty {
        Type::TParam(found) => *found == parameter,
        Type::TAsync(value) => {
            if matches!(**value, Type::TParam(_)) {
                return false;
            }
            holds_void_value(checker, value, parameter)
        }
        Type::TFunc(func) => {
            for function_parameter in &func.parameters {
                if !matches!(function_parameter, Type::TParam(_))
                    && holds_void_value(checker, function_parameter, parameter)
                {
                    return true;
                }
            }
            holds_void_value(checker, &func.result, parameter)
        }
        Type::TArray(element) | Type::TBox(element) | Type::TPtr(element) => {
            holds_void_value(checker, element, parameter)
        }
        Type::TFixedArray(pair) => holds_void_value(checker, &pair.0, parameter),
        Type::TAsyncGenerator(gen_ty) => holds_void_value(checker, &gen_ty.element, parameter),
        Type::TMap(pair) => {
            holds_void_value(checker, &pair.0, parameter)
                || holds_void_value(checker, &pair.1, parameter)
        }
        Type::TGenerator(gen_ty) => {
            holds_void_value(checker, &gen_ty.element, parameter)
                || holds_void_value(checker, &gen_ty.input, parameter)
        }
        Type::TStruct(index) => {
            if is_thread_type(checker, ty) {
                return false;
            }
            any_holds_void_value(checker, &checker.structs[*index].arguments, parameter)
        }
        Type::TEnum(index) => {
            any_holds_void_value(checker, &checker.enums[*index].arguments, parameter)
        }
        _ => false,
    }
}

fn names_handle(checker: &Checker, ty: &Type, parameter: i32) -> bool {
    match ty {
        Type::TAsync(value) => {
            if let Type::TParam(found) = **value {
                return found == parameter;
            }
            names_handle(checker, value, parameter)
        }
        Type::TFunc(func) => {
            any_names_handle(checker, &func.parameters, parameter)
                || names_handle(checker, &func.result, parameter)
        }
        Type::TArray(element) | Type::TBox(element) | Type::TPtr(element) => {
            names_handle(checker, element, parameter)
        }
        Type::TMap(pair) => {
            names_handle(checker, &pair.0, parameter) || names_handle(checker, &pair.1, parameter)
        }
        Type::TStruct(index) => {
            any_names_handle(checker, &checker.structs[*index].arguments, parameter)
        }
        Type::TEnum(index) => {
            any_names_handle(checker, &checker.enums[*index].arguments, parameter)
        }
        _ => false,
    }
}

fn any_names_handle(checker: &Checker, types: &[Type], parameter: i32) -> bool {
    types.iter().any(|ty| names_handle(checker, ty, parameter))
}

fn any_holds_void_value(checker: &Checker, types: &[Type], parameter: i32) -> bool {
    types
        .iter()
        .any(|ty| holds_void_value(checker, ty, parameter))
}

/// Reports `E1150` when a generic call binds a type parameter used outside `Async<T>` to `void`
pub fn check_void_bindings(
    checker: &mut Checker,
    pos: Pos,
    function_name: &str,
    type_parameters: &[i32],
    type_arguments: &[Type],
    signature: &[Type],
) -> bool {
    for (index, &parameter) in type_parameters.iter().enumerate() {
        // Only a parameter named by a handle can infer void; other void bindings come from prior errors
        if type_arguments[index] == Type::TVoid
            && any_names_handle(checker, signature, parameter)
            && any_holds_void_value(checker, signature, parameter)
        {
            let name = &checker.parameters[parameter].name;
            let message = format!(
                "{function_name} cannot take an Async<void>: type parameter {name} would be void outside Async<{name}>, and a task with no value gives none"
            );
            report_error(checker, pos, "E1150", &message);
            return false;
        }
    }
    true
}

/// Returns whether `node_id` had type parameter `TParam` in the uninstantiated generic body
#[must_use]
pub fn is_void_parameter_value(checker: &Checker, node_id: NodeId) -> bool {
    let current = &checker.bodies[checker.body];
    if current.type_arguments.is_empty() {
        return false;
    }
    for body in &checker.bodies {
        if body.first == current.first
            && body.kind == current.kind
            && body.type_arguments.is_empty()
        {
            let slot = find_body_slot(body, node_id);
            if slot >= 0 {
                return matches!(body.types.get(slot), Some(Some(Type::TParam(_))));
            }
            return false;
        }
    }
    false
}

fn is_thread_type(checker: &Checker, ty: &Type) -> bool {
    matches!(
        ty,
        Type::TStruct(index)
            if checker.structs[*index].module == "std/thread"
                && checker.structs[*index].name == "Thread"
    )
}

/// Allows `std/thread` functions and `Thread<T>` values to infer `TVoid` for `T`
pub fn bind_thread_void(
    checker: &Checker,
    module: &str,
    declared: &Type,
    actual: &Type,
    bindings: &mut Map<i32, Type>,
) {
    if module != "std/thread" {
        return;
    }
    if let Type::TFunc(declared_func) = declared
        && let Type::TParam(parameter) = declared_func.result
    {
        if let Type::TFunc(actual_func) = actual
            && actual_func.result == Type::TVoid
        {
            bindings.entry(parameter).or_insert(Type::TVoid);
        }
        return;
    }
    if is_thread_type(checker, declared)
        && is_thread_type(checker, actual)
        && let (Type::TStruct(declared_index), Type::TStruct(actual_index)) = (declared, actual)
    {
        let declared_arguments = &checker.structs[*declared_index].arguments;
        let actual_arguments = &checker.structs[*actual_index].arguments;
        if let ([Type::TParam(parameter)], [Type::TVoid]) =
            (declared_arguments.as_slice(), actual_arguments.as_slice())
        {
            bindings.entry(*parameter).or_insert(Type::TVoid);
        }
    }
}

/// Returns whether the current body is a generic instantiation containing a `void` type argument
#[must_use]
pub fn is_void_instance(checker: &Checker) -> bool {
    checker
        .bodies
        .get(checker.body)
        .is_some_and(|body| body.type_arguments.contains(&Type::TVoid))
}
