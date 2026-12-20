//! Generic templates: type parameters, unification, and polymorphic-recursion checks
//! (`check/generics.nra`)

use smol_str::SmolStr;

use crate::check::check::{Checker, contains_type_parameter, report_error, type_string};
use crate::collections::{Map, Set};
use crate::types::{ParamInfo, Type};

pub(crate) fn make_parameters(checker: &mut Checker, names: &[SmolStr]) -> Vec<i32> {
    let mut out = Vec::with_capacity(names.len());
    for name in names {
        let index = checker.parameters.push(ParamInfo {
            name: name.clone(),
            is_constant: false,
        });
        out.push(index);
    }
    out
}

#[must_use]
pub(crate) fn make_env(checker: &Checker, parameters: &[i32]) -> Map<SmolStr, Type> {
    let mut environment = Map::default();
    for &param in parameters {
        environment.insert(checker.parameters[param].name.clone(), Type::TParam(param));
    }
    environment
}

#[must_use]
pub(crate) fn env_with(
    checker: &Checker,
    parameters: &[i32],
    arguments: &[Type],
) -> Map<SmolStr, Type> {
    let mut environment = Map::default();
    for (index, &param) in parameters.iter().enumerate() {
        environment.insert(
            checker.parameters[param].name.clone(),
            arguments[index].clone(),
        );
    }
    environment
}

pub(crate) fn unify(
    checker: &Checker,
    pattern: &Type,
    actual: &Type,
    bindings: &mut Map<i32, Type>,
) {
    match pattern {
        Type::TParam(param) => {
            if !bindings.contains_key(param) && *actual != Type::TVoid {
                bindings.insert(*param, actual.clone());
            }
        }
        Type::TArray(pattern_element) => {
            if let Type::TArray(actual_element) = actual {
                unify(checker, pattern_element, actual_element, bindings);
            }
        }
        Type::TBox(pattern_element) => {
            if let Type::TBox(actual_element) = actual {
                unify(checker, pattern_element, actual_element, bindings);
            }
        }
        Type::TPtr(pattern_element) => {
            if let Type::TPtr(actual_element) = actual {
                unify(checker, pattern_element, actual_element, bindings);
            }
        }
        Type::TFixedArray(pattern_pair) => {
            if let Type::TFixedArray(actual_pair) = actual {
                unify(checker, &pattern_pair.0, &actual_pair.0, bindings);
                unify(checker, &pattern_pair.1, &actual_pair.1, bindings);
            }
        }
        Type::TGenerator(pattern_gen) => {
            if let Type::TGenerator(actual_gen) = actual {
                unify(checker, &pattern_gen.element, &actual_gen.element, bindings);
                unify(checker, &pattern_gen.input, &actual_gen.input, bindings);
            }
        }
        Type::TAsyncGenerator(pattern_gen) => {
            if let Type::TAsyncGenerator(actual_gen) = actual {
                unify(checker, &pattern_gen.element, &actual_gen.element, bindings);
            }
        }
        Type::TAsync(pattern_value) => {
            if let Type::TAsync(actual_value) = actual {
                // A task with no value binds its parameter to void (`Async<void>`)
                if let Type::TParam(value_param) = pattern_value.as_ref()
                    && !bindings.contains_key(value_param)
                    && **actual_value == Type::TVoid
                {
                    bindings.insert(*value_param, Type::TVoid);
                }
                unify(checker, pattern_value, actual_value, bindings);
            }
        }
        Type::TMap(pattern_pair) => {
            if let Type::TMap(actual_pair) = actual {
                unify(checker, &pattern_pair.0, &actual_pair.0, bindings);
                unify(checker, &pattern_pair.1, &actual_pair.1, bindings);
            }
        }
        Type::TFunc(pattern_func) => {
            if let Type::TFunc(actual_func) = actual
                && actual_func.parameters.len() == pattern_func.parameters.len()
            {
                unify_all(
                    checker,
                    &pattern_func.parameters,
                    &actual_func.parameters,
                    bindings,
                );
                unify(checker, &pattern_func.result, &actual_func.result, bindings);
            }
        }
        Type::TStruct(pattern_index) => {
            if let Type::TStruct(actual_index) = actual {
                let pattern_info = &checker.structs[*pattern_index];
                let actual_info = &checker.structs[*actual_index];
                if actual_info.name == pattern_info.name
                    && actual_info.module == pattern_info.module
                    && actual_info.arguments.len() == pattern_info.arguments.len()
                {
                    unify_all(
                        checker,
                        &pattern_info.arguments,
                        &actual_info.arguments,
                        bindings,
                    );
                }
            }
        }
        Type::TEnum(pattern_index) => {
            if let Type::TEnum(actual_index) = actual {
                let pattern_info = &checker.enums[*pattern_index];
                let actual_info = &checker.enums[*actual_index];
                if actual_info.name == pattern_info.name
                    && actual_info.module == pattern_info.module
                    && actual_info.arguments.len() == pattern_info.arguments.len()
                {
                    unify_all(
                        checker,
                        &pattern_info.arguments,
                        &actual_info.arguments,
                        bindings,
                    );
                }
            }
        }
        _ => {}
    }
}

fn unify_all(
    checker: &Checker,
    patterns: &[Type],
    actuals: &[Type],
    bindings: &mut Map<i32, Type>,
) {
    for (pattern, actual) in patterns.iter().zip(actuals.iter()) {
        unify(checker, pattern, actual, bindings);
    }
}

struct GenericEdge {
    target: i32,
    instance: Type,
    grow: bool,
}

fn template_edges(checker: &Checker, ty: &Type, out: &mut Vec<GenericEdge>) {
    match ty {
        Type::TArray(element)
        | Type::TBox(element)
        | Type::TPtr(element)
        | Type::TAsync(element) => {
            template_edges(checker, element, out);
        }
        Type::TFixedArray(pair) => template_edges(checker, &pair.0, out),
        Type::TAsyncGenerator(gen_ty) => template_edges(checker, &gen_ty.element, out),
        Type::TGenerator(gen_ty) => {
            template_edges(checker, &gen_ty.element, out);
            template_edges(checker, &gen_ty.input, out);
        }
        Type::TMap(pair) => {
            template_edges(checker, &pair.0, out);
            template_edges(checker, &pair.1, out);
        }
        Type::TFunc(func) => {
            for parameter in &func.parameters {
                template_edges(checker, parameter, out);
            }
            template_edges(checker, &func.result, out);
        }
        Type::TStruct(index) => {
            let struct_info = &checker.structs[*index];
            if !struct_info.arguments.is_empty() {
                if !struct_info.tuple {
                    out.push(GenericEdge {
                        target: struct_info.generic,
                        instance: ty.clone(),
                        grow: grows_args(checker, &struct_info.arguments),
                    });
                }
                for argument in &struct_info.arguments {
                    template_edges(checker, argument, out);
                }
            }
        }
        Type::TEnum(index) => {
            let enum_info = &checker.enums[*index];
            if !enum_info.arguments.is_empty() {
                out.push(GenericEdge {
                    target: enum_info.generic,
                    instance: ty.clone(),
                    grow: grows_args(checker, &enum_info.arguments),
                });
                for argument in &enum_info.arguments {
                    template_edges(checker, argument, out);
                }
            }
        }
        _ => {}
    }
}

#[must_use]
pub(crate) fn type_depth(checker: &Checker, ty: &Type) -> i32 {
    match ty {
        Type::TArray(element)
        | Type::TBox(element)
        | Type::TPtr(element)
        | Type::TAsync(element) => 1 + type_depth(checker, element),
        Type::TFixedArray(pair) => 1 + type_depth(checker, &pair.0),
        Type::TAsyncGenerator(gen_ty) => 1 + type_depth(checker, &gen_ty.element),
        Type::TMap(pair) => 1 + type_depth(checker, &pair.0).max(type_depth(checker, &pair.1)),
        Type::TFunc(func) => {
            1 + max_depth(checker, &func.parameters).max(type_depth(checker, &func.result))
        }
        Type::TGenerator(gen_ty) => {
            1 + type_depth(checker, &gen_ty.element).max(type_depth(checker, &gen_ty.input))
        }
        Type::TStruct(index) => 1 + max_depth(checker, &checker.structs[*index].arguments),
        Type::TEnum(index) => 1 + max_depth(checker, &checker.enums[*index].arguments),
        _ => 0,
    }
}

#[must_use]
pub(crate) fn max_depth(checker: &Checker, types: &[Type]) -> i32 {
    types
        .iter()
        .map(|ty| type_depth(checker, ty))
        .fold(0, i32::max)
}

fn grows_args(checker: &Checker, arguments: &[Type]) -> bool {
    arguments.iter().any(|argument| {
        !matches!(argument, Type::TParam(_)) && contains_type_parameter(checker, argument)
    })
}

fn generic_edges(checker: &Checker, generic: i32) -> Vec<GenericEdge> {
    let mut out = Vec::new();
    let info = &checker.generics[generic];
    for field in &info.fields {
        template_edges(checker, &field.ty, &mut out);
    }
    for variant in &info.variants {
        for field in &variant.fields {
            template_edges(checker, &field.ty, &mut out);
        }
    }
    out
}

pub(crate) fn check_poly_recursion(checker: &mut Checker, generic: i32) {
    let mut seen = Set::default();
    let Some(culprit_type) = walk_edges(checker, generic, generic, false, None, &mut seen) else {
        return;
    };
    let pos = checker.generics[generic].pos;
    let name = checker.generics[generic].name.clone();
    let culprit = type_string(checker, &culprit_type);
    report_error(
        checker,
        pos,
        "E0108",
        &format!(
            "generic type {name} contains {culprit}, so each instance needs a larger one without end; every instance needs its own C type, so polymorphic recursion is not supported (use the same type arguments, or an enum or Box)"
        ),
    );
    checker.generics[generic].fields.clear();
    for variant in &mut checker.generics[generic].variants {
        variant.fields.clear();
    }
}

fn walk_edges(
    checker: &Checker,
    generic: i32,
    start: i32,
    grew: bool,
    via: Option<&Type>,
    seen: &mut Set<String>,
) -> Option<Type> {
    for edge in generic_edges(checker, start) {
        if edge.target < 0 {
            continue;
        }
        let now_grew = grew || edge.grow;
        let grown_via = if edge.grow && via.is_none() {
            Some(&edge.instance)
        } else {
            via
        };
        if edge.target == generic && now_grew {
            return grown_via.cloned();
        }
        let key = format!("{}|{now_grew}", edge.target);
        if !seen.insert(key) {
            continue;
        }
        if let Some(found) = walk_edges(checker, generic, edge.target, now_grew, grown_via, seen) {
            return Some(found);
        }
    }
    None
}
