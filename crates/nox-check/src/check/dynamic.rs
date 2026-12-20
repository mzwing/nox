//! `Dynamic<Trait>` checks (`check/dynamic.nra`)

use crate::check::check::{Checker, lookup_generic, lookup_type, report_error_in};
use crate::types::Type;

pub(crate) fn flush_dynamic_traits(checker: &mut Checker) {
    let written = std::mem::take(&mut checker.dynamic_traits);
    for dynamic_use in written {
        let problem = find_trait_problem(checker, dynamic_use.trait_index);
        if !problem.is_empty() {
            report_error_in(
                checker,
                &dynamic_use.file,
                dynamic_use.pos,
                "E1023",
                &problem,
            );
        }
    }
}

fn find_trait_problem(checker: &Checker, trait_index: i32) -> String {
    let info = &checker.traits[trait_index];
    let self_param = info.self_parameter;
    let self_type = Type::TParam(self_param);
    for trait_function in &info.functions {
        if trait_function.parameters.first() != Some(&self_type) {
            return format!(
                "Dynamic<{}> needs Self as the first parameter of every function of {}, and {}.{} does not take it first",
                info.name, info.name, info.name, trait_function.name
            );
        }
        let mut elsewhere = contains_self_param(checker, &trait_function.result, self_param);
        for parameter in trait_function.parameters.iter().skip(1) {
            if contains_self_param(checker, parameter, self_param) {
                elsewhere = true;
            }
        }
        if elsewhere {
            return format!(
                "Dynamic<{}> needs Self only as the first parameter of every function of {}, and {}.{} names it elsewhere",
                info.name, info.name, info.name, trait_function.name
            );
        }
    }
    String::new()
}

fn contains_self_param(checker: &Checker, ty: &Type, self_param: i32) -> bool {
    match ty {
        Type::TParam(param) => *param == self_param,
        Type::TArray(element)
        | Type::TBox(element)
        | Type::TPtr(element)
        | Type::TAsync(element) => contains_self_param(checker, element, self_param),
        Type::TFixedArray(pair) | Type::TMap(pair) => {
            contains_self_param(checker, &pair.0, self_param)
                || contains_self_param(checker, &pair.1, self_param)
        }
        Type::TGenerator(gen_ty) => {
            contains_self_param(checker, &gen_ty.element, self_param)
                || contains_self_param(checker, &gen_ty.input, self_param)
        }
        Type::TAsyncGenerator(gen_ty) => contains_self_param(checker, &gen_ty.element, self_param),
        Type::TFunc(func) => {
            func.parameters
                .iter()
                .any(|parameter| contains_self_param(checker, parameter, self_param))
                || contains_self_param(checker, &func.result, self_param)
        }
        Type::TStruct(index) => checker.structs[*index]
            .arguments
            .iter()
            .any(|arg| contains_self_param(checker, arg, self_param)),
        Type::TEnum(index) => checker.enums[*index]
            .arguments
            .iter()
            .any(|arg| contains_self_param(checker, arg, self_param)),
        _ => false,
    }
}

#[must_use]
pub(crate) fn is_dynamic_name(checker: &Checker, name: &str) -> bool {
    name == "Dynamic"
        && lookup_type(checker, name).is_none()
        && lookup_generic(checker, name).is_none()
        && !checker.scopes[checker.current].aliases.contains_key(name)
}

#[must_use]
pub(crate) fn is_self_mutable(checker: &Checker, trait_index: i32, func_index: usize) -> bool {
    checker.traits[trait_index].functions[func_index]
        .declaration
        .parameters
        .first()
        .is_some_and(|parameter| parameter.is_mutable)
}
