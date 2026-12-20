//! Trait constraints on struct and enum type parameters (`check/typebounds.nra`)

use std::fmt::Write as _;

use nox_syntax::ast::{Decl, File, TypeExpr};
use nox_syntax::parser::quote_go;
use smol_str::SmolStr;

use crate::check::check::{Checker, lookup_trait, report_error, report_error_in, type_string};
use crate::check::traits::type_implements;
use crate::collections::Set;
use crate::types::Type;

pub(crate) fn declare_module_bounds(checker: &mut Checker, file: &File) {
    let scope = checker.current;
    for declaration in file.declarations.iter() {
        match declaration {
            Decl::Struct(struct_decl) => {
                if let Some(&generic) = checker.scopes[scope].generics.get(&struct_decl.name)
                    && checker.generics[generic].pos == struct_decl.pos
                {
                    declare_bounds(
                        checker,
                        generic,
                        &struct_decl.type_parameters,
                        &struct_decl.bounds,
                    );
                }
            }
            Decl::Enum(enum_decl) => {
                if let Some(&generic) = checker.scopes[scope].generics.get(&enum_decl.name)
                    && checker.generics[generic].pos == enum_decl.pos
                {
                    declare_bounds(
                        checker,
                        generic,
                        &enum_decl.type_parameters,
                        &enum_decl.bounds,
                    );
                }
            }
            _ => {}
        }
    }
}

fn declare_bounds(
    checker: &mut Checker,
    generic: i32,
    names: &[SmolStr],
    bounds: &[Vec<TypeExpr>],
) {
    let parameters = checker.generics[generic].parameters.clone();
    for (i, parameter_bounds) in bounds.iter().enumerate() {
        if i >= parameters.len() || i >= names.len() {
            continue;
        }
        let mut traits = Vec::new();
        let mut seen: Set<i32> = Set::default();
        for type_expr in parameter_bounds {
            let trait_index = lookup_trait(checker, &type_expr.name);
            if trait_index < 0 {
                report_error(
                    checker,
                    type_expr.pos,
                    "E0505",
                    &format!("unknown trait {}", quote_go(&type_expr.name)),
                );
                continue;
            }
            if !seen.insert(trait_index) {
                let message = format!(
                    "{} is listed twice in the constraint of {}",
                    checker.traits[trait_index].name, names[i]
                );
                report_error(checker, type_expr.pos, "E0506", &message);
                continue;
            }
            traits.push(trait_index);
        }
        if !traits.is_empty() {
            checker.bounds.insert(parameters[i], traits);
        }
    }
}

pub(crate) fn flush_type_bounds(checker: &mut Checker) {
    let checks = std::mem::take(&mut checker.type_bounds);
    for check in checks {
        let owner = checker.generics[check.generic].name.clone();
        let parameters = checker.generics[check.generic].parameters.clone();
        for (i, &parameter) in parameters.iter().enumerate() {
            let Some(argument) = check.arguments.get(i) else {
                continue;
            };
            if *argument == Type::TVoid {
                continue;
            }
            let parameter_name = checker.parameters[parameter].name.clone();
            let bounds = find_bounds(checker, parameter);
            for trait_index in bounds {
                if type_implements(checker, argument, trait_index) {
                    continue;
                }
                let trait_name = checker.traits[trait_index].name.clone();
                let mut message = format!(
                    "{} does not implement {trait_name}, which {owner} needs for type parameter {parameter_name}",
                    type_string(checker, argument)
                );
                if let Type::TParam(argument_parameter) = argument {
                    let argument_name = &checker.parameters[*argument_parameter].name;
                    let _ = write!(message, "; declare it as <{argument_name}: {trait_name}>");
                }
                report_error_in(checker, &check.file, check.pos, "E1020", &message);
            }
        }
    }
}

pub(crate) fn type_bounds_hold(checker: &mut Checker, generic: i32, arguments: &[Type]) -> bool {
    let parameters = checker.generics[generic].parameters.clone();
    for (i, &parameter) in parameters.iter().enumerate() {
        let Some(argument) = arguments.get(i) else {
            return false;
        };
        for trait_index in find_bounds(checker, parameter) {
            if !type_implements(checker, argument, trait_index) {
                return false;
            }
        }
    }
    true
}

fn find_bounds(checker: &Checker, parameter: i32) -> Vec<i32> {
    checker.bounds.get(&parameter).cloned().unwrap_or_default()
}
