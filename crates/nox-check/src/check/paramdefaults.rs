//! Parameter defaults checking and argument filling (`check/paramdefaults.nra`)

use std::sync::Arc;

use nox_syntax::arena::AstArena;
use nox_syntax::ast::{Arg, Decl, File, FuncDecl, NodeId, Param};
use nox_syntax::parser::quote_go;

use crate::check::check::{
    BodyRoot, Checker, Walker, enter, find_body, finish_body, get_expression_pos,
    is_constant_value, key_body, report_error, start_body,
};
use crate::check::generics::make_env;
use crate::types::Type;

#[must_use]
pub(crate) fn has_defaults(parameters: &[Param]) -> bool {
    parameters
        .iter()
        .any(|parameter| parameter.default.is_some())
}

#[must_use]
pub(crate) fn count_required(parameters: &[Param]) -> usize {
    parameters
        .iter()
        .filter(|parameter| parameter.default.is_none())
        .count()
}

#[must_use]
pub(crate) fn leaves_out_defaults(parameters: &[Param], arguments: &[Arg]) -> bool {
    arguments.len() < parameters.len() && has_defaults(parameters)
}

#[must_use]
pub(crate) fn find_written_indexes(parameters: &[Param], arguments: &[Arg]) -> Vec<i32> {
    let mut written = vec![-1; parameters.len()];
    for (index, argument) in arguments.iter().enumerate() {
        let parameter = argument.name.as_ref().map_or_else(
            || i32::try_from(index).unwrap_or(-1),
            |argument_name| find_parameter(parameters, argument_name),
        );
        if parameter >= 0
            && let Ok(param_slot) = usize::try_from(parameter)
            && param_slot < parameters.len()
        {
            written[param_slot] = i32::try_from(index).unwrap_or(-1);
        }
    }
    written
}

fn find_parameter(parameters: &[Param], name: &str) -> i32 {
    for (index, parameter) in parameters.iter().enumerate() {
        if parameter.name == name {
            return i32::try_from(index).unwrap_or(-1);
        }
    }
    -1
}

#[must_use]
pub(crate) fn find_passed_parameters(parameters: &[Param], arguments: &[Arg]) -> Vec<Param> {
    if !leaves_out_defaults(parameters, arguments) {
        return parameters.to_vec();
    }
    let written = find_written_indexes(parameters, arguments);
    let mut passed = Vec::new();
    for (index, parameter) in parameters.iter().enumerate() {
        if written[index] >= 0 {
            passed.push(parameter.clone());
        }
    }
    passed
}

#[must_use]
pub(crate) fn fill_arguments(
    arena: &AstArena,
    parameters: &[Param],
    arguments: &[Arg],
) -> Vec<Arg> {
    let written = find_written_indexes(parameters, arguments);
    let mut filled = Vec::with_capacity(parameters.len());
    for (index, parameter) in parameters.iter().enumerate() {
        if let Ok(written_slot) = usize::try_from(written[index]) {
            filled.push(arguments[written_slot].clone());
        } else if let Some(value) = parameter.default {
            filled.push(Arg {
                pos: get_expression_pos(arena, value),
                name: None,
                is_mutable: false,
                value,
            });
        }
    }
    filled
}

#[must_use]
pub(crate) fn find_filled_parameters(parameters: &[Param], arguments: &[Arg]) -> Vec<usize> {
    if !leaves_out_defaults(parameters, arguments) {
        return Vec::new();
    }
    let written = find_written_indexes(parameters, arguments);
    written
        .iter()
        .enumerate()
        .filter_map(|(index, &slot)| (slot < 0).then_some(index))
        .collect()
}

#[must_use]
pub(crate) fn find_call_default_body(
    checker: &Checker,
    caller_body: i32,
    call_id: NodeId,
    parameter: usize,
) -> i32 {
    find_body(
        checker,
        &format!("paramdefault|{caller_body}|{call_id}|{parameter}"),
    )
}

pub(crate) fn check_declaration_defaults(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    file: &File,
) {
    let arena = &file.arena;
    for declaration in file.declarations.iter() {
        match declaration {
            Decl::Func(func_decl) => check_function_defaults(checker, walker, func_decl),
            Decl::Trait(trait_decl) => {
                for member in &trait_decl.functions {
                    report_placed_defaults(
                        checker,
                        arena,
                        member,
                        "E1214",
                        "a trait function cannot have parameter defaults",
                    );
                }
            }
            Decl::Impl(impl_decl) => {
                for member in &impl_decl.functions {
                    report_placed_defaults(
                        checker,
                        arena,
                        member,
                        "E1214",
                        "a trait function cannot have parameter defaults",
                    );
                }
            }
            _ => {}
        }
    }
}

fn report_placed_defaults(
    checker: &mut Checker,
    arena: &AstArena,
    func_decl: &FuncDecl,
    code: &str,
    message: &str,
) {
    for parameter in &func_decl.parameters {
        if let Some(value) = parameter.default {
            report_error(checker, get_expression_pos(arena, value), code, message);
        }
    }
}

fn check_function_defaults(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    func_decl: &FuncDecl,
) {
    if !has_defaults(&func_decl.parameters) {
        return;
    }
    let arena = Arc::clone(&checker.scopes[checker.current].arena);
    if func_decl.extern_block.is_some() {
        report_placed_defaults(
            checker,
            &arena,
            func_decl,
            "E1215",
            "a function of an extern block cannot have parameter defaults",
        );
        return;
    }
    let mut first = String::new();
    for parameter in &func_decl.parameters {
        if let Some(value) = parameter.default {
            if first.is_empty() {
                first = parameter.name.to_string();
            }
            if parameter.is_mutable {
                report_error(
                    checker,
                    get_expression_pos(&arena, value),
                    "E1211",
                    "a mutable parameter cannot have a default",
                );
            }
        } else if !first.is_empty() {
            report_error(
                checker,
                parameter.pos,
                "E1210",
                &format!(
                    "a parameter without a default cannot follow one with a default; give {} a default or move it before {}",
                    quote_go(&parameter.name),
                    quote_go(&first)
                ),
            );
        }
    }
    let func_index = find_function_index(checker, func_decl);
    if func_index < 0 {
        return;
    }
    let environment = make_env(checker, &checker.functions[func_index].type_parameters);
    for (index, parameter) in func_decl.parameters.iter().enumerate() {
        if parameter.is_mutable {
            continue;
        }
        if let Some(value) = parameter.default {
            let before = checker.errors.len();
            let saved = start_body(
                checker,
                "default",
                &format!("{}.{}", func_decl.name, parameter.name),
                Vec::new(),
                BodyRoot::RootExpr(Arc::clone(&arena), value),
                Type::TVoid,
                environment.clone(),
            );
            let want = checker.param_types[parameter.id].clone();
            let found = walker.check_expression(checker, &arena, value, Some(&want));
            walker.expect_type(
                checker,
                get_expression_pos(&arena, value),
                Some(&want),
                &found,
            );
            if !is_constant_value(checker, &arena, value) {
                report_error(
                    checker,
                    get_expression_pos(&arena, value),
                    "E1212",
                    "a parameter default must be a constant",
                );
            }
            if checker.errors.len() == before {
                key_body(checker, &format!("paramdefault|func|{func_index}|{index}"));
            }
            finish_body(checker, saved);
        }
    }
}

fn find_function_index(checker: &Checker, func_decl: &FuncDecl) -> i32 {
    let scope = checker.current;
    if let Some(&index) = checker.scopes[scope].functions.get(&func_decl.name)
        && checker.functions[index].declaration.pos == func_decl.pos
        && checker.functions[index].scope == scope
    {
        return index;
    }
    for (index, info) in checker.functions.iter().enumerate() {
        if info.scope == scope && info.declaration.pos == func_decl.pos {
            return i32::try_from(index).unwrap_or(-1);
        }
    }
    -1
}

pub(crate) fn check_filled_defaults(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    node_id: NodeId,
    func_index: i32,
    arguments: &[Arg],
) {
    if arguments.len() >= checker.functions[func_index].declaration.parameters.len() {
        return;
    }
    let info = checker.functions[func_index].clone();
    let parameters = &info.declaration.parameters;
    let filled = find_filled_parameters(parameters, arguments);
    if filled.is_empty() {
        return;
    }
    let caller_body = checker.body;
    let (parameter_types, environment) = if caller_body >= 0
        && let Some(&instance) = checker.bodies[caller_body].instance_refs.get(&node_id)
    {
        (
            checker.instance_list[instance].parameters.clone(),
            checker.instance_list[instance].environment.clone(),
        )
    } else {
        (
            parameters
                .iter()
                .map(|parameter| checker.param_types[parameter.id].clone())
                .collect(),
            make_env(checker, &info.type_parameters),
        )
    };
    let saved_scope = enter(checker, info.scope);
    let arena = Arc::clone(&checker.scopes[info.scope].arena);
    for index in filled {
        let declared = format!("paramdefault|func|{func_index}|{index}");
        if find_body(checker, &declared) < 0 {
            continue;
        }
        if let Some(value) = parameters[index].default {
            let saved = start_body(
                checker,
                "default",
                &format!("{}.{}", info.name, parameters[index].name),
                Vec::new(),
                BodyRoot::RootExpr(Arc::clone(&arena), value),
                Type::TVoid,
                environment.clone(),
            );
            key_body(
                checker,
                &format!("paramdefault|{caller_body}|{node_id}|{index}"),
            );
            let want = parameter_types[index].clone();
            let found = walker.check_expression(checker, &arena, value, Some(&want));
            walker.expect_type(
                checker,
                get_expression_pos(&arena, value),
                Some(&want),
                &found,
            );
            finish_body(checker, saved);
        }
    }
    enter(checker, saved_scope);
}
