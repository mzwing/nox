//! Generic function instantiation queuing (`check/instances.nra`)

use crate::check::check::{Checker, FuncInstance, ProgramFunc, enter, report_error};
use crate::check::generics::{env_with, max_depth};
use crate::check::resolve::{resolve_signature, substitute};
use crate::collections::Map;
use crate::types::{Type, type_keys};

const MAX_INSTANCES: i32 = 10_000;
const MAX_TYPE_DEPTH: i32 = 64;

/// Returns the body index of the generic function instance for `(func_index, type_arguments)`, adding it if new
pub fn add_func_instance(checker: &mut Checker, func_index: i32, type_arguments: &[Type]) -> i32 {
    let key = format!("{func_index}|{}", type_keys(type_arguments));
    if let Some(&found) = checker.func_instances.get(&key) {
        return found;
    }

    let info = checker.functions[func_index].clone();
    let saved_scope = enter(checker, info.scope);
    let mut environment = env_with(checker, &info.type_parameters, type_arguments);
    if let Some(open_self) = &info.self_type {
        let mut bindings = Map::default();
        for (i, &param) in info.type_parameters.iter().enumerate() {
            bindings.insert(param, type_arguments[i].clone());
        }
        environment.insert("Self".into(), substitute(checker, open_self, &bindings));
    }
    let saved_env = std::mem::replace(&mut checker.environment, environment.clone());
    let signature = resolve_signature(checker, &info.declaration, func_index, false);
    checker.environment = saved_env;

    let index = checker.instance_list.push(FuncInstance {
        func_index,
        scope: info.scope,
        environment,
        type_arguments: type_arguments.to_vec(),
        parameters: signature.parameters,
        result: signature.result,
    });
    checker.func_instances.insert(key, index);
    if checker.instance_list.len() > MAX_INSTANCES
        || max_depth(checker, type_arguments) > MAX_TYPE_DEPTH
    {
        report_error(
            checker,
            info.declaration.pos,
            "E0310",
            &format!(
                "too many instances of generic functions; {} may recurse with ever larger types",
                info.declaration.name
            ),
        );
    } else {
        checker.pending.push(index);
        checker
            .program_functions
            .push(ProgramFunc::InstanceFunc(index));
    }
    enter(checker, saved_scope);
    index
}
