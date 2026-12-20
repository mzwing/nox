//! Implement blocks on generic structs and enums (`check/genericimpl.nra`)

use std::sync::Arc;

use nox_syntax::ast::{FuncDecl, ImplDecl, Pos};
use smol_str::SmolStr;

use crate::check::check::{Checker, FuncInfo, report_error};
use crate::check::generics::make_env;
use crate::collections::Map;
use crate::types::Type;

const MEMBER_INFIX: &str = "_implement_";

/// Validates that an `implement` head applies the generic parameters in declared order
pub fn check_implement_head(
    checker: &mut Checker,
    impl_decl: &ImplDecl,
    trait_name: &str,
    written_type: &str,
    generic: i32,
) -> bool {
    let type_expr = &impl_decl.ty;
    let names: Vec<SmolStr> = checker.generics[generic]
        .parameters
        .iter()
        .map(|&parameter| checker.parameters[parameter].name.clone())
        .collect();
    let mut matches = type_expr.arguments.len() == names.len() && !type_expr.is_tuple;
    if matches {
        for (argument, name) in type_expr.arguments.iter().zip(names.iter()) {
            if argument.name != *name
                || !argument.arguments.is_empty()
                || argument.is_func
                || argument.is_tuple
            {
                matches = false;
            }
        }
    }
    if !matches {
        let wanted_args: Vec<&str> = names.iter().map(SmolStr::as_str).collect();
        let wanted = format!(
            "{}<{}>",
            checker.generics[generic].name,
            wanted_args.join(", ")
        );
        report_error(
            checker,
            type_expr.pos,
            "E1021",
            &format!(
                "`implement {trait_name} for {written_type}` must name the type as {wanted}, with the type parameters of its declaration in order"
            ),
        );
    }
    matches
}

/// Builds a type-parameter substitution map binding `Self` to `self_type`
#[must_use]
pub fn create_implement_environment(
    checker: &Checker,
    parameters: &[i32],
    self_type: Type,
) -> Map<SmolStr, Type> {
    let mut environment = make_env(checker, parameters);
    environment.insert(SmolStr::new_static("Self"), self_type);
    environment
}

/// Registers a trait method declared inside an `implement` block under a unique digit-prefixed name
pub fn register_implement_member(
    checker: &mut Checker,
    block: i32,
    func_decl: &Arc<FuncDecl>,
    parameters: &[i32],
    result: Type,
    self_type: Type,
) {
    // Starts with the block index: no Narra name starts with a digit, so it is unique in C
    let scope = checker.current;
    let module = checker.scopes[scope].path.clone();
    checker.functions.push(FuncInfo {
        name: SmolStr::new(format!("{block}{MEMBER_INFIX}{}", func_decl.name)),
        module,
        scope,
        declaration: Arc::clone(func_decl),
        type_parameters: parameters.to_vec(),
        result,
        self_type: Some(self_type),
    });
}

/// Formats an `implement` member as `<module>.<type>.<trait>.<method>` for diagnostics
#[must_use]
pub fn describe_implement_member(checker: &Checker, func_index: i32) -> String {
    let info = &checker.functions[func_index];
    for impl_info in &checker.implementations {
        if impl_info.scope != info.scope {
            continue;
        }
        for implementation in &impl_info.functions {
            if implementation.declaration.pos == info.declaration.pos {
                let type_name = match &impl_info.for_type {
                    Type::TStruct(index) => checker.structs[*index].name.as_str(),
                    Type::TEnum(index) => checker.enums[*index].name.as_str(),
                    _ => "",
                };
                return format!(
                    "{}.{type_name}.{}.{}",
                    info.module, checker.traits[impl_info.trait_index].name, implementation.name
                );
            }
        }
    }
    format!("{}.{}", info.module, info.name)
}

/// Finds the function index of an `implement` member at `(scope, pos)`, or `-1` when absent
#[must_use]
pub fn find_implement_member(checker: &Checker, scope: i32, pos: Pos) -> i32 {
    for index in 0..checker.functions.len() {
        let info = &checker.functions[index];
        if info.self_type.is_some() && info.scope == scope && info.declaration.pos == pos {
            return index;
        }
    }
    -1
}
