//! Closure capture tables, non-escaping rules, and function values (`check/funcvalues.nra`)

use std::sync::Arc;

use nox_syntax::arena::{AstArena, ExprId};
use nox_syntax::ast::{Expr, FuncDecl, NodeId, Param, Pos};
use nox_syntax::parser::quote_go;
use smol_str::SmolStr;

use crate::check::body::instances::add_func_instance;
use crate::check::buildconditions::check_target_use;
use crate::check::check::{
    BindingKind, BodyRef, Checker, ClosureInfo, any_type_parameter, find_shared_parameter,
    intern_composite, is_declared_below, report_error, set_ref,
};
pub use crate::check::check::{find_module_function, is_captured_by_arrow};
use crate::check::constgenerics::describe_unknown_parameter;
use crate::check::generics::unify;
use crate::check::resolve::substitute;
use crate::check::threadcheck::check_scope_capture;
use crate::check::traits::check_bounds;
use crate::collections::Map;
use crate::types::{FuncType, Type};

/// Returns the closure entry index for `arrow_id`, allocating one if missing
pub fn find_closure(checker: &mut Checker, arrow_id: NodeId) -> i32 {
    let body = checker.body;
    if let Some(&index) = checker.bodies[body].closure_index.get(&arrow_id) {
        return index;
    }
    let info = ClosureInfo {
        node_id: arrow_id,
        stack: false,
        captures: Vec::new(),
        ref_captures: Vec::new(),
        writes_captured: false,
        is_task: false,
        expects_fresh: false,
        has_hint: false,
        hint_parameters: Vec::new(),
        hint_result: None,
        hint_shared: -1,
    };
    let index = checker.bodies[body].closures.push(info);
    checker.bodies[body].closure_index.insert(arrow_id, index);
    index
}

/// Marks an argument expression as non-escaping when passed to a non-escaping function parameter
pub fn mark_argument(checker: &mut Checker, param: &Param, arena: &AstArena, value: ExprId) {
    if !is_non_escaping(param) {
        return;
    }
    match &arena[value] {
        Expr::Ident { id, .. } => {
            let body = checker.body;
            checker.bodies[body].allowed_id = *id;
        }
        Expr::ArrowExpr { id, .. } => {
            let closure = find_closure(checker, *id);
            let body = checker.body;
            checker.bodies[body].closures[closure].stack = true;
        }
        Expr::AsyncExpr { body: inner, .. } => {
            if let Expr::ArrowExpr { id, .. } = &arena[*inner] {
                let closure = find_closure(checker, *id);
                let body = checker.body;
                checker.bodies[body].closures[closure].stack = true;
            }
        }
        _ => {}
    }
}

/// Returns whether `param` has a function type and is neither `escaping` nor `mutable`
#[must_use]
pub fn is_non_escaping(param: &Param) -> bool {
    param.ty.as_ref().is_some_and(|type_expression| {
        type_expression.is_func && !param.escaping && !param.is_mutable
    })
}

/// Records a read of local `index` and rejects escaping uses of non-escaping parameters
pub fn use_local(checker: &mut Checker, node_id: NodeId, pos: Pos, index: i32) {
    let body = checker.body;
    let local = checker.bodies[body].locals[index].clone();
    if local.no_escape && checker.bodies[body].allowed_id != node_id {
        let quoted = quote_go(&local.name);
        report_error(
            checker,
            pos,
            "E0601",
            &format!(
                "parameter {quoted} cannot escape: it can only be called or passed to a function parameter that is not escaping; declare it as `escaping {}` to store, return or capture it",
                local.name
            ),
        );
        return;
    }

    let Some(innermost) = checker.bodies[body].arrow_depth.checked_sub(1) else {
        return;
    };
    let first = find_outermost_capture(checker, index);
    if first > innermost {
        return;
    }
    if local.no_escape {
        let quoted = quote_go(&local.name);
        report_error(
            checker,
            pos,
            "E0602",
            &format!(
                "a closure cannot capture parameter {quoted} because it is not escaping; declare it as `escaping {}`",
                local.name
            ),
        );
        return;
    }

    // Tasks copy captures at start, so mutable locals cannot be shared with them
    if local.is_mutable {
        for check in first..=innermost {
            let task_closure = checker.bodies[body].arrows[check].closure;
            if checker.bodies[body].closures[task_closure].is_task {
                let kind = if local.param {
                    "a mutable parameter"
                } else if local.binding == BindingKind::Reference {
                    "a loop element changed in place"
                } else {
                    "declared with let"
                };
                let quoted = quote_go(&local.name);
                report_error(
                    checker,
                    pos,
                    "E1110",
                    &format!(
                        "an async arrow or block cannot capture {quoted}, which is {kind}: the task copies its captures when it starts; keep state that changes in a Cell from std/cell"
                    ),
                );
                return;
            }
        }

        for check in first..=innermost {
            let closure = checker.bodies[body].arrows[check].closure;
            if !checker.bodies[body].closures[closure].stack {
                let quoted = quote_go(&local.name);
                if local.param {
                    report_error(
                        checker,
                        pos,
                        "E0613",
                        &format!(
                            "a closure cannot capture mutable parameter {quoted} unless it is passed straight to a function parameter that is not escaping; copy it first with `copy({})`",
                            local.name
                        ),
                    );
                } else if local.binding == BindingKind::Reference {
                    report_error(
                        checker,
                        pos,
                        "E0613",
                        &format!(
                            "a closure cannot capture loop element {quoted}, which is changed in place, unless it is passed straight to a function parameter that is not escaping; copy it first with `copy({})`",
                            local.name
                        ),
                    );
                } else {
                    report_error(
                        checker,
                        pos,
                        "E0612",
                        &format!(
                            "a closure cannot capture {quoted} because it is declared with let, unless it is passed straight to a function parameter that is not escaping; to share state that changes with an escaping closure, keep it in a Cell from std/cell"
                        ),
                    );
                }
                return;
            }
        }
    }

    if checker.threads {
        check_scope_capture(checker, pos, index, first, innermost);
    }
    for level in first..=innermost {
        let closure = checker.bodies[body].arrows[level].closure;
        add_capture(checker, closure, index);
    }
}

fn find_outermost_capture(checker: &Checker, index: i32) -> usize {
    let body = &checker.bodies[checker.body];
    let mut first = body.arrow_depth;
    while first > 0 && !is_declared_below(checker, body.arrows[first - 1].outer_depth, index) {
        first -= 1;
    }
    first
}

/// Marks local `index` as mutated across enclosing closures and checks mutability
pub fn mark_changed_capture(checker: &mut Checker, pos: Pos, index: i32) {
    mark_captured_write(checker, index);
    let body = checker.body;
    let local = checker.bodies[body].locals[index].clone();
    if local.is_mutable {
        return;
    }
    let Some(innermost) = checker.bodies[body].arrow_depth.checked_sub(1) else {
        return;
    };
    let first = find_outermost_capture(checker, index);
    for task_level in first..=innermost {
        let task_closure = checker.bodies[body].arrows[task_level].closure;
        if checker.bodies[body].closures[task_closure].is_task {
            let quoted = quote_go(&local.name);
            report_error(
                checker,
                pos,
                "E1110",
                &format!(
                    "an async arrow or block cannot change captured {quoted}: the task copies its captures when it starts; keep state that changes in a Cell from std/cell"
                ),
            );
            return;
        }
    }
    for level in first..=innermost {
        let closure = checker.bodies[body].arrows[level].closure;
        if !checker.bodies[body].closures[closure].stack {
            let quoted = quote_go(&local.name);
            report_error(
                checker,
                pos,
                "E0951",
                &format!(
                    "a closure cannot change captured {quoted} unless it is passed straight to a function parameter that is not escaping; copy it first with `copy({})`",
                    local.name
                ),
            );
            return;
        }
    }
    for level in first..=innermost {
        let closure = checker.bodies[body].arrows[level].closure;
        if !is_reference_capture(checker, closure, index) {
            checker.bodies[body].closures[closure]
                .ref_captures
                .push(index);
        }
    }
}

/// Records a write to captured local `index` across every active enclosing closure
pub fn mark_captured_write(checker: &mut Checker, index: i32) {
    let body = checker.body;
    let first = find_outermost_capture(checker, index);
    for level in first..checker.bodies[body].arrow_depth {
        let closure = checker.bodies[body].arrows[level].closure;
        checker.bodies[body].closures[closure].writes_captured = true;
    }
}

/// Returns whether `closure` captures local `index` by reference
#[must_use]
pub fn is_reference_capture(checker: &Checker, closure: i32, index: i32) -> bool {
    checker.bodies[checker.body].closures[closure]
        .ref_captures
        .contains(&index)
}

fn add_capture(checker: &mut Checker, closure: i32, local: i32) {
    let captures = &mut checker.bodies[checker.body].closures[closure].captures;
    if !captures.contains(&local) {
        captures.push(local);
    }
}

fn list_declared_effects(declaration: &FuncDecl) -> Vec<SmolStr> {
    declaration
        .effects
        .iter()
        .filter(|name| !declaration.effect_parameters.contains(name))
        .cloned()
        .collect()
}

/// Type-checks a named function referenced as a first-class value
pub fn check_function_value(
    checker: &mut Checker,
    node_id: NodeId,
    pos: Pos,
    func_index: i32,
    want: Option<&Type>,
) -> Type {
    check_target_use(checker, pos, func_index);
    let info = checker.functions[func_index].clone();
    let parameters = &info.declaration.parameters;
    if !info.declaration.requires.is_empty() {
        report_error(
            checker,
            pos,
            "E0986",
            &format!(
                "function {} has a requires condition, so it cannot be used as a value; call it directly",
                info.name
            ),
        );
    }
    for param in parameters {
        if param.is_mutable {
            report_error(
                checker,
                pos,
                "E0605",
                &format!(
                    "function {} has a mutable parameter, so it cannot be used as a value",
                    info.name
                ),
            );
            return Type::TVoid;
        }
    }

    let declared_effects = list_declared_effects(&info.declaration).into_boxed_slice();
    let shared_parameter = find_shared_parameter(&info.declaration);

    if info.type_parameters.is_empty() {
        set_ref(checker, node_id, BodyRef::Function(func_index));
        let plain_types: Vec<Type> = parameters
            .iter()
            .map(|param| checker.param_types[param.id].clone())
            .collect();
        return intern_composite(
            checker,
            Type::TFunc(Arc::new(FuncType {
                parameters: plain_types.into_boxed_slice(),
                result: info.result,
                effects: declared_effects,
                binder: -1,
                shared: shared_parameter,
            })),
        );
    }

    let mut bindings = Map::default();
    if let Some(Type::TFunc(want_func)) = want
        && want_func.parameters.len() == parameters.len()
    {
        for (index, param) in parameters.iter().enumerate() {
            unify(
                checker,
                &checker.param_types[param.id],
                &want_func.parameters[index],
                &mut bindings,
            );
        }
        unify(checker, &info.result, &want_func.result, &mut bindings);
    }
    let mut type_arguments = Vec::with_capacity(info.type_parameters.len());
    for &type_param in &info.type_parameters {
        if let Some(bound) = bindings.get(&type_param) {
            type_arguments.push(bound.clone());
        } else {
            let message = describe_unknown_parameter(checker, type_param, &info.name, "value");
            report_error(checker, pos, "E0220", &message);
            return Type::TVoid;
        }
    }
    let bounds_hold = check_bounds(
        checker,
        pos,
        &info.declaration,
        &info.type_parameters,
        &type_arguments,
    );
    set_ref(checker, node_id, BodyRef::Function(func_index));
    if bounds_hold && !any_type_parameter(checker, &type_arguments) {
        let instance = add_func_instance(checker, func_index, &type_arguments);
        let body = checker.body;
        checker.bodies[body].instance_refs.insert(node_id, instance);
    }

    let generic_types: Vec<Type> = parameters
        .iter()
        .map(|param| {
            let declared = checker.param_types[param.id].clone();
            substitute(checker, &declared, &bindings)
        })
        .collect();
    let result = substitute(checker, &info.result, &bindings);
    intern_composite(
        checker,
        Type::TFunc(Arc::new(FuncType {
            parameters: generic_types.into_boxed_slice(),
            result,
            effects: declared_effects,
            binder: -1,
            shared: shared_parameter,
        })),
    )
}
