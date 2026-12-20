//! Arrow expressions, async blocks, generic call hints, and function-value calls (`check/closures.nra`)

use std::sync::Arc;

use nox_syntax::arena::{AstArena, ExprId, StmtId};
use nox_syntax::ast::{
    Arg, Block, Expr, MatchArm, NodeId, Param, Pos, Stmt, TypeExpr, collect_chain, find_chain_child,
};
use nox_syntax::parser::quote_go;

use crate::check::body::asyncvoid::is_void_parameter_value;
use crate::check::body::exprs::{
    check_argument, check_arguments_loosely, check_borrowed, check_exclusive, check_expression,
    contains_open, expect_type, find_assigned_local, list_block_expressions, uses_local,
};
use crate::check::body::funcvalues::find_closure;
use crate::check::check::{
    ArrowContext, BodyRef, Checker, Walker, declare_local, find_from_name_pos,
    find_parameter_index, get_expression_id, get_expression_pos, get_node_type, get_ref,
    intern_composite, note_async_use, pop_scope, push_scope, report_error, set_node_type,
    set_parameter_type, set_ref, type_string,
};
use crate::check::generics::unify;
use crate::check::pathends::check_every_path_returns;
use crate::check::resolve::{resolve_type, substitute};
use crate::collections::Map;
use crate::types::{FuncType, Type};

/// Checks an arrow function expression and records its closure entry
pub fn check_arrow(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    expr_id: ExprId,
    want: Option<&Type>,
) -> Type {
    match &arena[expr_id] {
        Expr::ArrowExpr { id, pos, data } => check_arrow_parts(
            checker,
            walker,
            arena,
            *id,
            *pos,
            &data.parameters,
            data.result.as_ref(),
            data.body,
            data.block.as_ref(),
            want,
            false,
        ),
        Expr::AsyncExpr { id, pos, body } => {
            check_async_expression(checker, walker, arena, *id, *pos, *body, want)
        }
        _ => Type::TVoid,
    }
}

fn check_async_expression(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    async_id: NodeId,
    pos: Pos,
    body: ExprId,
    want: Option<&Type>,
) -> Type {
    note_async_use(checker);
    match &arena[body] {
        Expr::ArrowExpr {
            id,
            pos: arrow_pos,
            data,
        } => {
            let arrow_want = if let Some(Type::TFunc(want_func)) = want
                && let Type::TAsync(want_value) = &want_func.result
            {
                Some(Type::TFunc(Arc::new(FuncType {
                    parameters: want_func.parameters.clone(),
                    result: (**want_value).clone(),
                    effects: want_func.effects.clone(),
                    binder: want_func.binder,
                    shared: want_func.shared,
                })))
            } else {
                None
            };
            let found = check_arrow_parts(
                checker,
                walker,
                arena,
                *id,
                *arrow_pos,
                &data.parameters,
                data.result.as_ref(),
                data.body,
                data.block.as_ref(),
                arrow_want.as_ref(),
                true,
            );
            set_node_type(checker, *id, found.clone());
            found
        }
        Expr::BlockExpr {
            id: block_id,
            block: task_block,
            ..
        } => {
            let block_want = if let Some(Type::TAsync(want_value)) = want {
                Some(Type::TFunc(Arc::new(FuncType {
                    parameters: Box::from([]),
                    result: (**want_value).clone(),
                    effects: Box::from([]),
                    binder: -1,
                    shared: -1,
                })))
            } else {
                None
            };
            let found = check_arrow_parts(
                checker,
                walker,
                arena,
                async_id,
                pos,
                &[],
                None,
                None,
                Some(task_block),
                block_want.as_ref(),
                true,
            );
            if let Type::TFunc(func) = found {
                let handle = func.result.clone();
                set_node_type(checker, *block_id, handle.clone());
                return handle;
            }
            Type::TVoid
        }
        _ => Type::TVoid,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches checkArrowParts signature"
)]
fn check_arrow_parts(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    node_id: NodeId,
    pos: Pos,
    parameters: &[Param],
    result_expr: Option<&TypeExpr>,
    body_expr: Option<ExprId>,
    block: Option<&Block>,
    want: Option<&Type>,
    is_async: bool,
) -> Type {
    let closure = find_closure(checker, node_id);
    let body_index = checker.body;
    checker.bodies[body_index].closures[closure].is_task = is_async;
    let mut has_hint = checker.bodies[body_index].closures[closure].has_hint;
    let mut hint_parameters = checker.bodies[body_index].closures[closure]
        .hint_parameters
        .clone();
    let mut hint_result = checker.bodies[body_index].closures[closure]
        .hint_result
        .clone();
    let mut expected_shared = checker.bodies[body_index].closures[closure].hint_shared;
    if let Some(Type::TFunc(want_func)) = want {
        expected_shared = want_func.shared;
        has_hint = true;
        hint_parameters = want_func.parameters.iter().cloned().map(Some).collect();
        hint_result = Some(want_func.result.clone());
    }
    if has_hint && hint_parameters.len() != parameters.len() {
        report_error(
            checker,
            pos,
            "E0610",
            &format!(
                "this arrow function takes {} parameters, but the expected function takes {}",
                parameters.len(),
                hint_parameters.len()
            ),
        );
        has_hint = false;
    }

    let mut param_types = Vec::with_capacity(parameters.len());
    for (index, param) in parameters.iter().enumerate() {
        let param_type = if let Some(type_expression) = &param.ty {
            resolve_type(checker, type_expression)
        } else if has_hint && let Some(from_hint) = &hint_parameters[index] {
            from_hint.clone()
        } else {
            report_error(
                checker,
                param.pos,
                "E0611",
                &format!(
                    "cannot tell the type of parameter {}; write it as `{}: Type`",
                    quote_go(&param.name),
                    param.name
                ),
            );
            Type::TVoid
        };
        set_parameter_type(checker, param.id, param_type.clone());
        param_types.push(param_type);
    }

    let mut result = result_expr.map_or_else(
        || has_hint.then_some(hint_result).flatten(),
        |result_type| Some(resolve_function_result(checker, result_type)),
    );

    let saved_loops = checker.loops;
    let saved_labels = std::mem::take(&mut checker.labels);
    let saved_blocks = std::mem::take(&mut checker.blocks);
    let saved_result = std::mem::replace(&mut checker.result_type, Type::TVoid);
    let saved_inferring = checker.inferring;
    let saved_generator = checker.generator;
    let saved_async = checker.async_body;
    let outer_depth = checker.scope_depth;
    checker.loops = 0;
    push_arrow(checker, outer_depth, closure);
    push_scope(checker);
    checker.generator = false;
    checker.async_body = is_async;
    for (param, param_type) in parameters.iter().zip(&param_types) {
        declare_local(
            checker,
            param.id,
            param.pos,
            &param.name,
            param_type.clone(),
            false,
            true,
        );
    }
    if let Some(arrow_block) = block {
        if result.is_none() {
            result = find_block_result(arena, arrow_block);
        }
        if let Some(known_result) = &result {
            checker.result_type = known_result.clone();
            checker.inferring = false;
        } else {
            checker.result_type = Type::TVoid;
            checker.inferring = true;
        }
        walker.check_block(checker, arena, arrow_block);
        if result.is_none() {
            result = Some(infer_returns(checker, arena, arrow_block));
        }
        if let Some(block_result) = &result {
            check_every_path_returns(checker, arena, arrow_block, block_result, true);
        }
    } else if let Some(arrow_body) = body_expr {
        checker.inferring = false;
        let body_pos = get_expression_pos(arena, arrow_body);
        if result.as_ref() == Some(&Type::TVoid) {
            check_expression(checker, walker, arena, arrow_body, None);
        } else if result.is_some() {
            let found = check_expression(checker, walker, arena, arrow_body, result.as_ref());
            expect_type(checker, body_pos, result.as_ref(), &found);
        } else {
            result = Some(check_expression(checker, walker, arena, arrow_body, None));
        }
    }
    pop_scope(checker);
    pop_arrow(checker);
    checker.loops = saved_loops;
    checker.labels = saved_labels;
    checker.blocks = saved_blocks;
    checker.result_type = saved_result;
    checker.inferring = saved_inferring;
    checker.generator = saved_generator;
    checker.async_body = saved_async;

    let final_result = result.unwrap_or(Type::TVoid);
    let mut shared = -1;
    let mut writes_from = false;
    if let Some(result_type) = result_expr {
        writes_from = !result_type.result_from.is_empty();
        shared = find_parameter_index(parameters, &result_type.result_from);
        if writes_from && shared < 0 {
            let name_pos = find_from_name_pos(checker, result_type);
            report_error(
                checker,
                name_pos,
                "E0976",
                &format!(
                    "from names {}, which is not a parameter of this arrow function; a from marker can name only a parameter",
                    quote_go(&result_type.result_from)
                ),
            );
        }
    }
    if !writes_from && has_hint {
        shared = expected_shared;
        checker.bodies[body_index].closures[closure].expects_fresh = shared < 0;
    }
    if is_async {
        let handle_type = intern_composite(checker, Type::TAsync(Arc::new(final_result)));
        return intern_composite(
            checker,
            Type::TFunc(Arc::new(FuncType {
                parameters: Box::from(param_types),
                result: handle_type,
                effects: Box::from([]),
                binder: -1,
                shared,
            })),
        );
    }
    intern_composite(
        checker,
        Type::TFunc(Arc::new(FuncType {
            parameters: Box::from(param_types),
            result: final_result,
            effects: Box::from([]),
            binder: -1,
            shared,
        })),
    )
}

fn resolve_function_result(checker: &mut Checker, type_expression: &TypeExpr) -> Type {
    if type_expression.name == "void"
        && type_expression.arguments.is_empty()
        && !type_expression.is_func
    {
        return Type::TVoid;
    }
    resolve_type(checker, type_expression)
}

fn push_arrow(checker: &mut Checker, outer_depth: i32, closure: i32) {
    let body = &mut checker.bodies[checker.body];
    let context = ArrowContext {
        outer_depth,
        closure,
    };
    let depth = body.arrow_depth;
    if depth < body.arrows.len() {
        body.arrows[depth] = context;
    } else {
        body.arrows.push(context);
    }
    body.arrow_depth = depth + 1;
}

fn pop_arrow(checker: &mut Checker) {
    checker.bodies[checker.body].arrow_depth -= 1;
}

fn list_returns(arena: &AstArena, block: &Block) -> Vec<Option<ExprId>> {
    let mut found = Vec::new();
    walk_block_returns(arena, &mut found, block);
    found
}

fn walk_block_returns(arena: &AstArena, found: &mut Vec<Option<ExprId>>, block: &Block) {
    for &inner in &block.statements {
        walk_returns(arena, found, inner);
    }
}

fn walk_returns(arena: &AstArena, found: &mut Vec<Option<ExprId>>, stmt_id: StmtId) {
    match &arena[stmt_id] {
        Stmt::BlockStmt(block) => walk_block_returns(arena, found, block),
        Stmt::ReturnStmt { value, .. } => found.push(*value),
        Stmt::IfStmt(data) => {
            let mut current_then = &data.then;
            let mut current_else = data.or_else;
            loop {
                walk_block_returns(arena, found, current_then);
                if let Some(other) = current_else {
                    if let Stmt::IfStmt(next_if) = &arena[other] {
                        current_then = &next_if.then;
                        current_else = next_if.or_else;
                        continue;
                    }
                    walk_returns(arena, found, other);
                }
                break;
            }
        }
        Stmt::WhileStmt(data) => walk_block_returns(arena, found, &data.body),
        Stmt::CForStmt(data) => walk_block_returns(arena, found, &data.body),
        Stmt::ForStmt(data) => walk_block_returns(arena, found, &data.body),
        Stmt::VarStmt(data) => walk_match_arms(arena, found, data.value),
        Stmt::ExprStmt { expression, .. } => walk_match_arms(arena, found, *expression),
        _ => {}
    }
}

fn walk_match_arms(arena: &AstArena, found: &mut Vec<Option<ExprId>>, expr_id: ExprId) {
    if let Expr::MatchExpr { data, .. } = &arena[expr_id] {
        for arm in &data.arms {
            if let Some(arm_block) = &arm.block {
                walk_block_returns(arena, found, arm_block);
            }
        }
    }
}

fn find_block_result(arena: &AstArena, block: &Block) -> Option<Type> {
    let returns = list_returns(arena, block);
    if returns.is_empty() || returns.iter().any(Option::is_none) {
        Some(Type::TVoid)
    } else {
        None
    }
}

fn infer_returns(checker: &mut Checker, arena: &AstArena, block: &Block) -> Type {
    let mut result = None;
    for expression in list_returns(arena, block).into_iter().flatten() {
        let found = get_node_type(checker, get_expression_id(arena, expression)).cloned();
        if result.is_none() {
            result = found;
        } else if let Some(found_type) = found {
            expect_type(
                checker,
                get_expression_pos(arena, expression),
                result.as_ref(),
                &found_type,
            );
        }
    }
    result.unwrap_or(Type::TVoid)
}

fn learn_from_earlier(
    checker: &Checker,
    arena: &AstArena,
    arguments: &[Arg],
    index: usize,
    parameters: &[Param],
    bindings: &Map<i32, Type>,
) -> Map<i32, Type> {
    let mut known = bindings.clone();
    for before in 0..index {
        if before < parameters.len()
            && let Some(before_type) =
                get_node_type(checker, get_expression_id(arena, arguments[before].value))
        {
            unify(
                checker,
                &checker.param_types[parameters[before].id],
                before_type,
                &mut known,
            );
        }
    }
    known
}

fn hint_none(
    checker: &mut Checker,
    arena: &AstArena,
    arguments: &[Arg],
    index: usize,
    parameters: &[Param],
    type_parameters: &[i32],
    bindings: &Map<i32, Type>,
) -> Option<Type> {
    let Expr::Ident { name, .. } = &arena[arguments[index].value] else {
        return None;
    };
    if name != "None" {
        return None;
    }
    let known = learn_from_earlier(checker, arena, arguments, index, parameters, bindings);
    let declared = checker.param_types[parameters[index].id].clone();
    let substituted = substitute(checker, &declared, &known);
    if contains_open(checker, &substituted, type_parameters) {
        None
    } else {
        Some(substituted)
    }
}

fn hint_arrow(
    checker: &mut Checker,
    arena: &AstArena,
    arguments: &[Arg],
    index: usize,
    parameters: &[Param],
    type_parameters: &[i32],
    bindings: &Map<i32, Type>,
) {
    let mut arrow_id = -1;
    let mut is_async = false;
    match &arena[arguments[index].value] {
        Expr::ArrowExpr { id, .. } => arrow_id = *id,
        Expr::AsyncExpr { body, .. } => {
            if let Expr::ArrowExpr { id: inner_id, .. } = &arena[*body] {
                arrow_id = *inner_id;
                is_async = true;
            }
        }
        _ => {}
    }
    if arrow_id < 0 {
        return;
    }

    let known = learn_from_earlier(checker, arena, arguments, index, parameters, bindings);
    let declared = checker.param_types[parameters[index].id].clone();
    let substituted = substitute(checker, &declared, &known);
    if let Type::TFunc(func) = substituted {
        let hint_parameters = func
            .parameters
            .iter()
            .map(|func_param| {
                if contains_open(checker, func_param, type_parameters) {
                    None
                } else {
                    Some(func_param.clone())
                }
            })
            .collect();
        let hint_result = if contains_open(checker, &func.result, type_parameters) {
            None
        } else if is_async {
            find_handle_value(&func.result)
        } else {
            Some(func.result.clone())
        };
        let closure = find_closure(checker, arrow_id);
        let entry = &mut checker.bodies[checker.body].closures[closure];
        entry.has_hint = true;
        entry.hint_parameters = hint_parameters;
        entry.hint_result = hint_result;
        entry.hint_shared = func.shared;
    }
}

fn find_handle_value(handle_type: &Type) -> Option<Type> {
    if let Type::TAsync(value) = handle_type {
        Some((**value).clone())
    } else {
        None
    }
}

/// Checks call arguments against substituted generic parameter types and exclusivity rules
#[expect(
    clippy::too_many_arguments,
    reason = "matches checkGenericArguments signature"
)]
pub fn check_generic_arguments(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    parameters: &[Param],
    type_parameters: &[i32],
    bindings: &Map<i32, Type>,
) {
    let arg_count = arguments.len();
    let param_count = parameters.len();
    if arg_count != param_count {
        report_error(
            checker,
            pos,
            "E0316",
            &format!("this call passes {arg_count} arguments, the function takes {param_count}"),
        );
    }
    let mut mutables = Vec::new();
    for index in 0..arg_count {
        if index >= param_count {
            check_expression(checker, walker, arena, arguments[index].value, None);
            continue;
        }
        let declared = checker.param_types[parameters[index].id].clone();
        let param_want = substitute(checker, &declared, bindings);
        let mut want = Some(param_want);
        if let Some(ref open_want) = want
            && contains_open(checker, open_want, type_parameters)
        {
            hint_arrow(
                checker,
                arena,
                arguments,
                index,
                parameters,
                type_parameters,
                bindings,
            );
            want = hint_none(
                checker,
                arena,
                arguments,
                index,
                parameters,
                type_parameters,
                bindings,
            );
        }
        check_argument(
            checker,
            walker,
            arena,
            arguments,
            parameters,
            index,
            want.as_ref(),
            &mut mutables,
        );
    }
    check_exclusive(checker, arena, arguments, &mutables);
    check_borrowed(checker, arena, arguments);
}

/// Checks a call whose callee is an arbitrary expression evaluating to a function value
pub fn check_value_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    node_id: NodeId,
    pos: Pos,
    callee: ExprId,
    arguments: &[Arg],
) -> Type {
    if let Expr::Ident { id: callee_id, .. } = &arena[callee] {
        let body = checker.body;
        checker.bodies[body].allowed_id = *callee_id;
    }
    let callee_type = check_expression(checker, walker, arena, callee, None);
    if let Type::TFunc(func) = callee_type {
        return check_call_through_value(
            checker,
            walker,
            arena,
            node_id,
            pos,
            callee,
            arguments,
            &func.parameters,
            &func.result,
        );
    }

    if let Expr::Ident {
        id: ident_id,
        name: ident_name,
        ..
    } = &arena[callee]
        && matches!(get_ref(checker, *ident_id), BodyRef::Local(_))
    {
        let callee_name = ident_name.as_str();
        let type_text = type_string(checker, &callee_type);
        let hint = if let Some(written) = checker.call_type_arguments.get(&node_id)
            && !written.is_empty()
        {
            format!(
                "; if `<` is a comparison, wrap it in parentheses, as in `({callee_name} < {})`",
                written[0].name
            )
        } else {
            String::new()
        };
        report_error(
            checker,
            pos,
            "E0606",
            &format!(
                "{} is a {type_text}, not a function{hint}",
                quote_go(callee_name)
            ),
        );
    } else {
        report_error(checker, pos, "E0607", "this expression cannot be called");
    }
    check_arguments_loosely(checker, walker, arena, arguments);
    Type::TVoid
}

/// Checks arguments and records `BodyRef::Value` for a call through a function value
#[expect(
    clippy::too_many_arguments,
    reason = "matches checkCallThroughValue signature"
)]
pub fn check_call_through_value(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    node_id: NodeId,
    pos: Pos,
    callee: ExprId,
    arguments: &[Arg],
    func_params: &[Type],
    func_result: &Type,
) -> Type {
    set_ref(checker, node_id, BodyRef::Value);
    let mut parameter_index = 0;
    let mut passed = 0;
    for arg in arguments {
        if arg.is_mutable {
            report_error(
                checker,
                get_expression_pos(arena, arg.value),
                "E0608",
                "a function value takes no mutable arguments; remove `mutable`",
            );
        }
        let want = func_params.get(parameter_index);
        let found = check_expression(checker, walker, arena, arg.value, want);
        let fills_nothing = found == Type::TVoid
            && arguments.len() != func_params.len()
            && is_void_parameter_value(checker, get_expression_id(arena, arg.value));
        if !fills_nothing {
            expect_type(checker, get_expression_pos(arena, arg.value), want, &found);
            parameter_index += 1;
            passed += 1;
        }
    }
    if passed != func_params.len() {
        report_error(
            checker,
            pos,
            "E0316",
            &format!(
                "this call passes {passed} arguments, the function takes {}",
                func_params.len()
            ),
        );
    }
    check_callee_exclusive(checker, arena, callee, arguments);
    func_result.clone()
}

fn check_callee_exclusive(
    checker: &mut Checker,
    arena: &AstArena,
    callee: ExprId,
    arguments: &[Arg],
) {
    for arg in arguments {
        let mut roots = Vec::new();
        collect_mutable_roots(checker, arena, arg.value, &mut roots);
        for root in roots {
            if uses_local(checker, arena, callee, root) {
                let root_name = quote_go(&checker.bodies[checker.body].locals[root].name);
                report_error(
                    checker,
                    get_expression_pos(arena, arg.value),
                    "E0609",
                    &format!(
                        "{root_name} is passed as mutable inside this call, so it cannot also hold the function being called"
                    ),
                );
            }
        }
    }
}

fn collect_chain_roots(checker: &Checker, arena: &AstArena, expr_id: ExprId, roots: &mut Vec<i32>) {
    let links = collect_chain(arena, expr_id);
    if let Some(&last) = links.last()
        && let Some(base) = find_chain_child(arena, last)
    {
        collect_mutable_roots(checker, arena, base, roots);
    }
    for &link in links.iter().rev() {
        match &arena[link] {
            Expr::IndexExpr { index, .. } => collect_mutable_roots(checker, arena, *index, roots),
            Expr::BinaryExpr { right, .. } => collect_mutable_roots(checker, arena, *right, roots),
            Expr::CallExpr { data, .. } => {
                for arg in &data.arguments {
                    if arg.is_mutable {
                        let root = find_assigned_local(checker, arena, arg.value);
                        if root >= 0 {
                            roots.push(root);
                        }
                    }
                    collect_mutable_roots(checker, arena, arg.value, roots);
                }
            }
            _ => {}
        }
    }
}

fn collect_mutable_roots(
    checker: &Checker,
    arena: &AstArena,
    expr_id: ExprId,
    roots: &mut Vec<i32>,
) {
    match &arena[expr_id] {
        Expr::CallExpr { .. }
        | Expr::FieldExpr { .. }
        | Expr::IndexExpr { .. }
        | Expr::BinaryExpr { .. } => collect_chain_roots(checker, arena, expr_id, roots),
        Expr::UnaryExpr { operand, .. }
        | Expr::AwaitExpr { operand, .. }
        | Expr::AsyncExpr { body: operand, .. } => {
            collect_mutable_roots(checker, arena, *operand, roots);
        }
        Expr::IsExpr { subject, .. } => collect_mutable_roots(checker, arena, *subject, roots),
        Expr::TemplateLit { parts, .. } => collect_all_roots(checker, arena, parts, roots),
        Expr::StructLit { data, .. } => {
            for field in &data.fields {
                collect_mutable_roots(checker, arena, field.value, roots);
            }
        }
        Expr::ArrayLit { elements, .. } => collect_all_roots(checker, arena, elements, roots),
        Expr::BlockExpr { block, .. } => {
            for expr in list_block_expressions(arena, block) {
                collect_mutable_roots(checker, arena, expr, roots);
            }
        }
        Expr::MapLit { data, .. } => {
            for (&key, &value) in data.keys.iter().zip(&data.values) {
                collect_mutable_roots(checker, arena, key, roots);
                collect_mutable_roots(checker, arena, value, roots);
            }
        }
        Expr::MatchExpr { data, .. } => {
            collect_mutable_roots(checker, arena, data.subject, roots);
            for arm in &data.arms {
                collect_arm_roots(checker, arena, arm, roots);
            }
        }
        _ => {}
    }
}

fn collect_all_roots(
    checker: &Checker,
    arena: &AstArena,
    expressions: &[ExprId],
    roots: &mut Vec<i32>,
) {
    for &expression in expressions {
        collect_mutable_roots(checker, arena, expression, roots);
    }
}

fn collect_arm_roots(checker: &Checker, arena: &AstArena, arm: &MatchArm, roots: &mut Vec<i32>) {
    if let Some(guard) = arm.guard {
        collect_mutable_roots(checker, arena, guard, roots);
    }
    if let Some(body) = arm.body {
        collect_mutable_roots(checker, arena, body, roots);
    }
    if let Some(block) = &arm.block {
        for expr in list_block_expressions(arena, block) {
            collect_mutable_roots(checker, arena, expr, roots);
        }
    }
}

/// Applies parameter/result type hints when checking an arrow or async argument
pub fn check_arrow_argument(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    argument: ExprId,
    hint_parameters: &[Type],
    hint_result: Option<&Type>,
) -> Type {
    let body = checker.body;
    match &arena[argument] {
        Expr::ArrowExpr { id: arrow_id, .. } => {
            let closure = find_closure(checker, *arrow_id);
            let hinted = hint_parameters.iter().cloned().map(Some).collect();
            let entry = &mut checker.bodies[body].closures[closure];
            entry.stack = true;
            entry.has_hint = true;
            entry.hint_parameters = hinted;
            entry.hint_result = hint_result.cloned();
        }
        Expr::AsyncExpr {
            body: inner_body, ..
        } => {
            if let Expr::ArrowExpr { id: arrow_id, .. } = &arena[*inner_body] {
                let closure = find_closure(checker, *arrow_id);
                let hinted = hint_parameters.iter().cloned().map(Some).collect();
                let value_hint = hint_result.and_then(find_handle_value);
                let entry = &mut checker.bodies[body].closures[closure];
                entry.stack = true;
                entry.has_hint = true;
                entry.hint_parameters = hinted;
                entry.hint_result = value_hint;
            }
        }
        Expr::Ident { id: ident_id, .. } => {
            checker.bodies[body].allowed_id = *ident_id;
        }
        _ => {}
    }
    let want = hint_result.map(|result_type| {
        Type::TFunc(Arc::new(FuncType {
            parameters: Box::from(hint_parameters),
            result: result_type.clone(),
            effects: Box::from([]),
            binder: -1,
            shared: -1,
        }))
    });
    check_expression(checker, walker, arena, argument, want.as_ref())
}
