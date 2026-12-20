//! `requires` and `ensures` contracts checked at compile time (`check/contracts.nra`)

use std::fmt::Write as _;
use std::sync::Arc;

use nox_syntax::arena::{AstArena, ExprId, PatId};
use nox_syntax::ast::{Arg, Decl, Expr, FieldPattern, File, FuncDecl, NodeId, Param, Pattern, Pos};
use smol_str::SmolStr;

use crate::check::check::{
    BodyRef, Checker, ContractArgument, ContractCall, Requirement, ResultContract, Walker,
    bind_name, collect_pattern_locals, find_array_pattern, find_body_slot, find_local,
    find_module_function, get_expression_pos, get_local, get_node_type, get_pattern_pos, get_ref,
    is_contents_type, report_error, report_error_in, starts_upper, type_string,
};
use crate::check::operands::{
    Fact, build_side_fact, create_unknown_fact, find_argument_relation, find_operand_fact,
    find_refined_fact, find_relation_set, find_typed_constant, flip_comparison,
    is_comparison_operator, is_comparison_proven, is_relation_proven, is_unbounded_end, join_facts,
    narrow_fact, negate_comparison, parse_literal, record_relation, refine_bounds, refine_fact,
    wrap_constant,
};
use crate::collections::Map;
use crate::types::{Type, is_integer};

const MAXIMUM_CONSTANT_DEPTH: i32 = 8;
const REWRITE_LINKS: i32 = 200;

pub(crate) fn collect_module_requirements(checker: &mut Checker, file: &File) {
    let scope = checker.current;
    let arena = &file.arena;
    for declaration in file.declarations.iter() {
        if let Decl::Func(func_decl) = declaration {
            if !func_decl.ensures.is_empty() {
                let func_index = find_module_function(checker, scope, func_decl);
                if func_index >= 0 {
                    let contract = collect_result_contract(checker, scope, arena, func_decl);
                    checker.result_contracts.insert(func_index, contract);
                }
            }
            if !func_decl.requires.is_empty() {
                let func_index = find_module_function(checker, scope, func_decl);
                if func_index >= 0 {
                    let mut requirements = Vec::new();
                    for &condition in &func_decl.requires {
                        collect_requirements(
                            checker,
                            scope,
                            func_decl,
                            arena,
                            condition,
                            &mut requirements,
                            false,
                        );
                    }
                    checker.requirements.insert(func_index, requirements);
                }
            }
        }
    }
}

pub(crate) fn check_requires(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    func_decl: &FuncDecl,
    func_index: i32,
    is_instance: bool,
) {
    if func_decl.requires.is_empty() {
        return;
    }
    if func_index < 0 {
        if !is_instance {
            report_error(
                checker,
                get_expression_pos(arena, func_decl.requires[0]),
                "E0984",
                "requires is not allowed on a function of an implement block; a call through the trait cannot prove it",
            );
        }
        return;
    }
    if !is_instance {
        let scope = checker.current;
        for &condition in &func_decl.requires {
            let errors_before = checker.errors.len();
            let condition_type =
                walker.check_expression(checker, arena, condition, Some(&Type::TBool));
            walker.expect_type(
                checker,
                get_expression_pos(arena, condition),
                Some(&Type::TBool),
                &condition_type,
            );
            if checker.errors.len() == errors_before {
                let mut reported = Vec::new();
                collect_requirements(
                    checker,
                    scope,
                    func_decl,
                    arena,
                    condition,
                    &mut reported,
                    true,
                );
            }
        }
    }
    if let Some(known) = checker.requirements.get(&func_index).cloned() {
        for clause in group_clauses(&known) {
            assume_clause(checker, func_decl, &clause);
        }
    }
}

fn group_clauses(requirements: &[Requirement]) -> Vec<Vec<Requirement>> {
    let mut clauses = Vec::new();
    let mut current: Vec<Requirement> = Vec::new();
    for requirement in requirements {
        if current
            .first()
            .is_some_and(|head| head.clause != requirement.clause)
        {
            clauses.push(current.clone());
            current.clear();
        }
        current.push(requirement.clone());
    }
    if !current.is_empty() {
        clauses.push(current);
    }
    clauses
}

fn assume_clause(checker: &mut Checker, func_decl: &FuncDecl, clause: &[Requirement]) {
    let first = &clause[0];
    let Ok(param_slot) = usize::try_from(first.parameter) else {
        return;
    };
    let parameter = &func_decl.parameters[param_slot];
    let local = find_local(checker, &parameter.name);
    if local < 0 {
        return;
    }
    if clause.len() == 1 {
        if first.other < 0 {
            refine_fact(checker, local, &first.comparison, first.bound);
            return;
        }
        if let Ok(other_slot) = usize::try_from(first.other) {
            let other_local = find_local(checker, &func_decl.parameters[other_slot].name);
            if other_local >= 0 {
                record_relation(
                    checker,
                    local,
                    other_local,
                    find_relation_set(&first.comparison),
                );
            }
        }
        return;
    }
    let ty = checker.param_types[parameter.id].clone();
    let mut hull = build_side_fact(&ty, &first.comparison, first.bound);
    for requirement in clause {
        if requirement.other >= 0 || requirement.parameter != first.parameter {
            return;
        }
        hull = join_facts(
            hull,
            build_side_fact(&ty, &requirement.comparison, requirement.bound),
        );
    }
    narrow_fact(checker, local, hull);
}

fn collect_requirements(
    checker: &mut Checker,
    scope: i32,
    func_decl: &FuncDecl,
    arena: &AstArena,
    condition: ExprId,
    requirements: &mut Vec<Requirement>,
    report: bool,
) {
    if let Expr::BinaryExpr { operator, .. } = &arena[condition]
        && operator == "&&"
    {
        let mut rights = Vec::new();
        let mut innermost = condition;
        while let Expr::BinaryExpr {
            operator: inner_operator,
            left,
            right,
            ..
        } = &arena[innermost]
            && inner_operator == "&&"
        {
            rights.push(*right);
            innermost = *left;
        }
        collect_requirements(
            checker,
            scope,
            func_decl,
            arena,
            innermost,
            requirements,
            report,
        );
        for next in rights.into_iter().rev() {
            collect_requirements(checker, scope, func_decl, arena, next, requirements, report);
        }
        return;
    }
    let mut sides = Vec::new();
    collect_clause_sides(arena, condition, &mut sides);
    let clause = requirements.last().map_or(0, |last| last.clause + 1);
    let mut found = Vec::new();
    for side in sides {
        if let Some(requirement) =
            find_side_requirement(checker, scope, func_decl, arena, side, clause)
        {
            found.push(requirement);
        } else {
            if report {
                report_unsupported(checker, scope, func_decl, arena, side);
            }
            return;
        }
    }
    requirements.extend(found);
}

fn collect_clause_sides(arena: &AstArena, condition: ExprId, sides: &mut Vec<ExprId>) {
    let mut rights = Vec::new();
    let mut innermost = condition;
    while let Expr::BinaryExpr {
        operator,
        left,
        right,
        ..
    } = &arena[innermost]
        && operator == "||"
    {
        rights.push(*right);
        innermost = *left;
    }
    sides.push(innermost);
    for next in rights.into_iter().rev() {
        collect_clause_sides(arena, next, sides);
    }
}

fn report_unsupported(
    checker: &mut Checker,
    scope: i32,
    func_decl: &FuncDecl,
    arena: &AstArena,
    condition: ExprId,
) {
    let detail = if let Expr::BinaryExpr {
        operator,
        left,
        right,
        ..
    } = &arena[condition]
        && is_comparison_operator(operator)
        && is_wrapped_bound(checker, scope, func_decl, arena, *left, *right)
    {
        "the bound does not fit the parameter's type".to_owned()
    } else {
        describe_unsupported(checker, func_decl, arena, condition)
    };
    report_error(
        checker,
        get_expression_pos(arena, condition),
        "E0984",
        &format!(
            "requires compares integer parameters with integer constants or with each other, joined by && and ||; {detail}"
        ),
    );
}

fn find_side_requirement(
    checker: &Checker,
    scope: i32,
    func_decl: &FuncDecl,
    arena: &AstArena,
    side: ExprId,
    clause: i32,
) -> Option<Requirement> {
    if let Expr::BinaryExpr {
        operator,
        left,
        right,
        ..
    } = &arena[side]
        && is_comparison_operator(operator)
    {
        return find_requirement(
            checker, scope, func_decl, arena, operator, *left, *right, clause,
        );
    }
    None
}

#[expect(
    clippy::too_many_arguments,
    reason = "requirement extraction needs caller scope, function declaration, arena, and binary sides"
)]
fn find_requirement(
    checker: &Checker,
    scope: i32,
    func_decl: &FuncDecl,
    arena: &AstArena,
    operator: &str,
    left: ExprId,
    right: ExprId,
    clause: i32,
) -> Option<Requirement> {
    let left_parameter = find_parameter_index(func_decl, arena, left);
    let right_parameter = find_parameter_index(func_decl, arena, right);
    if left_parameter >= 0 && right_parameter >= 0 {
        return find_relation_requirement(
            checker,
            func_decl,
            operator,
            left_parameter,
            right_parameter,
            clause,
        );
    }
    let (parameter, constant_side, comparison) = if left_parameter >= 0 {
        (left_parameter, right, operator)
    } else {
        (right_parameter, left, flip_comparison(operator))
    };
    let param_slot = usize::try_from(parameter).ok()?;
    let ty = &checker.param_types[func_decl.parameters[param_slot].id];
    if !is_integer(ty) {
        return None;
    }
    let parameter_names = collect_parameter_names(func_decl);
    let value = fold_constant(checker, scope, &parameter_names, arena, constant_side, 0)?;
    let bound = wrap_constant(value, ty);
    if bound != value || (*ty == Type::TU64 && bound < 0) {
        return None;
    }
    Some(Requirement {
        parameter,
        comparison: SmolStr::new(comparison),
        bound,
        bound_text: describe_bound(arena, constant_side, bound),
        clause,
        other: -1,
    })
}

fn find_relation_requirement(
    checker: &Checker,
    func_decl: &FuncDecl,
    operator: &str,
    left_parameter: i32,
    right_parameter: i32,
    clause: i32,
) -> Option<Requirement> {
    if left_parameter == right_parameter {
        return None;
    }
    let left_slot = usize::try_from(left_parameter).ok()?;
    let right_slot = usize::try_from(right_parameter).ok()?;
    let left_type = &checker.param_types[func_decl.parameters[left_slot].id];
    let right_type = &checker.param_types[func_decl.parameters[right_slot].id];
    if !is_integer(left_type) || left_type != right_type {
        return None;
    }
    Some(Requirement {
        parameter: left_parameter,
        comparison: SmolStr::new(operator),
        bound: 0,
        bound_text: func_decl.parameters[right_slot].name.to_string(),
        clause,
        other: right_parameter,
    })
}

fn collect_parameter_names(func_decl: &FuncDecl) -> Vec<SmolStr> {
    func_decl
        .parameters
        .iter()
        .map(|parameter| parameter.name.clone())
        .collect()
}

fn is_wrapped_bound(
    checker: &Checker,
    scope: i32,
    func_decl: &FuncDecl,
    arena: &AstArena,
    left: ExprId,
    right: ExprId,
) -> bool {
    let left_param = find_parameter_index(func_decl, arena, left);
    let (parameter, constant_side) = if left_param >= 0 {
        (left_param, right)
    } else {
        (find_parameter_index(func_decl, arena, right), left)
    };
    let Ok(param_slot) = usize::try_from(parameter) else {
        return false;
    };
    let ty = &checker.param_types[func_decl.parameters[param_slot].id];
    if !is_integer(ty) {
        return false;
    }
    let parameter_names = collect_parameter_names(func_decl);
    fold_constant(checker, scope, &parameter_names, arena, constant_side, 0)
        .is_some_and(|value| wrap_constant(value, ty) != value)
}

fn find_parameter_index(func_decl: &FuncDecl, arena: &AstArena, expression: ExprId) -> i32 {
    if let Expr::Ident { name, .. } = &arena[expression] {
        for (index, parameter) in func_decl.parameters.iter().enumerate() {
            if parameter.name == *name {
                return i32::try_from(index).unwrap_or(-1);
            }
        }
    }
    -1
}

pub(crate) fn collect_bounds(
    checker: &Checker,
    scope: i32,
    parameter_names: &[SmolStr],
    arena: &AstArena,
    pat_id: PatId,
    bounds: &mut Map<NodeId, i64>,
) {
    match &arena[pat_id] {
        Pattern::PatCompare { id, bound, .. } => {
            if let Some(value) = fold_constant(checker, scope, parameter_names, arena, *bound, 0) {
                bounds.insert(*id, value);
            }
        }
        Pattern::PatCtor { data, .. } => {
            for &argument in &data.arguments {
                collect_bounds(checker, scope, parameter_names, arena, argument, bounds);
            }
        }
        Pattern::PatTuple { arguments, .. } => {
            for &argument in arguments {
                collect_bounds(checker, scope, parameter_names, arena, argument, bounds);
            }
        }
        Pattern::PatOr { alternatives, .. } => {
            for &alternative in alternatives {
                collect_bounds(checker, scope, parameter_names, arena, alternative, bounds);
            }
        }
        Pattern::PatStruct { fields, .. } => {
            for field in fields {
                collect_bounds(
                    checker,
                    scope,
                    parameter_names,
                    arena,
                    field.pattern,
                    bounds,
                );
            }
        }
        _ => {}
    }
}

fn fold_constant(
    checker: &Checker,
    scope: i32,
    parameter_names: &[SmolStr],
    arena: &AstArena,
    expression: ExprId,
    depth: i32,
) -> Option<i64> {
    if depth > MAXIMUM_CONSTANT_DEPTH {
        return None;
    }
    match &arena[expression] {
        Expr::IntLit { text, .. } => parse_literal(text),
        Expr::UnaryExpr {
            operator, operand, ..
        } => {
            if operator == "-" {
                fold_constant(checker, scope, parameter_names, arena, *operand, depth + 1)
                    .map(i64::wrapping_neg)
            } else {
                None
            }
        }
        Expr::BinaryExpr {
            operator,
            left,
            right,
            ..
        } => {
            let left_value =
                fold_constant(checker, scope, parameter_names, arena, *left, depth + 1)?;
            let right_value =
                fold_constant(checker, scope, parameter_names, arena, *right, depth + 1)?;
            combine_constants(operator, left_value, right_value)
        }
        Expr::Ident { name, .. } => {
            if parameter_names.iter().any(|parameter| parameter == name) {
                return None;
            }
            checker.scopes[scope]
                .consts
                .get(name.as_str())
                .and_then(|&const_index| fold_named_constant(checker, const_index, depth))
        }
        Expr::FieldExpr { target, name, .. } => {
            let Expr::Ident { name: alias, .. } = &arena[*target] else {
                return None;
            };
            if parameter_names.iter().any(|parameter| parameter == alias) {
                return None;
            }
            let path = checker.scopes[scope].modules.get(alias.as_str())?;
            let &module_scope = checker.scope_index.get(path.as_str())?;
            let &const_index = checker.scopes[module_scope].consts.get(name.as_str())?;
            let info = &checker.consts[const_index];
            if info.scope == module_scope && info.declaration.exported {
                fold_named_constant(checker, const_index, depth)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn fold_named_constant(checker: &Checker, const_index: i32, depth: i32) -> Option<i64> {
    let info = &checker.consts[const_index];
    fold_constant(
        checker,
        info.scope,
        &[],
        &checker.scopes[info.scope].arena,
        info.declaration.value,
        depth + 1,
    )
}

fn combine_constants(operator: &str, left_value: i64, right_value: i64) -> Option<i64> {
    match operator {
        "+" => Some(left_value.wrapping_add(right_value)),
        "-" => Some(left_value.wrapping_sub(right_value)),
        "*" => Some(left_value.wrapping_mul(right_value)),
        "<<" if (0..63).contains(&right_value) => {
            Some(left_value.wrapping_shl(u32::try_from(right_value).unwrap_or(0)))
        }
        _ => None,
    }
}

fn describe_bound(arena: &AstArena, expression: ExprId, bound: i64) -> String {
    match &arena[expression] {
        Expr::Ident { name, .. } => name.to_string(),
        Expr::FieldExpr { target, name, .. } => {
            if let Expr::Ident { name: alias, .. } = &arena[*target] {
                format!("{alias}.{name}")
            } else {
                bound.to_string()
            }
        }
        _ => bound.to_string(),
    }
}

fn describe_unsupported(
    checker: &Checker,
    func_decl: &FuncDecl,
    arena: &AstArena,
    condition: ExprId,
) -> String {
    if let Expr::UnaryExpr {
        operator, operand, ..
    } = &arena[condition]
        && operator == "!"
        && is_short_condition(arena, *operand)
        && let Some(rewritten) = rewrite_negation(arena, *operand, true)
    {
        return format!("write {rewritten}");
    }
    if let Expr::BinaryExpr {
        operator,
        left,
        right,
        ..
    } = &arena[condition]
    {
        if operator == "&&" {
            return "split it into clauses joined by &&; && inside || is not supported".to_owned();
        }
        if is_comparison_operator(operator) {
            let left_parameter = find_parameter_index(func_decl, arena, *left);
            if left_parameter >= 0
                && left_parameter == find_parameter_index(func_decl, arena, *right)
            {
                return "this compares the parameter with itself".to_owned();
            }
            if is_offset_comparison(func_decl, arena, *left, *right) {
                return "compare two parameters with no arithmetic; + and - wrap".to_owned();
            }
            return describe_operands(checker, arena, *left, *right);
        }
    }
    "write a comparison such as `count >= 0`".to_owned()
}

fn is_offset_comparison(
    func_decl: &FuncDecl,
    arena: &AstArena,
    left: ExprId,
    right: ExprId,
) -> bool {
    let parameter_count =
        count_parameters(func_decl, arena, left) + count_parameters(func_decl, arena, right);
    (is_arithmetic(arena, left) || is_arithmetic(arena, right)) && parameter_count >= 2
}

fn is_arithmetic(arena: &AstArena, expression: ExprId) -> bool {
    matches!(
        &arena[expression],
        Expr::BinaryExpr { operator, .. } if operator == "+" || operator == "-"
    )
}

fn count_parameters(func_decl: &FuncDecl, arena: &AstArena, expression: ExprId) -> i32 {
    let mut count = 0;
    let mut current = expression;
    loop {
        if find_parameter_index(func_decl, arena, current) >= 0 {
            return count + 1;
        }
        match &arena[current] {
            Expr::BinaryExpr { left, right, .. } => {
                count += count_parameters(func_decl, arena, *right);
                current = *left;
            }
            Expr::UnaryExpr { operand, .. } => current = *operand,
            _ => return count,
        }
    }
}

fn is_short_condition(arena: &AstArena, expression: ExprId) -> bool {
    let mut links = 0;
    let mut current = expression;
    loop {
        match &arena[current] {
            Expr::BinaryExpr { left, .. } => {
                links += 1;
                current = *left;
            }
            Expr::UnaryExpr { operand, .. } => current = *operand,
            _ => return links <= REWRITE_LINKS,
        }
    }
}

fn rewrite_negation(arena: &AstArena, expression: ExprId, negate: bool) -> Option<String> {
    if let Expr::UnaryExpr {
        operator, operand, ..
    } = &arena[expression]
    {
        return if operator == "!" {
            rewrite_negation(arena, *operand, !negate)
        } else {
            None
        };
    }
    if let Expr::BinaryExpr {
        operator,
        left,
        right,
        ..
    } = &arena[expression]
    {
        if is_comparison_operator(operator) {
            let comparison = if negate {
                negate_comparison(operator)
            } else {
                operator.as_str()
            };
            let left_text = describe_operand_text(arena, *left)?;
            let right_text = describe_operand_text(arena, *right)?;
            return Some(format!("{left_text} {comparison} {right_text}"));
        }
        if operator == "&&" || operator == "||" {
            let joined = find_joined_operator(arena, expression, negate);
            let left_text = rewrite_grouped(arena, *left, negate, joined)?;
            let right_text = rewrite_grouped(arena, *right, negate, joined)?;
            return Some(format!("{left_text} {joined} {right_text}"));
        }
    }
    None
}

fn rewrite_grouped(
    arena: &AstArena,
    expression: ExprId,
    negate: bool,
    parent: &str,
) -> Option<String> {
    let text = rewrite_negation(arena, expression, negate)?;
    let joined = find_joined_operator(arena, expression, negate);
    if !joined.is_empty() && joined != parent {
        Some(format!("({text})"))
    } else {
        Some(text)
    }
}

fn find_joined_operator(arena: &AstArena, expression: ExprId, negate: bool) -> &'static str {
    if let Expr::UnaryExpr {
        operator, operand, ..
    } = &arena[expression]
    {
        return if operator == "!" {
            find_joined_operator(arena, *operand, !negate)
        } else {
            ""
        };
    }
    if let Expr::BinaryExpr { operator, .. } = &arena[expression]
        && (operator == "&&" || operator == "||")
    {
        return if negate == (operator == "&&") {
            "||"
        } else {
            "&&"
        };
    }
    ""
}

fn describe_operand_text(arena: &AstArena, expression: ExprId) -> Option<String> {
    match &arena[expression] {
        Expr::Ident { name, .. } => Some(name.to_string()),
        Expr::IntLit { text, .. } => Some(text.to_string()),
        Expr::FieldExpr { target, name, .. } => {
            if let Expr::Ident { name: alias, .. } = &arena[*target] {
                Some(format!("{alias}.{name}"))
            } else {
                None
            }
        }
        Expr::UnaryExpr {
            operator, operand, ..
        } if operator == "-" => {
            describe_operand_text(arena, *operand).map(|text| format!("-{text}"))
        }
        _ => None,
    }
}

fn describe_operands(checker: &Checker, arena: &AstArena, left: ExprId, right: ExprId) -> String {
    for operand in [left, right] {
        match &arena[operand] {
            Expr::CallExpr { .. } => return "a call is not supported".to_owned(),
            Expr::IndexExpr { .. } => return "an index is not supported".to_owned(),
            Expr::FieldExpr { .. } => {
                if find_typed_constant(checker, arena, operand, &Type::TInt).is_none() {
                    return "a field path is not supported".to_owned();
                }
            }
            Expr::Ident { id, .. } => {
                if let BodyRef::Local(local) = get_ref(checker, *id)
                    && !is_integer(&get_local(checker, *local).local_type)
                {
                    return "only integer parameters are supported; floats and other types are not yet".to_owned();
                }
            }
            _ => {}
        }
    }
    "compare an integer parameter with a constant or with another parameter, as in `count >= 0`"
        .to_owned()
}

pub(crate) fn record_contract_call(
    checker: &mut Checker,
    func_index: i32,
    arena: &AstArena,
    defaults: Option<(&AstArena, &[i32])>,
    arguments: &[Arg],
) {
    if checker.functions[func_index]
        .declaration
        .requires
        .is_empty()
        || checker.body < 0
        || !checker.bodies[checker.body].type_arguments.is_empty()
    {
        return;
    }
    let slot_arena = |slot: usize| -> &AstArena {
        defaults
            .filter(|(_, written)| written.get(slot).is_some_and(|&index| index < 0))
            .map_or(arena, |(callee_arena, _)| callee_arena)
    };
    let parameters = &checker.functions[func_index].declaration.parameters;
    let mut facts = Vec::with_capacity(arguments.len());
    for (index, argument) in arguments.iter().enumerate() {
        if index < parameters.len() {
            let value = argument.value;
            let arg_arena = slot_arena(index);
            let ty = &checker.param_types[parameters[index].id];
            let fact = find_operand_fact(checker, arg_arena, value, ty);
            let (constant, constant_value) = if is_integer(ty)
                && let Some(found) = find_typed_constant(checker, arg_arena, value, ty)
            {
                (*ty != Type::TU64 || found >= 0, found)
            } else {
                (false, 0)
            };
            facts.push(ContractArgument {
                pos: get_expression_pos(arg_arena, value),
                low: fact.low,
                high: fact.high,
                nonzero: fact.nonzero,
                constant,
                value: constant_value,
            });
        }
    }
    let mut relations = Vec::new();
    if let Some(known) = checker.requirements.get(&func_index) {
        for requirement in known {
            if requirement.other >= 0 {
                let relation = if let (Ok(param_slot), Ok(other_slot)) = (
                    usize::try_from(requirement.parameter),
                    usize::try_from(requirement.other),
                ) && param_slot < arguments.len()
                    && other_slot < arguments.len()
                {
                    find_argument_relation(
                        checker,
                        slot_arena(param_slot),
                        arguments[param_slot].value,
                        slot_arena(other_slot),
                        arguments[other_slot].value,
                        &checker.param_types[parameters[param_slot].id],
                    )
                } else {
                    0
                };
                relations.push(relation);
            }
        }
    }
    let file = checker.scopes[checker.current].file.to_string();
    checker.contract_calls.push(ContractCall {
        file,
        func_index,
        arguments: facts,
        relations,
    });
}

pub(crate) fn check_contract_calls(checker: &mut Checker) {
    let calls = checker.contract_calls.clone();
    for call in &calls {
        if let Some(found) = checker.requirements.get(&call.func_index).cloned() {
            prove_call(checker, call, &group_clauses(&found));
        }
    }
}

fn prove_call(checker: &mut Checker, call: &ContractCall, clauses: &[Vec<Requirement>]) {
    let mut failed = Vec::new();
    let mut relation_index = 0;
    for clause in clauses {
        let mut proven = false;
        for requirement in clause {
            if is_requirement_proven(call, requirement, relation_index) {
                proven = true;
            }
            if requirement.other >= 0 {
                relation_index += 1;
            }
        }
        if !proven {
            failed.push(clause);
        }
    }
    for parameter in 0..call.arguments.len() {
        report_failed_clauses(checker, call, parameter, &failed);
    }
}

fn is_requirement_proven(
    call: &ContractCall,
    requirement: &Requirement,
    relation_index: usize,
) -> bool {
    let Ok(param_slot) = usize::try_from(requirement.parameter) else {
        return true;
    };
    if param_slot >= call.arguments.len() {
        return true;
    }
    if requirement.other >= 0 {
        let Ok(other_slot) = usize::try_from(requirement.other) else {
            return true;
        };
        if other_slot >= call.arguments.len() {
            return true;
        }
        return call
            .relations
            .get(relation_index)
            .is_some_and(|&known| is_relation_proven(known, &requirement.comparison));
    }
    let argument = &call.arguments[param_slot];
    let fact = Fact {
        low: argument.low,
        high: argument.high,
        nonzero: argument.nonzero,
    };
    is_comparison_proven(fact, &requirement.comparison, requirement.bound)
}

fn report_failed_clauses(
    checker: &mut Checker,
    call: &ContractCall,
    parameter: usize,
    failed: &[&Vec<Requirement>],
) {
    let param_i32 = i32::try_from(parameter).unwrap_or(-1);
    let mut joined = Vec::new();
    for clause in failed {
        if clause[0].parameter == param_i32 && clause.len() == 1 {
            joined.push(clause[0].clone());
        }
    }
    if !joined.is_empty() {
        report_clause(checker, call, parameter, &joined, " && ");
    }
    for clause in failed {
        if clause[0].parameter == param_i32 && clause.len() > 1 {
            report_clause(checker, call, parameter, clause, " || ");
        }
    }
}

fn report_clause(
    checker: &mut Checker,
    call: &ContractCall,
    parameter: usize,
    comparisons: &[Requirement],
    separator: &str,
) {
    let info = checker.functions[call.func_index].clone();
    let parameters = &info.declaration.parameters;
    let mut texts = Vec::with_capacity(comparisons.len());
    for requirement in comparisons {
        let param_slot = usize::try_from(requirement.parameter).unwrap_or(0);
        let name = &parameters[param_slot].name;
        texts.push(format!(
            "{name} {} {}",
            requirement.comparison, requirement.bound_text
        ));
    }
    let condition = texts.join(separator);
    let argument = &call.arguments[parameter];
    let named = collect_named_parameters(parameters, comparisons);
    if has_constant_arguments(call, &named) {
        if named.len() == 1 {
            report_error_in(
                checker,
                &call.file,
                argument.pos,
                "E0985",
                &format!(
                    "{} does not satisfy `requires {condition}` of {}",
                    argument.value, info.name
                ),
            );
            return;
        }
        let values: Vec<String> = named
            .iter()
            .map(|&index| {
                format!(
                    "{} = {}",
                    parameters[index].name, call.arguments[index].value
                )
            })
            .collect();
        report_error_in(
            checker,
            &call.file,
            argument.pos,
            "E0985",
            &format!(
                "{} do not satisfy `requires {condition}` of {}",
                join_with_and(&values),
                info.name
            ),
        );
        return;
    }
    report_error_in(
        checker,
        &call.file,
        argument.pos,
        "E0985",
        &format!(
            "this argument is not proven to meet `requires {condition}` of {}; pass a constant, or a name checked first with an `if`",
            info.name
        ),
    );
}

fn collect_named_parameters(parameters: &[Param], comparisons: &[Requirement]) -> Vec<usize> {
    (0..parameters.len())
        .filter(|&parameter| {
            is_named_parameter(comparisons, i32::try_from(parameter).unwrap_or(-1))
        })
        .collect()
}

fn has_constant_arguments(call: &ContractCall, named: &[usize]) -> bool {
    named.iter().all(|&parameter| {
        call.arguments
            .get(parameter)
            .is_some_and(|arg| arg.constant)
    })
}

fn join_with_and(values: &[String]) -> String {
    let leading = values[..values.len() - 1].join(", ");
    format!("{leading} and {}", values[values.len() - 1])
}

fn is_named_parameter(comparisons: &[Requirement], parameter: i32) -> bool {
    comparisons
        .iter()
        .any(|requirement| requirement.parameter == parameter || requirement.other == parameter)
}

fn collect_result_contract(
    checker: &Checker,
    scope: i32,
    arena: &Arc<AstArena>,
    func_decl: &FuncDecl,
) -> ResultContract {
    let parameter_names = collect_parameter_names(func_decl);
    let mut bounds = Map::default();
    for &pattern in &func_decl.ensures {
        collect_bounds(
            checker,
            scope,
            &parameter_names,
            arena,
            pattern,
            &mut bounds,
        );
    }
    ResultContract {
        arena: Arc::clone(arena),
        patterns: func_decl.ensures.clone(),
        bounds,
    }
}

pub(crate) fn check_ensures(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &Arc<AstArena>,
    func_decl: &FuncDecl,
    is_instance: bool,
) {
    if checker.body_contracts.contains_key(&checker.body) {
        checker.body_contracts.insert(
            checker.body,
            ResultContract {
                arena: Arc::clone(arena),
                patterns: Vec::new(),
                bounds: Map::default(),
            },
        );
    }
    if func_decl.ensures.is_empty() || is_instance {
        return;
    }
    let first = get_pattern_pos(arena, func_decl.ensures[0]);
    let value_type = if func_decl.generator {
        match &checker.result_type {
            Type::TGenerator(gen_ty) => gen_ty.element.clone(),
            Type::TAsyncGenerator(gen_ty) => gen_ty.element.clone(),
            other => other.clone(),
        }
    } else {
        checker.result_type.clone()
    };
    if value_type == Type::TVoid {
        report_error(
            checker,
            first,
            "E0987",
            "ensures describes the result, and this function returns nothing",
        );
        return;
    }
    let errors_before = checker.errors.len();
    let contract = collect_result_contract(checker, checker.current, arena, func_decl);
    for &pattern in &func_decl.ensures {
        check_ensures_pattern(
            checker,
            walker,
            arena,
            pattern,
            &value_type,
            &contract.bounds,
        );
    }
    if checker.errors.len() == errors_before {
        checker.body_contracts.insert(checker.body, contract);
    }
}

fn check_ensures_pattern(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pattern: PatId,
    value_type: &Type,
    bounds: &Map<NodeId, i64>,
) {
    if let Some(array_pos) = find_array_pattern(arena, pattern) {
        report_error(
            checker,
            array_pos,
            "E0987",
            "an ensures pattern cannot be an array pattern; the prover keeps no facts about array lengths",
        );
        return;
    }
    let errors_before = checker.errors.len();
    walker.resolve_pattern(checker, arena, pattern, value_type);
    if checker.errors.len() > errors_before {
        return;
    }
    let mut locals = Vec::new();
    collect_pattern_locals(checker, arena, pattern, &mut locals);
    if !locals.is_empty() {
        for &local in &locals {
            checker.bodies[checker.body].locals[local].used = true;
        }
        let first = &checker.bodies[checker.body].locals[locals[0]];
        let first_pos = first.pos;
        let first_name = first.name.clone();
        report_error(
            checker,
            first_pos,
            "E0987",
            &format!(
                "an ensures pattern binds no names, found {first_name}; write `_` for any value"
            ),
        );
        return;
    }
    check_comparison_bounds(checker, arena, pattern, bounds);
}

fn check_comparison_bounds(
    checker: &mut Checker,
    arena: &AstArena,
    pat_id: PatId,
    bounds: &Map<NodeId, i64>,
) {
    match &arena[pat_id] {
        Pattern::PatCompare {
            id, pos, operator, ..
        } => {
            let ty = find_pattern_type(checker, *id);
            if let Some(&bound) = bounds.get(id) {
                if !is_fitting_bound(bound, &ty) {
                    let text = type_string(checker, &ty);
                    report_error(
                        checker,
                        *pos,
                        "E0987",
                        &format!("the bound of `{operator}` does not fit the type {text}"),
                    );
                }
            } else {
                report_error(
                    checker,
                    *pos,
                    "E0987",
                    &format!(
                        "the bound of `{operator}` must be an integer constant: a literal or a top-level const"
                    ),
                );
            }
        }
        Pattern::PatLit { id, pos, literal } => {
            let ty = find_pattern_type(checker, *id);
            if is_integer(&ty)
                && let Some(value) = find_literal_value(arena, *literal)
                && (!is_fitting_bound(value, &ty) || is_unbounded_end(value))
            {
                let text = describe_literal(arena, *literal);
                let type_text = type_string(checker, &ty);
                report_error(
                    checker,
                    *pos,
                    "E0987",
                    &format!(
                        "the literal {text} cannot be proven for type {type_text}; the prover keeps integers as int and cannot prove 2^63 - 1, -(2^63 - 1) or a u64 from 2^63 up"
                    ),
                );
            }
        }
        Pattern::PatCtor { data, .. } => {
            for &argument in &data.arguments {
                check_comparison_bounds(checker, arena, argument, bounds);
            }
        }
        Pattern::PatTuple { arguments, .. } => {
            for &argument in arguments {
                check_comparison_bounds(checker, arena, argument, bounds);
            }
        }
        Pattern::PatOr { alternatives, .. } => {
            for &alternative in alternatives {
                check_comparison_bounds(checker, arena, alternative, bounds);
            }
        }
        Pattern::PatStruct { fields, .. } => {
            for field in fields {
                check_comparison_bounds(checker, arena, field.pattern, bounds);
            }
        }
        _ => {}
    }
}

fn find_pattern_type(checker: &Checker, node_id: NodeId) -> Type {
    get_node_type(checker, node_id)
        .cloned()
        .unwrap_or(Type::TVoid)
}

#[must_use]
pub(crate) fn is_fitting_bound(bound: i64, ty: &Type) -> bool {
    is_integer(ty) && wrap_constant(bound, ty) == bound && !(matches!(ty, Type::TU64) && bound < 0)
}

pub(crate) fn prove_result(checker: &mut Checker, arena: &AstArena, value: ExprId) {
    let Some(contract) = checker.body_contracts.get(&checker.body).cloned() else {
        return;
    };
    for &pattern in &contract.patterns {
        if !is_value_proven(
            checker,
            arena,
            value,
            &contract.arena,
            pattern,
            &contract.bounds,
        ) {
            let text = describe_pattern(&contract.arena, pattern, &contract.bounds);
            report_error(
                checker,
                get_expression_pos(arena, value),
                "E0988",
                &format!(
                    "this value is not proven to match `ensures {text}`; write a constant, a constructor, or a name checked first with an `if`"
                ),
            );
        }
    }
}

pub(crate) fn reject_delegated_results(checker: &mut Checker, pos: Pos) {
    if let Some(found) = checker.body_contracts.get(&checker.body)
        && let Some(&first) = found.patterns.first()
    {
        let text = describe_pattern(&found.arena, first, &found.bounds);
        report_error(
            checker,
            pos,
            "E0988",
            &format!(
                "the values of yield* are not proven to match `ensures {text}`; yield each value after a check"
            ),
        );
    }
}

fn is_value_proven(
    checker: &Checker,
    value_arena: &AstArena,
    value: ExprId,
    pattern_arena: &AstArena,
    pat_id: PatId,
    bounds: &Map<NodeId, i64>,
) -> bool {
    match &pattern_arena[pat_id] {
        Pattern::PatWildcard { .. } => true,
        Pattern::PatOr { alternatives, .. } => is_any_proven(
            checker,
            value_arena,
            value,
            pattern_arena,
            alternatives,
            bounds,
        ),
        Pattern::PatName { id, .. } => is_constructor_value(
            checker,
            value_arena,
            value,
            *id,
            pattern_arena,
            &[],
            true,
            bounds,
        ),
        Pattern::PatCtor { id, data, .. } => is_constructor_value(
            checker,
            value_arena,
            value,
            *id,
            pattern_arena,
            &data.arguments,
            data.bare,
            bounds,
        ),
        Pattern::PatStruct { fields, .. } => {
            is_struct_proven(checker, value_arena, value, pattern_arena, fields, bounds)
        }
        Pattern::PatTuple { arguments, .. } => is_tuple_proven(
            checker,
            value_arena,
            value,
            pattern_arena,
            arguments,
            bounds,
        ),
        Pattern::PatArray { .. } => false,
        Pattern::PatLit { id, literal, .. } => {
            is_literal_proven(checker, value_arena, value, *id, pattern_arena, *literal)
        }
        Pattern::PatCompare { id, operator, .. } => {
            is_comparison_value(checker, value_arena, value, *id, operator, bounds)
        }
    }
}

fn is_any_proven(
    checker: &Checker,
    value_arena: &AstArena,
    value: ExprId,
    pattern_arena: &AstArena,
    alternatives: &[PatId],
    bounds: &Map<NodeId, i64>,
) -> bool {
    alternatives.iter().any(|&alternative| {
        is_value_proven(
            checker,
            value_arena,
            value,
            pattern_arena,
            alternative,
            bounds,
        )
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "constructor proof compares value arena expressions against contract arena pattern arguments"
)]
fn is_constructor_value(
    checker: &Checker,
    value_arena: &AstArena,
    value: ExprId,
    pattern_id: NodeId,
    pattern_arena: &AstArena,
    arguments: &[PatId],
    bare: bool,
    bounds: &Map<NodeId, i64>,
) -> bool {
    let BodyRef::Constructor(enum_index, variant) = get_ref(checker, pattern_id) else {
        return false;
    };
    match &value_arena[value] {
        Expr::CallExpr { id, data, .. } => {
            if !is_same_constructor(checker, *id, *enum_index, *variant) {
                return false;
            }
            if bare {
                return true;
            }
            if data.arguments.len() != arguments.len() {
                return false;
            }
            for (index, &pattern) in arguments.iter().enumerate() {
                if data.arguments[index].name.is_some()
                    || !is_value_proven(
                        checker,
                        value_arena,
                        data.arguments[index].value,
                        pattern_arena,
                        pattern,
                        bounds,
                    )
                {
                    return false;
                }
            }
            true
        }
        Expr::Ident { id, .. } | Expr::FieldExpr { id, .. } => {
            arguments.is_empty() && is_same_constructor(checker, *id, *enum_index, *variant)
        }
        _ => false,
    }
}

fn is_same_constructor(checker: &Checker, node_id: NodeId, enum_index: i32, variant: i32) -> bool {
    matches!(
        get_ref(checker, node_id),
        BodyRef::Constructor(value_enum, value_variant)
            if *value_enum == enum_index && *value_variant == variant
    )
}

fn is_struct_proven(
    checker: &Checker,
    value_arena: &AstArena,
    value: ExprId,
    pattern_arena: &AstArena,
    fields: &[FieldPattern],
    bounds: &Map<NodeId, i64>,
) -> bool {
    let Expr::StructLit { data, .. } = &value_arena[value] else {
        return false;
    };
    for field in fields {
        let mut proven = false;
        for initializer in &data.fields {
            if initializer.name == field.name {
                proven = is_value_proven(
                    checker,
                    value_arena,
                    initializer.value,
                    pattern_arena,
                    field.pattern,
                    bounds,
                );
            }
        }
        if !proven {
            return false;
        }
    }
    true
}

fn is_tuple_proven(
    checker: &Checker,
    value_arena: &AstArena,
    value: ExprId,
    pattern_arena: &AstArena,
    arguments: &[PatId],
    bounds: &Map<NodeId, i64>,
) -> bool {
    let Expr::ArrayLit {
        elements, is_tuple, ..
    } = &value_arena[value]
    else {
        return false;
    };
    if !*is_tuple || elements.len() != arguments.len() {
        return false;
    }
    elements
        .iter()
        .zip(arguments.iter())
        .all(|(&element, &pattern)| {
            is_value_proven(
                checker,
                value_arena,
                element,
                pattern_arena,
                pattern,
                bounds,
            )
        })
}

fn is_literal_proven(
    checker: &Checker,
    value_arena: &AstArena,
    value: ExprId,
    pattern_id: NodeId,
    pattern_arena: &AstArena,
    literal: ExprId,
) -> bool {
    let ty = find_pattern_type(checker, pattern_id);
    if is_integer(&ty) {
        if let Some(expected) = find_literal_value(pattern_arena, literal)
            && is_fitting_bound(expected, &ty)
        {
            return is_comparison_proven(
                find_operand_fact(checker, value_arena, value, &ty),
                "==",
                expected,
            );
        }
        return false;
    }
    is_same_literal(value_arena, value, pattern_arena, literal)
}

#[must_use]
pub(crate) fn find_literal_value(arena: &AstArena, literal: ExprId) -> Option<i64> {
    match &arena[literal] {
        Expr::IntLit { text, .. } => parse_literal(text),
        Expr::UnaryExpr { operand, .. } => {
            if let Expr::IntLit { text, .. } = &arena[*operand] {
                parse_literal(text).map(i64::wrapping_neg)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn is_same_literal(
    value_arena: &AstArena,
    value: ExprId,
    literal_arena: &AstArena,
    literal: ExprId,
) -> bool {
    match (&value_arena[value], &literal_arena[literal]) {
        (Expr::FloatLit { text: a, .. }, Expr::FloatLit { text: b, .. })
        | (Expr::StringLit { value: a, .. }, Expr::StringLit { value: b, .. })
        | (Expr::CharLit { value: a, .. }, Expr::CharLit { value: b, .. }) => a == b,
        (Expr::BoolLit { value: a, .. }, Expr::BoolLit { value: b, .. }) => a == b,
        (
            Expr::UnaryExpr {
                operator: op_a,
                operand: inner_a,
                ..
            },
            Expr::UnaryExpr {
                operator: op_b,
                operand: inner_b,
                ..
            },
        ) => op_a == op_b && is_same_literal(value_arena, *inner_a, literal_arena, *inner_b),
        _ => false,
    }
}

fn is_comparison_value(
    checker: &Checker,
    arena: &AstArena,
    value: ExprId,
    pattern_id: NodeId,
    operator: &str,
    bounds: &Map<NodeId, i64>,
) -> bool {
    let ty = find_pattern_type(checker, pattern_id);
    if let Some(&bound) = bounds.get(&pattern_id)
        && is_fitting_bound(bound, &ty)
    {
        return is_comparison_proven(
            find_operand_fact(checker, arena, value, &ty),
            operator,
            bound,
        );
    }
    false
}

#[must_use]
pub(crate) fn describe_pattern(
    arena: &AstArena,
    pat_id: PatId,
    bounds: &Map<NodeId, i64>,
) -> String {
    match &arena[pat_id] {
        Pattern::PatWildcard { .. } => "_".to_owned(),
        Pattern::PatName { name, .. } => name.to_string(),
        Pattern::PatCtor { data, .. } => describe_constructor(
            arena,
            &data.enum_name,
            &data.name,
            &data.arguments,
            data.bare,
            bounds,
        ),
        Pattern::PatStruct { fields, .. } => describe_struct(arena, fields, bounds),
        Pattern::PatTuple { arguments, .. } => {
            format!("#[{}]", describe_patterns(arena, arguments, ", ", bounds))
        }
        Pattern::PatArray { elements, rest, .. } => {
            describe_array_pattern(arena, elements, *rest, bounds)
        }
        Pattern::PatLit { literal, .. } => describe_literal(arena, *literal),
        Pattern::PatOr { alternatives, .. } => {
            describe_patterns(arena, alternatives, " | ", bounds)
        }
        Pattern::PatCompare {
            id,
            operator,
            bound,
            ..
        } => describe_comparison(arena, *id, operator, *bound, bounds),
    }
}

fn describe_array_pattern(
    arena: &AstArena,
    elements: &[PatId],
    rest: Option<PatId>,
    bounds: &Map<NodeId, i64>,
) -> String {
    let mut parts: Vec<String> = elements
        .iter()
        .map(|&element| describe_pattern(arena, element, bounds))
        .collect();
    if let Some(rest_pattern) = rest {
        parts.push(format!(
            "...{}",
            describe_pattern(arena, rest_pattern, bounds)
        ));
    }
    format!("[{}]", parts.join(", "))
}

fn describe_patterns(
    arena: &AstArena,
    patterns: &[PatId],
    separator: &str,
    bounds: &Map<NodeId, i64>,
) -> String {
    let parts: Vec<String> = patterns
        .iter()
        .map(|&pattern| describe_pattern(arena, pattern, bounds))
        .collect();
    parts.join(separator)
}

fn describe_constructor(
    arena: &AstArena,
    enum_name: &str,
    name: &str,
    arguments: &[PatId],
    bare: bool,
    bounds: &Map<NodeId, i64>,
) -> String {
    let text = if enum_name.is_empty() {
        name.to_owned()
    } else {
        format!("{enum_name}.{name}")
    };
    if bare {
        text
    } else {
        format!(
            "{text}({})",
            describe_patterns(arena, arguments, ", ", bounds)
        )
    }
}

fn describe_struct(arena: &AstArena, fields: &[FieldPattern], bounds: &Map<NodeId, i64>) -> String {
    let mut out = String::from("{ ");
    for (index, field) in fields.iter().enumerate() {
        if index > 0 {
            out.push_str(", ");
        }
        let _ = write!(
            out,
            "{}: {}",
            field.name,
            describe_pattern(arena, field.pattern, bounds)
        );
    }
    out.push_str(" }");
    out
}

#[must_use]
pub(crate) fn describe_literal(arena: &AstArena, literal: ExprId) -> String {
    match &arena[literal] {
        Expr::IntLit { text, .. } | Expr::FloatLit { text, .. } => text.to_string(),
        Expr::StringLit { value, .. } => format!("\"{value}\""),
        Expr::CharLit { value, .. } => format!("'{value}'"),
        Expr::BoolLit { value, .. } => {
            if *value {
                "true".to_owned()
            } else {
                "false".to_owned()
            }
        }
        Expr::UnaryExpr { operand, .. } => format!("-{}", describe_literal(arena, *operand)),
        _ => "a literal".to_owned(),
    }
}

fn describe_comparison(
    arena: &AstArena,
    node_id: NodeId,
    operator: &str,
    bound: ExprId,
    bounds: &Map<NodeId, i64>,
) -> String {
    if let Some(&value) = bounds.get(&node_id) {
        format!("{operator} {}", describe_bound(arena, bound, value))
    } else {
        operator.to_owned()
    }
}

fn find_result_function(checker: &Checker, arena: &AstArena, value: ExprId) -> i32 {
    if let Expr::CallExpr { id, .. } = &arena[value] {
        if let BodyRef::Function(func_index) = get_ref(checker, *id)
            && checker.result_contracts.contains_key(func_index)
            && !checker.functions[*func_index].declaration.generator
        {
            return *func_index;
        }
        return -1;
    }
    if let Expr::Ident { id, .. } = &arena[value]
        && let BodyRef::Local(local) = get_ref(checker, *id)
        && let Some(&func_index) = checker.local_names.get(create_holder_key(*local).as_str())
    {
        return i32::try_from(func_index).unwrap_or(-1);
    }
    -1
}

fn create_holder_key(local: i32) -> String {
    format!("holds|{local}")
}

pub(crate) fn seed_result_local(
    checker: &mut Checker,
    local: i32,
    arena: &AstArena,
    value: ExprId,
) {
    if let Some(refined) = find_refined_fact(checker, arena, value) {
        narrow_fact(checker, local, refined);
        return;
    }
    let func_index = find_result_function(checker, arena, value);
    if func_index < 0 {
        return;
    }
    if let Some(contract) = checker.result_contracts.get(&func_index).cloned() {
        let info = get_local(checker, local);
        let holder = !info.is_mutable && !is_contents_type(checker, &info.local_type);
        seed_whole_value(checker, local, &contract);
        if holder {
            bind_name(checker, &create_holder_key(local), i64::from(func_index));
        }
    }
}

pub(crate) fn seed_loop_facts(
    checker: &mut Checker,
    local: i32,
    arena: &AstArena,
    iterable: ExprId,
) {
    if let Expr::CallExpr { id, .. } = &arena[iterable]
        && let BodyRef::Function(func_index) = get_ref(checker, *id)
        && checker.functions[*func_index].declaration.generator
        && let Some(found) = checker.result_contracts.get(func_index).cloned()
    {
        seed_whole_value(checker, local, &found);
    }
}

fn seed_whole_value(checker: &mut Checker, local: i32, contract: &ResultContract) {
    let ty = get_local(checker, local).local_type.clone();
    if !is_integer(&ty) {
        return;
    }
    for &pattern in &contract.patterns {
        if let Some(fact) =
            find_alternatives_fact(&contract.arena, &[Some(pattern)], &ty, &contract.bounds)
        {
            narrow_fact(checker, local, fact);
        }
    }
}

pub(crate) fn seed_pattern_facts(
    checker: &mut Checker,
    arena: &AstArena,
    subject: ExprId,
    pattern: PatId,
) {
    let func_index = find_result_function(checker, arena, subject);
    if func_index < 0 {
        return;
    }
    if let Some(contract) = checker.result_contracts.get(&func_index).cloned() {
        for &result_pattern in &contract.patterns {
            seed_pattern(
                checker,
                arena,
                pattern,
                &contract.arena,
                &[Some(result_pattern)],
                &contract.bounds,
            );
        }
    }
}

fn seed_pattern(
    checker: &mut Checker,
    pattern_arena: &AstArena,
    pat_id: PatId,
    alt_arena: &AstArena,
    alternatives: &[Option<PatId>],
    bounds: &Map<NodeId, i64>,
) {
    let mut flat = Vec::new();
    flatten_alternatives(alt_arena, alternatives, &mut flat);
    match &pattern_arena[pat_id] {
        Pattern::PatName { id, .. } => {
            let local = find_declared_local(checker, *id);
            if local >= 0 {
                let ty = get_local(checker, local).local_type.clone();
                if is_integer(&ty)
                    && let Some(fact) = find_alternatives_fact(alt_arena, &flat, &ty, bounds)
                {
                    narrow_fact(checker, local, fact);
                }
            }
        }
        Pattern::PatCtor { data, .. } => {
            seed_constructor(
                checker,
                pattern_arena,
                &data.name,
                &data.arguments,
                alt_arena,
                &flat,
                bounds,
            );
        }
        Pattern::PatTuple { arguments, .. } => {
            let mut parts = create_part_lists(arguments.len());
            for alternative in &flat {
                if let Some(alt_id) = alternative
                    && let Pattern::PatTuple {
                        arguments: other_arguments,
                        ..
                    } = &alt_arena[*alt_id]
                    && other_arguments.len() == arguments.len()
                {
                    add_parts(&mut parts, other_arguments);
                } else {
                    add_unknown_parts(&mut parts);
                }
            }
            for (index, &argument) in arguments.iter().enumerate() {
                seed_pattern(
                    checker,
                    pattern_arena,
                    argument,
                    alt_arena,
                    &parts[index],
                    bounds,
                );
            }
        }
        Pattern::PatStruct { fields, .. } => {
            for field in fields {
                let parts: Vec<Option<PatId>> = flat
                    .iter()
                    .map(|alternative| {
                        alternative
                            .and_then(|alt_id| find_field_pattern(alt_arena, alt_id, &field.name))
                    })
                    .collect();
                seed_pattern(
                    checker,
                    pattern_arena,
                    field.pattern,
                    alt_arena,
                    &parts,
                    bounds,
                );
            }
        }
        _ => {}
    }
}

fn seed_constructor(
    checker: &mut Checker,
    pattern_arena: &AstArena,
    name: &str,
    arguments: &[PatId],
    alt_arena: &AstArena,
    alternatives: &[Option<PatId>],
    bounds: &Map<NodeId, i64>,
) {
    let mut parts = create_part_lists(arguments.len());
    let mut compatible = 0;
    for alternative in alternatives {
        let Some(alt_id) = alternative else {
            compatible += 1;
            add_unknown_parts(&mut parts);
            continue;
        };
        match &alt_arena[*alt_id] {
            Pattern::PatCtor { data, .. } => {
                if data.name == name {
                    compatible += 1;
                    if !data.bare && data.arguments.len() == arguments.len() {
                        add_parts(&mut parts, &data.arguments);
                    } else {
                        add_unknown_parts(&mut parts);
                    }
                }
            }
            Pattern::PatName {
                name: other_name, ..
            } => {
                if !starts_upper(other_name) || other_name == name {
                    compatible += 1;
                    add_unknown_parts(&mut parts);
                }
            }
            _ => {
                compatible += 1;
                add_unknown_parts(&mut parts);
            }
        }
    }
    if compatible == 0 {
        return;
    }
    for (index, &argument) in arguments.iter().enumerate() {
        seed_pattern(
            checker,
            pattern_arena,
            argument,
            alt_arena,
            &parts[index],
            bounds,
        );
    }
}

fn flatten_alternatives(
    arena: &AstArena,
    patterns: &[Option<PatId>],
    flat: &mut Vec<Option<PatId>>,
) {
    for &pattern in patterns {
        if let Some(pat_id) = pattern
            && let Pattern::PatOr { alternatives, .. } = &arena[pat_id]
        {
            for &alternative in alternatives {
                flatten_alternatives(arena, &[Some(alternative)], flat);
            }
        } else {
            flat.push(pattern);
        }
    }
}

fn create_part_lists(count: usize) -> Vec<Vec<Option<PatId>>> {
    vec![Vec::new(); count]
}

fn add_parts(parts: &mut [Vec<Option<PatId>>], patterns: &[PatId]) {
    for (bucket, &pattern) in parts.iter_mut().zip(patterns.iter()) {
        bucket.push(Some(pattern));
    }
}

fn add_unknown_parts(parts: &mut [Vec<Option<PatId>>]) {
    for bucket in parts {
        bucket.push(None);
    }
}

fn find_field_pattern(arena: &AstArena, alternative: PatId, name: &str) -> Option<PatId> {
    if let Pattern::PatStruct { fields, .. } = &arena[alternative] {
        for field in fields {
            if field.name == name {
                return Some(field.pattern);
            }
        }
    }
    None
}

fn find_declared_local(checker: &Checker, node_id: NodeId) -> i32 {
    let body = &checker.bodies[checker.body];
    let slot = find_body_slot(body, node_id);
    if slot >= 0 { body.declared[slot] } else { -1 }
}

fn find_alternatives_fact(
    arena: &AstArena,
    alternatives: &[Option<PatId>],
    ty: &Type,
    bounds: &Map<NodeId, i64>,
) -> Option<Fact> {
    let mut flat = Vec::new();
    flatten_alternatives(arena, alternatives, &mut flat);
    if flat.is_empty() {
        return None;
    }
    let mut joined = create_unknown_fact();
    for (index, item) in flat.into_iter().enumerate() {
        let fact = find_pattern_fact(arena, item?, ty, bounds)?;
        joined = if index == 0 {
            fact
        } else {
            join_facts(joined, fact)
        };
    }
    Some(joined)
}

fn find_pattern_fact(
    arena: &AstArena,
    pattern: PatId,
    ty: &Type,
    bounds: &Map<NodeId, i64>,
) -> Option<Fact> {
    if let Pattern::PatCompare { id, operator, .. } = &arena[pattern] {
        let &bound = bounds.get(id)?;
        if is_fitting_bound(bound, ty) {
            return Some(refine_bounds(create_unknown_fact(), operator, bound));
        }
        return None;
    }
    if let Pattern::PatLit { literal, .. } = &arena[pattern]
        && let Some(value) = find_literal_value(arena, *literal)
        && is_fitting_bound(value, ty)
    {
        return Some(Fact {
            low: value,
            high: value,
            nonzero: value != 0,
        });
    }
    None
}
