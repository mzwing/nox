//! Expression, literal, operator, struct literal, argument, and const checking (`check/exprs.nra`)

use std::sync::Arc;

use nox_syntax::arena::{AstArena, ExprId};
use nox_syntax::ast::{
    Arg, Block, ConstDecl, Decl, Expr, FieldInit, MatchArm, NodeId, Param, Pos, Stmt, TypeExpr,
    collect_chain, find_attribute, find_chain_child, is_tagged_arguments,
};
use nox_syntax::fixes::{
    Fix, build_template_escape, create_edit, create_fix, insert_at, move_column,
};
use nox_syntax::parser::quote_go;
use smol_str::SmolStr;

use crate::check::body::asynccheck::check_await;
use crate::check::body::fieldshorthand::{add_shorthand_hint, count_errors};
use crate::check::body::fixedarrays::{check_fixed_index, report_literal_length};
use crate::check::body::funcvalues::{
    check_function_value, find_module_function, is_captured_by_arrow, is_reference_capture,
    mark_argument, mark_changed_capture, use_local,
};
use crate::check::body::generatorpairs::collect_generator_pairs;
use crate::check::body::patterns::{end_narrowing, find_narrowable, find_narrowed};
use crate::check::body::taggedtemplates::{check_template_parts, check_template_values};
use crate::check::buildconditions::check_builtin_target_use;
use crate::check::check::{
    BindingKind, BodyRef, BodyRoot, CONST_BUSY, CONST_DONE, CONST_NEW, Checker, ConstInfo,
    FunctionStore, GeneratorUse, Walker, build_import_fix, can_change_contents, enter, find_local,
    finish_body, get_expression_id, get_expression_pos, get_local, get_node_type, get_ref,
    has_error_at, intern_composite, is_conditional, is_numeric, key_body, mark_assigned,
    note_type_bounds, pop_scope, push_scope, report_error, report_error_fix, set_node_type,
    set_ref, start_body, type_string,
};
pub use crate::check::check::{
    describe_type, generator_use_fails, is_constant_value, starts_upper,
};
use crate::check::constgenerics::{check_constant_name, describe_unknown_parameter};
use crate::check::generics::unify;
use crate::check::operands::{
    check_divisor, check_shift_count, collect_assigned_in_expr, extend_narrowing,
    find_typed_constant, narrow_by_condition, split_int_literal,
};
use crate::check::resolve::{
    build_generic, enter_typeof_chain, find_tuple_type, instantiate, resolve_type, substitute,
};
use crate::check::scopes::{
    exported, find_namespace, is_namespace_name, member_scope, source_scope,
};
use crate::check::simdtypes::{
    check_vector_operator, check_vector_unary, is_vector, report_lane_count, report_lane_write,
};
use crate::check::threadcheck::check_scope_value;
use crate::check::traits::check_equatable;
use crate::collections::{Map, Set};
use crate::std::stdcopy::{build_constant_hint, can_share_type};
use crate::std::stdregex::check_regex_checked_use;
use crate::std::stdtypes::std_type;
use crate::std::stdvalues::{check_prelude_function_value, check_std_function_value};
use crate::types::{
    AsyncGeneratorType, Field, FuncType, GeneratorType, Type, is_integer, is_sized_integer,
    is_unsigned_integer, type_key,
};

const CHAIN_BASE_LINKS: usize = 3;

/// Type-checks `expr_id` with optional expected type `want` (growing the stack for deep trees)
pub fn check_expression(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    expr_id: ExprId,
    want: Option<&Type>,
) -> Type {
    stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
        check_expression_inner(checker, walker, arena, expr_id, want)
    })
}

fn check_expression_inner(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    expr_id: ExprId,
    want: Option<&Type>,
) -> Type {
    let expression_id = get_expression_id(arena, expr_id);
    if checker.prechecked.swap_remove(&expression_id)
        && let Some(recorded) = get_node_type(checker, expression_id)
    {
        return recorded.clone();
    }
    if !checker.loop_borrows.is_empty() {
        check_loop_borrows(checker, arena, expr_id);
    }
    precheck_chain(checker, walker, arena, expr_id);
    let found = check_expression_kind(checker, walker, arena, expr_id, want);
    set_node_type(checker, expression_id, found.clone());
    if checker.threads {
        check_scope_value(checker, arena, expr_id, &found);
    }
    found
}

fn find_checked_child(arena: &AstArena, expr_id: ExprId) -> Option<ExprId> {
    match &arena[expr_id] {
        Expr::FieldExpr { target, .. } | Expr::IndexExpr { target, .. } => Some(*target),
        Expr::CallExpr { data, .. } => {
            if is_tagged_arguments(arena, &data.arguments) {
                return None;
            }
            if let Expr::FieldExpr { target, .. } = &arena[data.callee] {
                Some(*target)
            } else {
                Some(data.callee)
            }
        }
        _ => None,
    }
}

fn is_checked_link(arena: &AstArena, expr_id: ExprId) -> bool {
    matches!(
        &arena[expr_id],
        Expr::FieldExpr { .. } | Expr::IndexExpr { .. } | Expr::CallExpr { .. }
    )
}

fn precheck_chain(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    expr_id: ExprId,
) {
    if !is_checked_link(arena, expr_id) {
        return;
    }
    let mut links = Vec::new();
    let mut current = expr_id;
    while let Some(next) = find_checked_child(arena, current) {
        if !is_checked_link(arena, next)
            || checker.prechecked.contains(&get_expression_id(arena, next))
        {
            break;
        }
        links.push(next);
        current = next;
    }
    if links.len() <= CHAIN_BASE_LINKS {
        return;
    }
    if !checker.loop_borrows.is_empty() {
        for &link in &links {
            check_loop_borrows(checker, arena, link);
        }
    }
    for position in (0..=links.len() - 1 - CHAIN_BASE_LINKS).rev() {
        let link = links[position];
        check_expression(checker, walker, arena, link, None);
        checker.prechecked.insert(get_expression_id(arena, link));
    }
}

fn check_loop_borrows(checker: &mut Checker, arena: &AstArena, expr_id: ExprId) {
    let mut reversed = Vec::new();
    let mut current = expr_id;
    let root_id;
    let root_name;
    loop {
        match &arena[current] {
            Expr::Ident { id, name, .. } => {
                root_id = *id;
                root_name = name.as_str();
                break;
            }
            Expr::FieldExpr { target, name, .. } => {
                reversed.push(name.as_str());
                current = *target;
            }
            Expr::IndexExpr { target, .. } => {
                reversed.push("[]");
                current = *target;
            }
            _ => return,
        }
    }
    if checker.borrow_checked.contains(&root_id) {
        return;
    }
    checker.borrow_checked.push(root_id);
    let local = find_local(checker, root_name);
    if local < 0 {
        return;
    }
    let path: Vec<&str> = reversed.into_iter().rev().collect();
    for borrow in checker.loop_borrows.clone() {
        if borrow.local == local && are_paths_overlapping(&path, &borrow.path) {
            let used = describe_place(arena, expr_id);
            report_error(
                checker,
                get_expression_pos(arena, expr_id),
                "E0956",
                &format!(
                    "{} cannot be used inside the loop that changes {} in place; reach its elements through {}, or write an index loop",
                    quote_go(&used),
                    borrow.source,
                    borrow.name
                ),
            );
            return;
        }
    }
}

fn are_paths_overlapping(first: &[&str], second: &[SmolStr]) -> bool {
    first
        .iter()
        .zip(second)
        .all(|(left, right)| *left == right.as_str())
}

fn check_expression_kind(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    expr_id: ExprId,
    want: Option<&Type>,
) -> Type {
    match &arena[expr_id] {
        Expr::StructLit { data, .. } => {
            for field in &data.fields {
                check_no_mutable_escape(checker, arena, field.value);
            }
        }
        Expr::ArrayLit { elements, .. } => {
            for &element in elements {
                check_no_mutable_escape(checker, arena, element);
            }
        }
        Expr::MapLit { data, .. } => {
            for &key in &data.keys {
                check_no_mutable_escape(checker, arena, key);
            }
            for &value in &data.values {
                check_no_mutable_escape(checker, arena, value);
            }
        }
        _ => {}
    }
    match &arena[expr_id] {
        Expr::IntLit { id, pos, text } => check_int_literal(checker, *id, *pos, text, want),
        Expr::FloatLit { pos, text, .. } => check_float_literal(checker, *pos, text, want),
        Expr::StringLit { .. } => Type::TStr,
        Expr::CharLit { .. } => Type::TChar,
        Expr::BoolLit { .. } => Type::TBool,
        Expr::TemplateLit { parts, .. } => check_template(checker, walker, arena, parts),
        Expr::TemplateParts { parts, .. } => check_template_parts(checker, parts, want),
        Expr::Ident { id, pos, name } => check_name(checker, walker, *id, *pos, name, want),
        Expr::FieldExpr {
            id,
            pos,
            target,
            name,
        } => check_field(checker, walker, arena, *id, *pos, *target, name, want),
        Expr::IsExpr { .. } | Expr::MatchExpr { .. } => {
            walker.check_patterns(checker, arena, expr_id, want)
        }
        Expr::IndexExpr {
            id,
            pos,
            target,
            index,
        } => check_index(checker, walker, arena, *id, *pos, *target, *index),
        Expr::MapLit { .. } => walker.check_map_literal(checker, arena, expr_id, want),
        Expr::CallExpr { id, pos, data } => check_call_ending_narrowing(
            checker,
            walker,
            arena,
            *id,
            *pos,
            data.callee,
            &data.type_arguments,
            &data.arguments,
            want,
        ),
        Expr::UnaryExpr {
            pos,
            operator,
            operand,
            ..
        } => check_unary(checker, walker, arena, *pos, operator, *operand, want),
        Expr::BinaryExpr { .. } => check_binary_chain(checker, walker, arena, expr_id, want),
        Expr::StructLit { pos, data, .. } => check_struct_literal(
            checker,
            walker,
            arena,
            *pos,
            &data.type_name,
            &data.type_arguments,
            &data.fields,
            data.spread,
            want,
        ),
        Expr::ArrayLit {
            id,
            pos,
            elements,
            is_tuple,
        } => check_array_literal(checker, walker, arena, *id, *pos, elements, *is_tuple, want),
        Expr::BlockExpr { .. } => walker.check_block_expression(checker, arena, expr_id, want),
        Expr::ArrowExpr { .. } | Expr::AsyncExpr { .. } => {
            walker.check_arrow(checker, arena, expr_id, want)
        }
        Expr::AwaitExpr { pos, operand, .. } => {
            check_await(checker, walker, arena, *pos, *operand, want)
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches checkCallEndingNarrowing signature"
)]
fn check_call_ending_narrowing(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    node_id: NodeId,
    pos: Pos,
    callee: ExprId,
    type_arguments: &[TypeExpr],
    arguments: &[Arg],
    want: Option<&Type>,
) -> Type {
    if !type_arguments.is_empty() {
        checker
            .call_type_arguments
            .insert(node_id, type_arguments.to_vec());
    }
    let errors_before = checker.errors.len();
    let call_type = walker.check_call(checker, arena, node_id, pos, callee, arguments, want);
    check_named_arguments_taken(checker, arena, node_id, callee, arguments);
    if !type_arguments.is_empty() {
        if let Some(untaken) = checker.call_type_arguments.get(&node_id)
            && !untaken.is_empty()
            && checker.errors.len() == errors_before
        {
            let hint = if matches!(get_ref(checker, node_id), BodyRef::Constructor(_, _)) {
                "; a constructor gets its type from the expected type, as in `const x: Option<int> = None()`"
            } else {
                ""
            };
            report_error(
                checker,
                pos,
                "E0326",
                &format!(
                    "{} is not a generic function, so it takes no type arguments{hint}",
                    describe_callee(arena, callee)
                ),
            );
        }
        checker.call_type_arguments.insert(node_id, Vec::new());
    }
    let found = bind_call_result(checker, node_id, call_type);
    for argument in arguments {
        if argument.is_mutable {
            let local = find_assigned_local(checker, arena, argument.value);
            end_narrowing(checker, local);
        }
    }
    found
}

fn check_named_arguments_taken(
    checker: &mut Checker,
    arena: &AstArena,
    node_id: NodeId,
    callee: ExprId,
    arguments: &[Arg],
) {
    let has_no_names = matches!(
        get_ref(checker, node_id),
        BodyRef::Value | BodyRef::Builtin(_) | BodyRef::Constructor(_, _) | BodyRef::Distinct(_)
    );
    if !has_no_names {
        return;
    }
    for argument in arguments {
        if argument.name.is_some() {
            report_error(
                checker,
                argument.pos,
                "E0332",
                &format!(
                    "{} has no parameter names; pass its arguments by position",
                    describe_callee(arena, callee)
                ),
            );
            return;
        }
    }
}

fn bind_call_result(checker: &mut Checker, node_id: NodeId, found: Type) -> Type {
    let callee_index = if let BodyRef::Function(index) = get_ref(checker, node_id) {
        *index
    } else {
        -1
    };
    if matches!(found, Type::TFunc(_)) {
        return found;
    }
    if callee_index < 0 || !holds_bound_effects(checker, &found, callee_index) {
        return found;
    }
    bind_result_type(checker, node_id, callee_index, &found)
}

fn holds_bound_effects(checker: &Checker, ty: &Type, callee_index: i32) -> bool {
    match ty {
        Type::TGenerator(gen_ty) => {
            gen_ty.binder == callee_index
                || holds_bound_effects(checker, &gen_ty.element, callee_index)
        }
        Type::TAsyncGenerator(stream_ty) => {
            stream_ty.binder == callee_index
                || holds_bound_effects(checker, &stream_ty.element, callee_index)
        }
        Type::TFunc(func_ty) => func_ty.binder == callee_index,
        Type::TArray(element) | Type::TBox(element) | Type::TAsync(element) => {
            holds_bound_effects(checker, element, callee_index)
        }
        Type::TFixedArray(pair) => holds_bound_effects(checker, &pair.0, callee_index),
        Type::TMap(pair) => {
            holds_bound_effects(checker, &pair.0, callee_index)
                || holds_bound_effects(checker, &pair.1, callee_index)
        }
        Type::TStruct(index) => {
            holds_any_bound_effects(checker, &checker.structs[*index].arguments, callee_index)
        }
        Type::TEnum(index) => {
            holds_any_bound_effects(checker, &checker.enums[*index].arguments, callee_index)
        }
        _ => false,
    }
}

fn holds_any_bound_effects(checker: &Checker, types: &[Type], callee_index: i32) -> bool {
    types
        .iter()
        .any(|ty| holds_bound_effects(checker, ty, callee_index))
}

fn bind_result_type(checker: &mut Checker, node_id: NodeId, callee_index: i32, ty: &Type) -> Type {
    if !holds_bound_effects(checker, ty, callee_index) {
        return ty.clone();
    }
    match ty {
        Type::TGenerator(gen_ty) => {
            let new_element = bind_result_type(checker, node_id, callee_index, &gen_ty.element);
            if gen_ty.binder != callee_index {
                return Type::TGenerator(Arc::new(GeneratorType {
                    element: new_element,
                    effects: gen_ty.effects.clone(),
                    binder: gen_ty.binder,
                    origin: gen_ty.origin,
                    input: gen_ty.input.clone(),
                }));
            }
            checker.bound_generators.push(Vec::new());
            checker.bound_call_ids.push(node_id);
            checker.bound_names.push(gen_ty.effects.to_vec());
            Type::TGenerator(Arc::new(GeneratorType {
                element: new_element,
                effects: Box::default(),
                binder: checker.function_index,
                origin: -1 - checker.bound_generators.len(),
                input: gen_ty.input.clone(),
            }))
        }
        Type::TAsyncGenerator(stream_ty) => {
            let new_element = bind_result_type(checker, node_id, callee_index, &stream_ty.element);
            if stream_ty.binder != callee_index {
                return Type::TAsyncGenerator(Arc::new(AsyncGeneratorType {
                    element: new_element,
                    effects: stream_ty.effects.clone(),
                    binder: stream_ty.binder,
                    origin: stream_ty.origin,
                }));
            }
            checker.bound_generators.push(Vec::new());
            checker.bound_call_ids.push(node_id);
            checker.bound_names.push(stream_ty.effects.to_vec());
            Type::TAsyncGenerator(Arc::new(AsyncGeneratorType {
                element: new_element,
                effects: Box::default(),
                binder: checker.function_index,
                origin: -1 - checker.bound_generators.len(),
            }))
        }
        Type::TFunc(func_ty) => {
            checker.bound_generators.push(Vec::new());
            checker.bound_call_ids.push(node_id);
            checker.bound_names.push(func_ty.effects.to_vec());
            let slot = -1 - checker.bound_generators.len();
            intern_composite(
                checker,
                Type::TFunc(Arc::new(FuncType {
                    parameters: func_ty.parameters.clone(),
                    result: func_ty.result.clone(),
                    effects: Box::default(),
                    binder: slot,
                    shared: func_ty.shared,
                })),
            )
        }
        Type::TArray(element) => {
            let new_element = bind_result_type(checker, node_id, callee_index, element);
            intern_composite(checker, Type::TArray(Arc::new(new_element)))
        }
        Type::TBox(element) => {
            let new_element = bind_result_type(checker, node_id, callee_index, element);
            intern_composite(checker, Type::TBox(Arc::new(new_element)))
        }
        Type::TAsync(value) => {
            let new_value = bind_result_type(checker, node_id, callee_index, value);
            intern_composite(checker, Type::TAsync(Arc::new(new_value)))
        }
        Type::TFixedArray(pair) => {
            let new_element = bind_result_type(checker, node_id, callee_index, &pair.0);
            intern_composite(
                checker,
                Type::TFixedArray(Arc::new((new_element, pair.1.clone()))),
            )
        }
        Type::TMap(pair) => {
            let new_key = bind_result_type(checker, node_id, callee_index, &pair.0);
            let new_value = bind_result_type(checker, node_id, callee_index, &pair.1);
            intern_composite(checker, Type::TMap(Arc::new((new_key, new_value))))
        }
        Type::TStruct(index) => {
            let info = checker.structs[*index].clone();
            let arguments = bind_result_types(checker, node_id, callee_index, &info.arguments);
            if info.tuple {
                find_tuple_type(checker, arguments)
            } else {
                instantiate(checker, info.generic, arguments)
            }
        }
        Type::TEnum(index) => {
            let info = checker.enums[*index].clone();
            let arguments = bind_result_types(checker, node_id, callee_index, &info.arguments);
            instantiate(checker, info.generic, arguments)
        }
        _ => ty.clone(),
    }
}

fn bind_result_types(
    checker: &mut Checker,
    node_id: NodeId,
    callee_index: i32,
    types: &[Type],
) -> Vec<Type> {
    types
        .iter()
        .map(|ty| bind_result_type(checker, node_id, callee_index, ty))
        .collect()
}

/// Rejects returning or escaping a `mutable` function parameter
pub fn check_no_mutable_escape(checker: &mut Checker, arena: &AstArena, value: ExprId) {
    if let Expr::Ident { pos, name, .. } = &arena[value] {
        let index = find_local(checker, name);
        if index >= 0 {
            let local = get_local(checker, index);
            if local.is_mutable && local.param {
                report_error(
                    checker,
                    *pos,
                    "E0915",
                    &format!(
                        "mutable parameter {} cannot be returned or stored; copy it first with `copy({name})`",
                        quote_go(name)
                    ),
                );
            } else if local.binding == BindingKind::Reference {
                report_error(
                    checker,
                    *pos,
                    "E0915",
                    &format!(
                        "loop element {} is changed in place, so it cannot be returned or stored; copy it first with `copy({name})`",
                        quote_go(name)
                    ),
                );
            }
        }
    }
}

/// Checks that `got` satisfies expected type `want`, reporting a mismatch otherwise
pub fn expect_type(checker: &mut Checker, pos: Pos, want: Option<&Type>, got: &Type) {
    let Some(expected) = want else {
        return;
    };
    if let (Type::TGenerator(want_gen), Type::TGenerator(got_gen)) = (expected, got)
        && want_gen.element == got_gen.element
        && want_gen.input == got_gen.input
    {
        expect_generator(
            checker,
            pos,
            expected,
            want_gen.binder,
            want_gen.origin != -1 || got_gen.origin != -1,
            got,
        );
        return;
    }
    if let (Type::TAsyncGenerator(want_stream), Type::TAsyncGenerator(got_stream)) = (expected, got)
        && want_stream.element == got_stream.element
    {
        expect_generator(
            checker,
            pos,
            expected,
            want_stream.binder,
            want_stream.origin != -1 || got_stream.origin != -1,
            got,
        );
        return;
    }
    if let (Type::TFunc(want_fn), Type::TFunc(got_fn)) = (expected, got) {
        if want_fn.parameters == got_fn.parameters && want_fn.result == got_fn.result {
            if got_fn.shared >= 0
                && got_fn.shared != want_fn.shared
                && can_share_type(checker, &got_fn.result)
            {
                report_shared_slot(checker, pos, expected, got_fn.shared);
                return;
            }
            record_function_store(checker, pos, expected, want_fn.binder, got);
            return;
        }
        if want_fn.parameters == got_fn.parameters
            && same_generator_shape(checker, &want_fn.result, &got_fn.result)
        {
            check_generator_result(checker, pos, &want_fn.result, &got_fn.result);
            record_function_store(checker, pos, expected, want_fn.binder, got);
            return;
        }
    }
    if expected != got && fits_generator_effects(checker, pos, expected, got) {
        return;
    }
    if expected != got {
        if *got == Type::TVoid && has_error_at(checker, pos) {
            return;
        }
        let message = format!(
            "expected {}, found {}",
            describe_type(checker, expected, got),
            describe_type(checker, got, expected)
        );
        report_error(checker, pos, "E0119", &message);
    }
}

fn report_shared_slot(checker: &mut Checker, pos: Pos, expected: &Type, shared: i32) {
    let message = format!(
        "this function's result shares its parameter {}, but the expected type {} has no matching from; add `from` naming that parameter to the expected type",
        shared + 1,
        type_string(checker, expected)
    );
    let fixes = build_shared_slot_fix(checker, expected, shared);
    report_error_fix(checker, pos, "E0977", fixes, &message);
}

fn build_shared_slot_fix(checker: &Checker, expected: &Type, shared: i32) -> Vec<Fix> {
    let mut found = Vec::new();
    if let Some(written) = checker.written_function_types.get(&type_key(expected)) {
        for site in written {
            if site.scope == checker.current {
                found.push(&site.ty);
            }
        }
    }
    let Ok(shared_slot) = usize::try_from(shared) else {
        return Vec::new();
    };
    if found.len() != 1 || shared_slot >= found[0].arguments.len() {
        return Vec::new();
    }
    let ty = found[0];
    let Some(boxed) = &ty.result else {
        return Vec::new();
    };
    let Some(&end) = checker.scopes[checker.current]
        .facts
        .result_ends
        .get(&boxed.pos)
    else {
        return Vec::new();
    };
    let mut name = ty
        .parameter_names
        .get(shared_slot)
        .map_or("", SmolStr::as_str)
        .to_owned();
    let mut edits = Vec::new();
    if name.is_empty() {
        if ty
            .parameter_names
            .iter()
            .any(|written| written.as_str() == "source")
        {
            return Vec::new();
        }
        "source".clone_into(&mut name);
        edits.push(insert_at(
            ty.arguments[shared_slot].pos,
            format!("{name}: "),
        ));
    }
    edits.push(insert_at(end, format!(" from {name}")));
    vec![create_fix(
        format!("add from {name} to the expected type"),
        edits,
    )]
}

fn same_generator_shape(checker: &Checker, want: &Type, got: &Type) -> bool {
    let mut wants = Vec::new();
    let mut gots = Vec::new();
    collect_generator_pairs(checker, want, got, &mut wants, &mut gots)
}

fn fits_generator_effects(checker: &mut Checker, pos: Pos, want: &Type, got: &Type) -> bool {
    let mut wants = Vec::new();
    let mut gots = Vec::new();
    if !collect_generator_pairs(checker, want, got, &mut wants, &mut gots) {
        return false;
    }
    for (want_gen, got_gen) in wants.iter().zip(&gots) {
        check_generator_result(checker, pos, want_gen, got_gen);
    }
    true
}

fn check_generator_result(checker: &mut Checker, pos: Pos, want: &Type, got: &Type) {
    if let (Type::TGenerator(want_gen), Type::TGenerator(got_gen)) = (want, got) {
        expect_generator(
            checker,
            pos,
            want,
            want_gen.binder,
            want_gen.origin != -1 || got_gen.origin != -1,
            got,
        );
    }
    if let (Type::TAsyncGenerator(want_stream), Type::TAsyncGenerator(got_stream)) = (want, got) {
        expect_generator(
            checker,
            pos,
            want,
            want_stream.binder,
            want_stream.origin != -1 || got_stream.origin != -1,
            got,
        );
    }
}

fn record_function_store(
    checker: &mut Checker,
    pos: Pos,
    want: &Type,
    want_binder: i32,
    got: &Type,
) {
    if checker.loose_functions || (want_binder >= 0 && want_binder != checker.function_index) {
        return;
    }
    let file = checker
        .scopes
        .get(checker.current)
        .map_or("", |scope| scope.file.as_str())
        .to_owned();
    let body = checker.body;
    checker.function_stores.push(FunctionStore {
        pos,
        file,
        body,
        want: want.clone(),
        got: got.clone(),
    });
}

fn expect_generator(
    checker: &mut Checker,
    pos: Pos,
    want: &Type,
    want_binder: i32,
    inferred: bool,
    got: &Type,
) {
    if want_binder >= 0 && want_binder != checker.function_index {
        return;
    }
    if inferred {
        let file = checker
            .scopes
            .get(checker.current)
            .map_or("", |scope| scope.file.as_str())
            .to_owned();
        checker.generator_uses.push(GeneratorUse {
            pos,
            file,
            want: want.clone(),
            got: got.clone(),
        });
        return;
    }
    if generator_use_fails(checker, want, got) {
        let message = format!(
            "expected {}, found {}",
            describe_type(checker, want, got),
            describe_type(checker, got, want)
        );
        report_error(checker, pos, "E0119", &message);
    }
}

fn check_int_literal(
    checker: &mut Checker,
    node_id: NodeId,
    pos: Pos,
    text: &str,
    want: Option<&Type>,
) -> Type {
    let literal_type = want
        .filter(|wanted| is_sized_integer(wanted))
        .cloned()
        .unwrap_or(Type::TInt);
    let negated = checker.negated_literal_id == node_id;
    if literal_type == Type::TInt {
        if !int_literal_fits(text) {
            report_error(
                checker,
                pos,
                "E0200",
                &format!("integer literal {text} does not fit in int"),
            );
        }
        return literal_type;
    }
    if !sized_literal_fits(text, &literal_type, negated) {
        let shown = if negated {
            format!("-{text}")
        } else {
            text.to_owned()
        };
        let name = type_string(checker, &literal_type);
        report_error(
            checker,
            pos,
            "E0294",
            &format!("integer literal {shown} does not fit in {name}"),
        );
    }
    literal_type
}

fn check_float_literal(checker: &mut Checker, pos: Pos, text: &str, want: Option<&Type>) -> Type {
    if matches!(want, Some(Type::TF32)) {
        if !f32_literal_fits(text) {
            report_error(
                checker,
                pos,
                "E0297",
                &format!("float literal {text} does not fit in f32"),
            );
        }
        return Type::TF32;
    }
    Type::TF64
}

fn f32_literal_fits(text: &str) -> bool {
    let cleaned = text.replace('_', "").replace('E', "e");
    let (mantissa, mut exponent_text) =
        cleaned.find('e').map_or((cleaned.as_str(), ""), |marker| {
            (&cleaned[..marker], &cleaned[marker + 1..])
        });
    let mut exponent_negative = false;
    if let Some(rest) = exponent_text.strip_prefix('-') {
        exponent_negative = true;
        exponent_text = rest;
    } else if let Some(rest) = exponent_text.strip_prefix('+') {
        exponent_text = rest;
    }
    let mut exponent = if exponent_text.is_empty() {
        0
    } else if let Ok(value) = exponent_text.parse::<i64>() {
        value
    } else {
        return exponent_negative;
    };
    if exponent_negative {
        exponent = -exponent;
    }
    let (whole_part, fraction_part) = mantissa.find('.').map_or((mantissa, ""), |point| {
        (&mantissa[..point], &mantissa[point + 1..])
    });
    let all_digits = format!("{whole_part}{fraction_part}");
    let digits = all_digits.trim_start_matches('0');
    if digits.is_empty() {
        return true;
    }
    let magnitude = i64::try_from(whole_part.len()).unwrap_or(i64::MAX)
        - i64::try_from(all_digits.len() - digits.len()).unwrap_or(0)
        + exponent;
    if magnitude != 39 {
        return magnitude < 39;
    }
    let mut padded = digits.to_owned();
    while padded.len() < 17 {
        padded.push('0');
    }
    &padded[..17] < "34028235677973366"
}

const fn sized_maximum(ty: &Type) -> i64 {
    match ty {
        Type::TI8 => 127,
        Type::TI16 => 32_767,
        Type::TI32 => 2_147_483_647,
        Type::TU8 => 255,
        Type::TU16 => 65_535,
        _ => 4_294_967_295,
    }
}

fn sized_literal_fits(text: &str, ty: &Type, negated: bool) -> bool {
    if text.contains('_') && !underscores_fit(text) {
        return false;
    }
    let (base, digits) = split_int_literal(text);
    let significant = digits.trim_start_matches('0');
    if significant.is_empty() {
        return true;
    }
    if negated && is_unsigned_integer(ty) {
        return false;
    }
    if *ty == Type::TU64 {
        return fits_u64(base, significant);
    }
    if let Ok(value) = i64::from_str_radix(significant, base) {
        let limit = sized_maximum(ty) + i64::from(negated);
        return value <= limit;
    }
    false
}

fn fits_u64(base: u32, significant: &str) -> bool {
    let length = significant.len();
    match base {
        10 => {
            if length == 20 {
                significant <= "18446744073709551615"
            } else {
                length < 20
            }
        }
        16 => length <= 16,
        2 => length <= 64,
        _ => {
            if length == 22 {
                significant.starts_with('0') || significant.starts_with('1')
            } else {
                length < 22
            }
        }
    }
}

fn int_literal_fits(text: &str) -> bool {
    let (base, digits) = match text.as_bytes() {
        [b'0', b'x' | b'X', _, ..] => (16, &text[2..]),
        [b'0', b'b' | b'B', _, ..] => (2, &text[2..]),
        [b'0', b'o' | b'O', _, ..] => (8, &text[2..]),
        [b'0', ..] => (8, &text[1..]),
        _ => (10, text),
    };
    let plain = digits.replace('_', "");
    if !plain.is_empty() && i64::from_str_radix(&plain, base).is_err() {
        return false;
    }
    if text.contains('_') {
        return underscores_fit(text);
    }
    true
}

const fn underscores_fit(text: &str) -> bool {
    let bytes = text.as_bytes();
    let mut saw = b'^';
    let mut index = 0;
    let mut hex = false;
    if bytes.len() >= 2 && bytes[0] == b'0' {
        let mark = bytes[1];
        if matches!(mark, b'b' | b'B' | b'o' | b'O' | b'x' | b'X') {
            index = 2;
            saw = b'0';
            hex = matches!(mark, b'x' | b'X');
        }
    }
    while index < bytes.len() {
        let character = bytes[index];
        index += 1;
        let is_digit = character.is_ascii_digit();
        let is_hex = hex && character.is_ascii_hexdigit();
        if is_digit || is_hex {
            saw = b'0';
            continue;
        }
        if character == b'_' {
            if saw != b'0' {
                return false;
            }
            saw = b'_';
            continue;
        }
        if saw == b'_' {
            return false;
        }
        saw = b'!';
    }
    saw != b'_'
}

fn check_template(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    parts: &[ExprId],
) -> Type {
    for &part in parts {
        let part_type = check_expression(checker, walker, arena, part, Some(&Type::TStr));
        if part_type != Type::TStr {
            let text = type_string(checker, &part_type);
            report_error(
                checker,
                get_expression_pos(arena, part),
                "E0201",
                &format!(
                    "a template string part must be a string, found {text}; convert it, for example with Int.toString"
                ),
            );
        }
    }
    Type::TStr
}

fn check_name(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    node_id: NodeId,
    pos: Pos,
    name: &str,
    want: Option<&Type>,
) -> Type {
    let local = find_local(checker, name);
    if local >= 0 {
        let body = checker.body;
        checker.bodies[body].locals[local].used = true;
        set_ref(checker, node_id, BodyRef::Local(local));
        use_local(checker, node_id, pos, local);
        return get_local(checker, local).local_type.clone();
    }
    if check_constant_name(checker, node_id, name) {
        return Type::TInt;
    }
    let scope = checker.current;
    if let Some(&index) = checker.scopes[scope].consts.get(name) {
        set_ref(checker, node_id, BodyRef::Const(index));
        return check_const_type(checker, walker, index, pos);
    }
    if let Some(&builtin) = checker.scopes[scope].imported.get(name) {
        return check_std_function_value(checker, node_id, pos, name, builtin);
    }
    if let Some(&func_index) = checker.scopes[scope].functions.get(name) {
        check_regex_checked_use(checker, pos, func_index, "", name, false);
        return check_function_value(checker, node_id, pos, func_index, want);
    }
    if let Some(constructor_type) =
        walker.check_constructor_name(checker, node_id, pos, "", name, want)
    {
        return constructor_type;
    }
    if checker.scopes[scope].modules.contains_key(name) {
        report_error(checker, pos, "E0202", "a module is not a value");
        return Type::TVoid;
    }
    if let Some(&prelude_builtin) = checker.registry.prelude.get(name) {
        return check_prelude_function_value(checker, pos, name, prelude_builtin);
    }
    report_error(
        checker,
        pos,
        "E0203",
        &format!("unknown name {}", quote_go(name)),
    );
    Type::TVoid
}

/// Returns whether `name` names a concrete or generic enum in the current scope
#[must_use]
pub fn is_enum_name(checker: &Checker, name: &str) -> bool {
    let scope = &checker.scopes[checker.current];
    if matches!(scope.types.get(name), Some(Type::TEnum(_))) {
        return true;
    }
    scope
        .generics
        .get(name)
        .is_some_and(|&generic| !checker.generics[generic].is_struct)
}

fn is_missing_import(checker: &Checker, name: &str) -> bool {
    let scope = &checker.scopes[checker.current];
    if scope.modules.contains_key(name) {
        return false;
    }
    if (name == "Box" || name == "Map")
        && (scope.types.contains_key(name) || scope.generics.contains_key(name))
    {
        return false;
    }
    is_namespace_name(name)
}

/// Reports a missing std namespace import for `namespace.name`, returning whether one was reported
pub fn report_missing_import(checker: &mut Checker, pos: Pos, namespace: &str, name: &str) -> bool {
    if !is_missing_import(checker, namespace) {
        return false;
    }
    let (path, plural) =
        find_namespace(namespace).map_or(("", ""), |found| (found.path, found.plural));
    let alias = find_alias(checker, path);
    let namespace_end = move_column(pos, i32::try_from(namespace.chars().count()).unwrap_or(0));
    if !alias.is_empty() {
        report_error_fix(
            checker,
            pos,
            "E0914",
            vec![create_fix(
                format!("call {alias}.{name}"),
                vec![create_edit(pos, namespace_end, alias.clone())],
            )],
            &format!(
                "{namespace}.{name} names a type; this module imports {} as {alias}",
                quote_go(path)
            ),
        );
        return true;
    }
    let mut import_fix = build_import_fix(checker, plural, path);
    import_fix
        .edits
        .push(create_edit(pos, namespace_end, plural));
    report_error_fix(
        checker,
        pos,
        "E0908",
        vec![import_fix],
        &format!(
            "{namespace}.{name} needs an import; add `import * as {plural} from {}`",
            quote_go(path)
        ),
    );
    true
}

/// Returns the lexicographically first import alias bound to `path`, or empty if not imported
#[must_use]
pub fn find_alias(checker: &Checker, path: &str) -> String {
    let mut best = String::new();
    for (alias, alias_path) in &checker.scopes[checker.current].modules {
        if alias_path == path && (best.is_empty() || alias.as_str() < best.as_str()) {
            best = alias.to_string();
        }
    }
    best
}

/// Resolves a module-qualified enum reference expression to its written name, or empty
pub fn find_module_enum(checker: &mut Checker, arena: &AstArena, target: ExprId) -> String {
    let Expr::FieldExpr {
        target: inner,
        name: enum_name,
        ..
    } = &arena[target]
    else {
        return String::new();
    };
    let Expr::Ident {
        id: alias_id,
        name: alias,
        ..
    } = &arena[*inner]
    else {
        return String::new();
    };
    let scope = &checker.scopes[checker.current];
    if find_local(checker, alias) >= 0 || scope.consts.contains_key(alias) {
        return String::new();
    }
    let Some(path) = scope.modules.get(alias).cloned() else {
        return String::new();
    };
    let module_scope = source_scope(checker, &path);
    if module_scope < 0 || !exports_enum(checker, module_scope, enum_name) {
        return String::new();
    }
    let target_scope = &checker.scopes[module_scope];
    let is_enum = if matches!(target_scope.types.get(enum_name), Some(Type::TEnum(_))) {
        true
    } else if let Some(&generic) = target_scope.generics.get(enum_name) {
        !checker.generics[generic].is_struct
    } else {
        false
    };
    if is_enum {
        set_node_type(checker, *alias_id, Type::TModule(Box::new(path)));
        return format!("{alias}.{enum_name}");
    }
    String::new()
}

fn exports_enum(checker: &Checker, scope: i32, name: &str) -> bool {
    checker.scopes[scope]
        .exports
        .get(name)
        .is_some_and(|&index| {
            matches!(
                checker.scopes[scope].declarations[index],
                Decl::Enum(_) | Decl::Alias(_)
            )
        })
}

fn find_module_const(checker: &mut Checker, module_scope: i32, name: &str) -> i32 {
    let mut found = None;
    for declaration in checker.scopes[module_scope].declarations.iter() {
        if let Decl::Const(const_decl) = declaration
            && const_decl.name == name
        {
            found = Some(Arc::clone(const_decl));
        }
    }
    found.map_or(-1, |const_decl| {
        find_const_info(checker, module_scope, &const_decl)
    })
}

/// Finds or registers the [`ConstInfo`] index for `const_decl` in `scope`
pub fn find_const_info(checker: &mut Checker, scope: i32, const_decl: &ConstDecl) -> i32 {
    for (index, info) in checker.consts.iter().enumerate() {
        if info.scope == scope && info.declaration.pos == const_decl.pos {
            return i32::try_from(index).unwrap_or(-1);
        }
    }
    checker.consts.push(ConstInfo {
        name: const_decl.name.clone(),
        module: checker.scopes[scope].path.clone(),
        scope,
        declaration: Arc::new(const_decl.clone()),
        declared_type: None,
        state: CONST_NEW,
        value_type: None,
    })
}

#[expect(clippy::too_many_arguments, reason = "matches checkField signature")]
fn check_field(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    node_id: NodeId,
    pos: Pos,
    target: ExprId,
    name: &str,
    want: Option<&Type>,
) -> Type {
    let scope = checker.current;
    if let Expr::Ident {
        id: target_id,
        name: alias,
        ..
    } = &arena[target]
        && find_local(checker, alias) < 0
    {
        if let Some(path) = checker.scopes[scope].modules.get(alias).cloned() {
            let module_scope = member_scope(checker, &path);
            if module_scope >= 0 {
                if let Some(&export_index) = checker.scopes[module_scope].exports.get(name)
                    && let Decl::Func(func_decl) =
                        &checker.scopes[module_scope].declarations[export_index]
                {
                    let func_index = find_module_function(checker, module_scope, func_decl);
                    if func_index >= 0 {
                        set_node_type(checker, *target_id, Type::TModule(Box::new(path)));
                        check_regex_checked_use(checker, pos, func_index, alias, name, false);
                        return check_function_value(checker, node_id, pos, func_index, want);
                    }
                }
                let index = find_module_const(checker, module_scope, name);
                if index >= 0 {
                    if exported(checker, pos, module_scope, name).is_none() {
                        return Type::TVoid;
                    }
                    set_node_type(checker, *target_id, Type::TModule(Box::new(path)));
                    set_ref(checker, node_id, BodyRef::Const(index));
                    return check_const_type(checker, walker, index, pos);
                }
            }
            if let Some(&builtin) = checker
                .registry
                .modules
                .get(&path)
                .and_then(|std_module| std_module.functions.get(name))
            {
                set_node_type(checker, *target_id, Type::TModule(Box::new(path)));
                return check_std_function_value(
                    checker,
                    node_id,
                    pos,
                    &format!("{alias}.{name}"),
                    builtin,
                );
            }
        }
        if is_enum_name(checker, alias) {
            return check_constructor_field(checker, walker, node_id, pos, alias, name, want);
        }
    }
    let module_enum = find_module_enum(checker, arena, target);
    if !module_enum.is_empty() {
        return check_constructor_field(checker, walker, node_id, pos, &module_enum, name, want);
    }
    if let Expr::Ident {
        pos: alias_pos,
        name: alias,
        ..
    } = &arena[target]
        && find_local(checker, alias) < 0
        && !checker.scopes[scope].consts.contains_key(alias)
        && report_missing_import(checker, *alias_pos, alias, name)
    {
        return Type::TVoid;
    }

    let target_type = check_expression(checker, walker, arena, target, None);
    match &target_type {
        Type::TStruct(index) => {
            let field_index = find_field(&checker.structs[*index].fields, name);
            let text = type_string(checker, &target_type);
            let Ok(field_slot) = usize::try_from(field_index) else {
                report_error(
                    checker,
                    pos,
                    "E0204",
                    &format!("struct {text} has no field {}", quote_go(name)),
                );
                return Type::TVoid;
            };
            if is_hidden_struct(checker, *index) {
                let module = &checker.structs[*index].module;
                report_error(
                    checker,
                    pos,
                    "E0235",
                    &format!(
                        "cannot read field {} of {text}: it is an opaque struct of module {}",
                        quote_go(name),
                        quote_go(module)
                    ),
                );
            }
            return checker.structs[*index].fields[field_slot].ty.clone();
        }
        Type::TEnum(enum_index) => {
            let mut variant_index = -1;
            let local = find_narrowable(checker, arena, target);
            if local >= 0 && !is_captured_by_arrow(checker, local) {
                variant_index = find_narrowed(checker, local);
            }
            let Ok(variant_slot) = usize::try_from(variant_index) else {
                let text = type_string(checker, &target_type);
                report_error(
                    checker,
                    pos,
                    "E0205",
                    &format!(
                        "this {text} may hold any of its variants; check it with `is` or `match` before reading {}",
                        quote_go(name)
                    ),
                );
                return Type::TVoid;
            };
            let variant = checker.enums[*enum_index].variants[variant_slot].clone();
            let field_index = find_field(&variant.fields, name);
            let Ok(field_slot) = usize::try_from(field_index) else {
                report_error(
                    checker,
                    pos,
                    "E0206",
                    &format!("{} has no field {}", variant.name, quote_go(name)),
                );
                return Type::TVoid;
            };
            set_ref(
                checker,
                node_id,
                BodyRef::Narrow(*enum_index, variant_index),
            );
            return variant.fields[field_slot].ty.clone();
        }
        Type::TBox(element) => {
            if name != "value" {
                let text = type_string(checker, &target_type);
                report_error(
                    checker,
                    pos,
                    "E0207",
                    &format!("{text} has one field, value"),
                );
                return Type::TVoid;
            }
            return (**element).clone();
        }
        _ => {}
    }
    let text = type_string(checker, &target_type);
    if name == "length" && has_no_fields(&target_type) {
        let length_fixes = build_length_fix(checker, arena, pos, target, &target_type);
        report_error_fix(
            checker,
            pos,
            "E0208",
            length_fixes,
            "there is no .length; use Array.length(x) or Str.length(x)",
        );
    } else {
        report_error(checker, pos, "E0209", &format!("{text} has no fields"));
    }
    Type::TVoid
}

fn build_length_fix(
    checker: &Checker,
    arena: &AstArena,
    pos: Pos,
    target: ExprId,
    target_type: &Type,
) -> Vec<Fix> {
    let Expr::Ident {
        name: target_name, ..
    } = &arena[target]
    else {
        return Vec::new();
    };
    let target_pos = get_expression_pos(arena, target);
    let dot = Pos {
        line: pos.line,
        column: pos.column - 1,
    };
    let target_chars = i32::try_from(target_name.chars().count()).unwrap_or(0);
    if target_pos.line != dot.line || target_pos.column + target_chars != dot.column {
        return Vec::new();
    }
    let (namespace, path, function_name) = match target_type {
        Type::TArray(_) => ("Arrays", "std/array", "length"),
        Type::TMap(_) => ("Maps", "std/map", "size"),
        Type::TStr => ("Str", "std/string", "length"),
        _ => return Vec::new(),
    };
    let end = move_column(pos, 6);
    let have = find_alias(checker, path);
    if !have.is_empty() {
        let edit = create_edit(
            target_pos,
            end,
            format!("{have}.{function_name}({target_name})"),
        );
        return vec![create_fix(
            format!("call {have}.{function_name}"),
            vec![edit],
        )];
    }
    let edit = create_edit(
        target_pos,
        end,
        format!("{namespace}.{function_name}({target_name})"),
    );
    let mut edits = build_import_fix(checker, namespace, path).edits;
    edits.truncate(1);
    edits.push(edit);
    vec![create_fix(
        format!("call {namespace}.{function_name}"),
        edits,
    )]
}

fn check_constructor_field(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    node_id: NodeId,
    pos: Pos,
    enum_name: &str,
    name: &str,
    want: Option<&Type>,
) -> Type {
    walker
        .check_constructor_name(checker, node_id, pos, enum_name, name, want)
        .unwrap_or(Type::TVoid)
}

const fn has_no_fields(fields_type: &Type) -> bool {
    matches!(
        fields_type,
        Type::TArray(_)
            | Type::TMap(_)
            | Type::TInt
            | Type::TI8
            | Type::TI16
            | Type::TI32
            | Type::TU8
            | Type::TU16
            | Type::TU32
            | Type::TU64
            | Type::TF64
            | Type::TF32
            | Type::TBool
            | Type::TChar
            | Type::TStr
            | Type::TBytes
            | Type::TVoid
            | Type::TStringBuilder
            | Type::THandle
            | Type::TSync
    )
}

/// Returns the index of `name` in `fields`, or `-1` if absent
#[must_use]
pub fn find_field(fields: &[Field], name: &str) -> i32 {
    for (index, field) in fields.iter().enumerate() {
        if field.name == name {
            return i32::try_from(index).unwrap_or(-1);
        }
    }
    -1
}

/// Returns whether struct `index` is opaque and declared outside the current module
#[must_use]
pub fn is_hidden_struct(checker: &Checker, index: i32) -> bool {
    let info = &checker.structs[index];
    info.opaque && info.module != checker.scopes[checker.current].path
}

fn check_index(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    node_id: NodeId,
    pos: Pos,
    target: ExprId,
    index: ExprId,
) -> Type {
    let target_type = check_expression(checker, walker, arena, target, None);
    if let Type::TMap(pair) = &target_type {
        return walker.check_map_index(checker, arena, node_id, index, &pair.0, &pair.1);
    }
    let index_type = check_expression(checker, walker, arena, index, Some(&Type::TInt));
    expect_type(
        checker,
        get_expression_pos(arena, index),
        Some(&Type::TInt),
        &index_type,
    );
    match &target_type {
        Type::TArray(element) => (**element).clone(),
        Type::TFixedArray(pair) => {
            if index_type == Type::TInt {
                check_fixed_index(checker, arena, &target_type, index);
            }
            pair.0.clone()
        }
        Type::TVector(lane, _) => {
            if checker.assigning_id == node_id {
                report_lane_write(checker, pos, &target_type);
            } else if index_type == Type::TInt {
                check_fixed_index(checker, arena, &target_type, index);
            }
            (**lane).clone()
        }
        Type::TStruct(struct_index) if checker.structs[*struct_index].tuple => check_tuple_index(
            checker,
            arena,
            node_id,
            pos,
            &target_type,
            *struct_index,
            index,
        ),
        _ => {
            let text = type_string(checker, &target_type);
            report_error(
                checker,
                pos,
                "E0210",
                &format!("only arrays can be indexed, found {text}"),
            );
            Type::TVoid
        }
    }
}

fn check_tuple_index(
    checker: &mut Checker,
    arena: &AstArena,
    node_id: NodeId,
    pos: Pos,
    tuple_type: &Type,
    struct_index: i32,
    index: ExprId,
) -> Type {
    let Some(value) = find_typed_constant(checker, arena, index, &Type::TInt) else {
        report_error(
            checker,
            pos,
            "E1010",
            "a tuple index must be a constant integer; use a pattern such as `const #[first, second] = pair` to read the elements",
        );
        return Type::TVoid;
    };
    let fields = &checker.structs[struct_index].fields;
    let count = fields.len();
    if let Ok(slot) = usize::try_from(value)
        && slot < count
    {
        let body = checker.body;
        if let Ok(slot_i32) = i32::try_from(slot) {
            checker.bodies[body].tuple_indexes.insert(node_id, slot_i32);
        }
        return fields[slot].ty.clone();
    }
    let shown = type_string(checker, tuple_type);
    report_error(
        checker,
        pos,
        "E1011",
        &format!(
            "index {value} is out of range for {shown}, whose indexes are 0 to {}",
            count - 1
        ),
    );
    Type::TVoid
}

fn check_unary(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    operator: &str,
    operand: ExprId,
    want: Option<&Type>,
) -> Type {
    let negated_literal = if operator == "-"
        && let Expr::IntLit { id, .. } = &arena[operand]
    {
        checker.negated_literal_id = *id;
        true
    } else {
        false
    };
    let operand_type = check_expression(checker, walker, arena, operand, want);
    checker.negated_literal_id = -1;
    if is_vector(&operand_type) && operator != "!" {
        check_vector_unary(checker, pos, operator, &operand_type);
        return operand_type;
    }
    match operator {
        "-" => {
            if !is_numeric(&operand_type) {
                let text = type_string(checker, &operand_type);
                report_error(
                    checker,
                    pos,
                    "E0211",
                    &format!("- needs a number, found {text}"),
                );
            } else if is_unsigned_integer(&operand_type) && !negated_literal {
                let text = type_string(checker, &operand_type);
                report_error(
                    checker,
                    pos,
                    "E0296",
                    &format!("- cannot negate {text}, which is unsigned"),
                );
            }
        }
        "!" => expect_type(checker, pos, Some(&Type::TBool), &operand_type),
        "~" if !is_integer(&operand_type) => {
            expect_type(checker, pos, Some(&Type::TInt), &operand_type);
        }
        _ => {}
    }
    operand_type
}

fn collect_concat_leaves(
    checker: &Checker,
    arena: &AstArena,
    expr_id: ExprId,
    leaves: &mut Vec<ExprId>,
) -> bool {
    let mut rights = Vec::new();
    let mut current = expr_id;
    while let Expr::BinaryExpr {
        operator,
        left,
        right,
        ..
    } = &arena[current]
    {
        if operator != "+" {
            return false;
        }
        rights.push(*right);
        current = *left;
    }
    if !collect_concat_leaf(checker, arena, current, leaves) {
        return false;
    }
    for &right in rights.iter().rev() {
        if !collect_concat_leaves(checker, arena, right, leaves) {
            return false;
        }
    }
    true
}

fn collect_concat_leaf(
    checker: &Checker,
    arena: &AstArena,
    expr_id: ExprId,
    leaves: &mut Vec<ExprId>,
) -> bool {
    match &arena[expr_id] {
        Expr::Ident { id, .. } => {
            leaves.push(expr_id);
            matches!(get_node_type(checker, *id), Some(Type::TStr))
        }
        Expr::StringLit { .. } => {
            leaves.push(expr_id);
            true
        }
        _ => false,
    }
}

fn find_leaf_end(arena: &AstArena, last: ExprId) -> Option<Pos> {
    match &arena[last] {
        Expr::Ident { pos, name, .. } => Some(move_column(
            *pos,
            i32::try_from(name.chars().count()).unwrap_or(0),
        )),
        Expr::StringLit { end, .. } => Some(*end),
        _ => None,
    }
}

fn build_concat_fix(
    checker: &Checker,
    arena: &AstArena,
    operator: &str,
    left: ExprId,
    right: ExprId,
) -> Vec<Fix> {
    if operator != "+" {
        return Vec::new();
    }
    let mut leaves = Vec::new();
    if !collect_concat_leaves(checker, arena, left, &mut leaves)
        || !collect_concat_leaves(checker, arena, right, &mut leaves)
    {
        return Vec::new();
    }
    let mut builder = String::from("`");
    for &leaf in &leaves {
        if let Expr::Ident { name, .. } = &arena[leaf] {
            builder.push_str("${");
            builder.push_str(name);
            builder.push('}');
        } else if let Expr::StringLit { value, .. } = &arena[leaf] {
            let Some(escaped) = build_template_escape(value) else {
                return Vec::new();
            };
            builder.push_str(&escaped);
        }
    }
    builder.push('`');
    let start = get_expression_pos(arena, leaves[0]);
    let last = leaves[leaves.len() - 1];
    let end = find_leaf_end(arena, last).unwrap_or(start);
    vec![create_fix(
        "join the strings with a template string",
        vec![create_edit(start, end, builder)],
    )]
}

fn is_comparison(operator: &str) -> bool {
    matches!(operator, "==" | "!=" | "<" | "<=" | ">" | ">=")
}

fn is_number_literal(arena: &AstArena, expr_id: ExprId) -> bool {
    match &arena[expr_id] {
        Expr::IntLit { .. } | Expr::FloatLit { .. } => true,
        Expr::UnaryExpr {
            operator, operand, ..
        } => {
            operator == "-"
                && matches!(
                    &arena[*operand],
                    Expr::IntLit { .. } | Expr::FloatLit { .. }
                )
        }
        _ => false,
    }
}

const fn is_float(ty: &Type) -> bool {
    matches!(ty, Type::TF32 | Type::TF64)
}

fn report_mixed_integers(
    checker: &mut Checker,
    pos: Pos,
    operator: &str,
    left_type: &Type,
    right_type: &Type,
) {
    let left_text = type_string(checker, left_type);
    let right_text = type_string(checker, right_type);
    let module = match left_type {
        Type::TI8 => "I8",
        Type::TI16 => "I16",
        Type::TI32 => "I32",
        Type::TU8 => "U8",
        Type::TU16 => "U16",
        Type::TU32 => "U32",
        Type::TU64 => "U64",
        _ => "Int",
    };
    report_error(
        checker,
        pos,
        "E0295",
        &format!(
            "{operator} needs two integers of the same type, found {left_text} and {right_text}; convert one side with {module}.from, {module}.tryFrom or {module}.wrap"
        ),
    );
}

fn find_left_want(operator: &str, want: Option<&Type>) -> Option<Type> {
    want.filter(|wanted| {
        (is_sized_integer(wanted) || **wanted == Type::TF32) && !is_comparison(operator)
    })
    .cloned()
}

fn check_binary_chain(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    expr_id: ExprId,
    want: Option<&Type>,
) -> Type {
    let mut links = Vec::new();
    let mut wants = Vec::new();
    let mut current = expr_id;
    let mut current_want = want.cloned();
    while let Expr::BinaryExpr { operator, left, .. } = &arena[current] {
        links.push(current);
        wants.push(current_want.clone());
        if matches!(&arena[*left], Expr::BinaryExpr { .. }) {
            current_want = find_left_want(operator, current_want.as_ref());
            current = *left;
        } else {
            break;
        }
    }
    let mut left_type = Type::TVoid;
    let mut is_open = false;
    let mut open_operator = "";
    let mut open_right = expr_id;
    let innermost = links.len() - 1;
    for position in (0..=innermost).rev() {
        if let Expr::BinaryExpr {
            pos,
            operator,
            left,
            right,
            ..
        } = &arena[links[position]]
        {
            let is_logical = operator == "&&" || operator == "||";
            let holds = operator == "&&";
            let right_type;
            if position == innermost {
                let left_want = find_left_want(operator, wants[position].as_ref());
                if left_want.is_none()
                    && is_number_literal(arena, *left)
                    && !is_number_literal(arena, *right)
                {
                    right_type = check_expression(checker, walker, arena, *right, None);
                    left_type = check_expression(checker, walker, arena, *left, Some(&right_type));
                } else {
                    left_type = check_expression(checker, walker, arena, *left, left_want.as_ref());
                    push_scope(checker);
                    is_open = true;
                    if is_logical {
                        narrow_by_condition(checker, arena, *left, holds);
                    }
                    right_type = check_expression(checker, walker, arena, *right, Some(&left_type));
                }
            } else {
                if is_open && is_logical && open_operator == operator.as_str() {
                    extend_narrowing(checker, arena, open_right, holds);
                } else {
                    if is_open {
                        pop_scope(checker);
                    }
                    push_scope(checker);
                    is_open = true;
                    if is_logical {
                        narrow_by_condition(checker, arena, *left, holds);
                    }
                }
                right_type = check_expression(checker, walker, arena, *right, Some(&left_type));
            }
            open_operator = operator.as_str();
            open_right = *right;
            if is_open {
                let continues = position > 0
                    && is_logical
                    && matches!(
                        &arena[links[position - 1]],
                        Expr::BinaryExpr { operator: next_operator, .. } if next_operator == operator
                    );
                if !continues {
                    pop_scope(checker);
                    is_open = false;
                }
            }
            left_type = finish_binary(
                checker,
                arena,
                *pos,
                operator,
                *left,
                *right,
                &left_type,
                &right_type,
            );
            if position > 0 {
                set_node_type(
                    checker,
                    get_expression_id(arena, links[position]),
                    left_type.clone(),
                );
                if checker.threads {
                    check_scope_value(checker, arena, links[position], &left_type);
                }
            }
        }
    }
    left_type
}

#[expect(clippy::too_many_arguments, reason = "matches finishBinary signature")]
fn finish_binary(
    checker: &mut Checker,
    arena: &AstArena,
    pos: Pos,
    operator: &str,
    left: ExprId,
    right: ExprId,
    left_type: &Type,
    right_type: &Type,
) -> Type {
    if operator != "&&" && operator != "||" && (is_vector(left_type) || is_vector(right_type)) {
        return check_vector_operator(checker, pos, operator, left_type, right_type);
    }
    let left_text = type_string(checker, left_type);
    let right_text = type_string(checker, right_type);

    if left_type != right_type
        && is_integer(left_type)
        && is_integer(right_type)
        && operator != "&&"
        && operator != "||"
    {
        report_mixed_integers(checker, pos, operator, left_type, right_type);
        return if is_comparison(operator) {
            Type::TBool
        } else {
            left_type.clone()
        };
    }

    if left_type != right_type
        && is_float(left_type)
        && is_float(right_type)
        && operator != "&&"
        && operator != "||"
    {
        report_error(
            checker,
            pos,
            "E0295",
            &format!(
                "{operator} needs two floats of the same type, found {left_text} and {right_text}; convert one side with F32.from or Float.from"
            ),
        );
        return if is_comparison(operator) {
            Type::TBool
        } else {
            left_type.clone()
        };
    }

    if operator == "&&" || operator == "||" {
        expect_type(
            checker,
            get_expression_pos(arena, left),
            Some(&Type::TBool),
            left_type,
        );
        expect_type(
            checker,
            get_expression_pos(arena, right),
            Some(&Type::TBool),
            right_type,
        );
        return Type::TBool;
    }
    if operator == "==" || operator == "!=" {
        if left_type == right_type {
            check_equatable(checker, pos, left_type);
        } else {
            report_error(
                checker,
                pos,
                "E0214",
                &format!("cannot compare {left_text} with {right_text}"),
            );
        }
        return Type::TBool;
    }
    if matches!(operator, "<" | "<=" | ">" | ">=") {
        let ordered =
            is_numeric(left_type) || matches!(left_type, Type::TChar | Type::TStr | Type::TBytes);
        if left_type != right_type || !ordered {
            report_error(
                checker,
                pos,
                "E0215",
                &format!("cannot order {left_text} and {right_text}"),
            );
        }
        return Type::TBool;
    }
    if matches!(operator, "+" | "-" | "*" | "/" | "%") {
        if left_type != right_type || !is_numeric(left_type) {
            if *left_type == Type::TStr || *right_type == Type::TStr {
                let concat_fixes = build_concat_fix(checker, arena, operator, left, right);
                report_error_fix(
                    checker,
                    pos,
                    "E0216",
                    concat_fixes,
                    "strings are joined with a template string, not +",
                );
            } else {
                report_error(
                    checker,
                    pos,
                    "E0217",
                    &format!(
                        "{operator} needs two numbers of the same type, found {left_text} and {right_text}"
                    ),
                );
            }
        }
        if operator == "/" || operator == "%" {
            check_divisor(checker, arena, right, left_type);
        }
        return left_type.clone();
    }
    if matches!(operator, "&" | "|" | "^" | "<<" | ">>") {
        if !is_integer(left_type) || left_type != right_type {
            report_error(
                checker,
                pos,
                "E0218",
                &format!("{operator} needs two integers, found {left_text} and {right_text}"),
            );
        } else if operator == "<<" || operator == ">>" {
            check_shift_count(checker, arena, right, left_type);
        }
        return left_type.clone();
    }
    report_error(
        checker,
        pos,
        "E0219",
        &format!("unknown operator {operator}"),
    );
    Type::TVoid
}

/// Returns whether `searched` still mentions any unbound type parameter in `parameters`
#[must_use]
pub fn contains_open(checker: &Checker, searched: &Type, parameters: &[i32]) -> bool {
    match searched {
        Type::TParam(index) => parameters.contains(index),
        Type::TArray(element)
        | Type::TBox(element)
        | Type::TPtr(element)
        | Type::TAsync(element) => contains_open(checker, element, parameters),
        Type::TAsyncGenerator(stream_ty) => contains_open(checker, &stream_ty.element, parameters),
        Type::TFixedArray(pair) | Type::TMap(pair) => {
            contains_open(checker, &pair.0, parameters)
                || contains_open(checker, &pair.1, parameters)
        }
        Type::TGenerator(gen_ty) => {
            contains_open(checker, &gen_ty.element, parameters)
                || contains_open(checker, &gen_ty.input, parameters)
        }
        Type::TFunc(func_ty) => {
            any_open(checker, &func_ty.parameters, parameters)
                || contains_open(checker, &func_ty.result, parameters)
        }
        Type::TStruct(index) => any_open(checker, &checker.structs[*index].arguments, parameters),
        Type::TEnum(index) => any_open(checker, &checker.enums[*index].arguments, parameters),
        _ => false,
    }
}

fn any_open(checker: &Checker, types: &[Type], parameters: &[i32]) -> bool {
    types
        .iter()
        .any(|member_type| contains_open(checker, member_type, parameters))
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches checkStructLiteral signature"
)]
fn check_struct_literal(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    type_name: &str,
    type_arguments: &[TypeExpr],
    fields: &[FieldInit],
    spread: Option<ExprId>,
    want: Option<&Type>,
) -> Type {
    let mut expected = want.cloned();
    if !type_arguments.is_empty() {
        let written = TypeExpr {
            pos,
            name: SmolStr::new(type_name),
            arguments: type_arguments.to_vec(),
            ..TypeExpr::default()
        };
        let literal_type = resolve_type(checker, &written);
        if matches!(literal_type, Type::TStruct(_)) {
            if let Some(wanted @ Type::TStruct(_)) = want
                && *wanted != literal_type
            {
                let message = format!(
                    "the type arguments make {}, but the expected type is {}",
                    type_string(checker, &literal_type),
                    type_string(checker, wanted)
                );
                report_error(checker, pos, "E0237", &message);
                return wanted.clone();
            }
            expected = Some(literal_type);
        } else {
            for field in fields {
                check_expression(checker, walker, arena, field.value, None);
            }
            return want.cloned().unwrap_or(Type::TVoid);
        }
    }
    if let Some(spread_expression) = spread {
        let spread_type = walker.check_spread(
            checker,
            arena,
            pos,
            type_name,
            fields,
            spread_expression,
            expected.as_ref(),
        );
        if !type_arguments.is_empty()
            && let Some(literal_type) = &expected
            && matches!(spread_type, Type::TStruct(_))
            && spread_type != *literal_type
        {
            let message = format!(
                "the type arguments make {}, but the expected type is {}",
                type_string(checker, literal_type),
                type_string(checker, &spread_type)
            );
            report_error(
                checker,
                get_expression_pos(arena, spread_expression),
                "E0237",
                &message,
            );
            return literal_type.clone();
        }
        return spread_type;
    }

    let scope = &checker.scopes[checker.current];
    let generic_index = if !type_name.is_empty()
        && let Some(&generic) = scope.generics.get(type_name)
        && checker.generics[generic].is_struct
    {
        generic
    } else {
        -1
    };
    let struct_index = if generic_index >= 0 {
        let index = infer_generic_struct(
            checker,
            walker,
            arena,
            pos,
            generic_index,
            fields,
            expected.as_ref(),
        );
        if index < 0 {
            return Type::TVoid;
        }
        index
    } else if !type_name.is_empty() {
        if let Some(&Type::TStruct(index)) = scope.types.get(type_name) {
            index
        } else {
            report_error(
                checker,
                pos,
                "E0221",
                &format!("{} is not a struct", quote_go(type_name)),
            );
            return Type::TVoid;
        }
    } else if let Some(Type::TStruct(index)) = expected {
        index
    } else {
        report_error(
            checker,
            pos,
            "E0222",
            "the struct type is unknown here; write `TypeName { ... }`",
        );
        return Type::TVoid;
    };

    let struct_type = Type::TStruct(struct_index);
    let struct_text = type_string(checker, &struct_type);
    if is_hidden_struct(checker, struct_index) {
        let module = &checker.structs[struct_index].module;
        report_error(
            checker,
            pos,
            "E0320",
            &format!(
                "cannot build {struct_text} with a literal: it is an opaque struct of module {}; use that module's functions",
                quote_go(module)
            ),
        );
    }

    let struct_fields = checker.structs[struct_index].fields.clone();
    let mut seen = Set::default();
    for field in fields {
        let field_index = find_field(&struct_fields, &field.name);
        let Ok(field_slot) = usize::try_from(field_index) else {
            report_error(
                checker,
                field.pos,
                "E0204",
                &format!(
                    "struct {struct_text} has no field {}",
                    quote_go(&field.name)
                ),
            );
            continue;
        };
        if !seen.insert(field.name.clone()) {
            report_error(
                checker,
                field.pos,
                "E0223",
                &format!("field {} is given twice", quote_go(&field.name)),
            );
        }
        let field_type = &struct_fields[field_slot].ty;
        let value_id = get_expression_id(arena, field.value);
        let errors_before = count_errors(checker);
        let value_type = get_node_type(checker, value_id)
            .cloned()
            .unwrap_or_else(|| {
                check_expression(checker, walker, arena, field.value, Some(field_type))
            });
        add_shorthand_hint(checker, field, errors_before);
        expect_type(
            checker,
            get_expression_pos(arena, field.value),
            Some(field_type),
            &value_type,
        );
    }

    for field in &struct_fields {
        if !seen.contains(&field.name) && field.default.is_none() {
            report_error(
                checker,
                pos,
                "E0224",
                &format!("missing field {} of {struct_text}", quote_go(&field.name)),
            );
        }
    }
    struct_type
}

fn infer_generic_struct(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    generic: i32,
    fields: &[FieldInit],
    expected: Option<&Type>,
) -> i32 {
    build_generic(checker, generic);
    let parameters = checker.generics[generic].parameters.clone();
    let mut bindings = Map::default();
    let mut from_expected = false;
    if let Some(Type::TStruct(wanted)) = expected
        && checker.structs[*wanted].generic == generic
    {
        from_expected = true;
        for (index, &param) in parameters.iter().enumerate() {
            bindings.insert(param, checker.structs[*wanted].arguments[index].clone());
        }
    }

    let template = checker.generics[generic].fields.clone();
    for field in fields {
        for template_field in &template {
            if template_field.name == field.name {
                let field_type = substitute(checker, &template_field.ty, &bindings);
                let field_want = if contains_open(checker, &field_type, &parameters) {
                    None
                } else {
                    Some(field_type)
                };
                let errors_before = count_errors(checker);
                let value_type =
                    check_expression(checker, walker, arena, field.value, field_want.as_ref());
                add_shorthand_hint(checker, field, errors_before);
                unify(checker, &template_field.ty, &value_type, &mut bindings);
            }
        }
    }

    let mut type_arguments = Vec::with_capacity(parameters.len());
    for param in parameters {
        if let Some(bound_type) = bindings.get(&param) {
            type_arguments.push(bound_type.clone());
        } else {
            let owner = checker.generics[generic].name.clone();
            let message = describe_unknown_parameter(checker, param, &owner, "literal");
            report_error(checker, pos, "E0220", &message);
            return -1;
        }
    }
    if !from_expected {
        note_type_bounds(checker, pos, generic, type_arguments.clone());
    }
    if let Type::TStruct(index) = instantiate(checker, generic, type_arguments) {
        index
    } else {
        -1
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches checkArrayLiteral signature"
)]
fn check_array_literal(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    node_id: NodeId,
    pos: Pos,
    elements: &[ExprId],
    is_tuple: bool,
    want: Option<&Type>,
) -> Type {
    if node_id == checker.tagged_values {
        return check_template_values(checker, walker, arena, elements, want);
    }
    if is_tuple {
        return walker.check_tuple(checker, arena, pos, elements, want);
    }
    if let Some(fixed_type @ Type::TFixedArray(pair)) = want {
        let fixed_element = &pair.0;
        for &element in elements {
            let found = check_expression(checker, walker, arena, element, Some(fixed_element));
            expect_type(
                checker,
                get_expression_pos(arena, element),
                Some(fixed_element),
                &found,
            );
        }
        report_literal_length(checker, pos, fixed_type, elements.len());
        return fixed_type.clone();
    }
    if let Some(vector_type @ Type::TVector(lane, _)) = want {
        for &element in elements {
            let found = check_expression(checker, walker, arena, element, Some(lane));
            expect_type(
                checker,
                get_expression_pos(arena, element),
                Some(lane),
                &found,
            );
        }
        report_lane_count(
            checker,
            pos,
            vector_type,
            i32::try_from(elements.len()).unwrap_or(i32::MAX),
        );
        return vector_type.clone();
    }
    let mut element_type = if let Some(Type::TArray(element)) = want {
        Some((**element).clone())
    } else {
        None
    };
    for &element in elements {
        let found = check_expression(checker, walker, arena, element, element_type.as_ref());
        if element_type.is_none() {
            element_type = Some(found.clone());
        }
        expect_type(
            checker,
            get_expression_pos(arena, element),
            element_type.as_ref(),
            &found,
        );
    }
    if let Some(known_element) = element_type {
        return intern_composite(checker, Type::TArray(Arc::new(known_element)));
    }
    report_error(
        checker,
        pos,
        "E0212",
        "the type of [] is unknown; add a type annotation",
    );
    Type::TVoid
}

/// Type-checks call arguments without parameter expectations after an invalid callee error
pub fn check_arguments_loosely(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    arguments: &[Arg],
) {
    for arg in arguments {
        check_expression(checker, walker, arena, arg.value, None);
    }
}

/// Checks call arguments against `parameters`, exclusivity rules, and borrowed closures
pub fn check_arguments(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    parameters: &[Param],
    wants: &[Option<Type>],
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
        check_argument(
            checker,
            walker,
            arena,
            arguments,
            parameters,
            index,
            wants[index].as_ref(),
            &mut mutables,
        );
    }
    check_exclusive(checker, arena, arguments, &mutables);
    check_borrowed(checker, arena, arguments);
}

/// Returns whether `param` of a non-exported function accepts an implicit effect annotation
#[must_use]
pub fn is_implicit_effect_parameter(checker: &Checker, func_index: i32, param: &Param) -> bool {
    if func_index < 0 || checker.functions[func_index].declaration.exported {
        return false;
    }
    param.ty.as_ref().is_some_and(|type_expression| {
        type_expression.is_func && type_expression.effects.is_empty()
    })
}

/// Type-checks one call argument against its corresponding parameter and records mutable indices
#[expect(clippy::too_many_arguments, reason = "matches checkArgument signature")]
pub fn check_argument(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    arguments: &[Arg],
    parameters: &[Param],
    index: usize,
    want: Option<&Type>,
    mutables: &mut Vec<usize>,
) {
    let arg = &arguments[index];
    let param = &parameters[index];
    mark_argument(checker, param, arena, arg.value);
    let callee = checker.callee_index;
    let arg_type = check_expression(checker, walker, arena, arg.value, want);
    checker.loose_functions = is_implicit_effect_parameter(checker, callee, param);
    expect_type(
        checker,
        get_expression_pos(arena, arg.value),
        want,
        &arg_type,
    );
    checker.loose_functions = false;

    let arg_pos = get_expression_pos(arena, arg.value);
    if param.is_mutable && !arg.is_mutable {
        report_error(
            checker,
            arg_pos,
            "E0317",
            &format!(
                "parameter {} is mutable; write `mutable` before the argument",
                quote_go(&param.name)
            ),
        );
    } else if !param.is_mutable && arg.is_mutable {
        report_error(
            checker,
            arg_pos,
            "E0318",
            &format!(
                "parameter {} is not mutable; remove `mutable`",
                quote_go(&param.name)
            ),
        );
    } else if param.is_mutable {
        check_mutable_argument(checker, arena, arg.value);
        mutables.push(index);
    }
}

/// Rejects overlapping mutable and aliased arguments within one call
pub fn check_exclusive(
    checker: &mut Checker,
    arena: &AstArena,
    arguments: &[Arg],
    mutables: &[usize],
) {
    for &mutable_index in mutables {
        let root = find_assigned_local(checker, arena, arguments[mutable_index].value);
        if root < 0 {
            continue;
        }
        for (index, argument) in arguments.iter().enumerate() {
            if index != mutable_index && uses_local(checker, arena, argument.value, root) {
                let local_name = get_local(checker, root).name.clone();
                report_error(
                    checker,
                    get_expression_pos(arena, argument.value),
                    "E0319",
                    &format!(
                        "{} is passed as mutable in this call, so no other argument can use it",
                        quote_go(&local_name)
                    ),
                );
            }
        }
    }
}

fn chain_uses_local(checker: &Checker, arena: &AstArena, expr_id: ExprId, local: i32) -> bool {
    let links = collect_chain(arena, expr_id);
    if let Some(&last) = links.last()
        && let Some(base) = find_chain_child(arena, last)
        && uses_local(checker, arena, base, local)
    {
        return true;
    }
    for &link in links.iter().rev() {
        match &arena[link] {
            Expr::IndexExpr { index, .. } => {
                if uses_local(checker, arena, *index, local) {
                    return true;
                }
            }
            Expr::BinaryExpr { right, .. } => {
                if uses_local(checker, arena, *right, local) {
                    return true;
                }
            }
            Expr::CallExpr { data, .. }
                if arguments_use_local(checker, arena, &data.arguments, local) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

/// Returns whether `expr_id` reads or references `local`
#[must_use]
pub fn uses_local(checker: &Checker, arena: &AstArena, expr_id: ExprId, local: i32) -> bool {
    match &arena[expr_id] {
        Expr::Ident { id, .. } => *get_ref(checker, *id) == BodyRef::Local(local),
        Expr::FieldExpr { .. }
        | Expr::IndexExpr { .. }
        | Expr::BinaryExpr { .. }
        | Expr::CallExpr { .. } => chain_uses_local(checker, arena, expr_id, local),
        Expr::UnaryExpr { operand, .. }
        | Expr::AwaitExpr { operand, .. }
        | Expr::AsyncExpr { body: operand, .. } => uses_local(checker, arena, *operand, local),
        Expr::IsExpr { subject, .. } => uses_local(checker, arena, *subject, local),
        Expr::TemplateLit { parts, .. } => any_uses_local(checker, arena, parts, local),
        Expr::StructLit { data, .. } => fields_use_local(checker, arena, &data.fields, local),
        Expr::ArrayLit { elements, .. } => any_uses_local(checker, arena, elements, local),
        Expr::MapLit { data, .. } => {
            any_uses_local(checker, arena, &data.keys, local)
                || any_uses_local(checker, arena, &data.values, local)
        }
        Expr::MatchExpr { data, .. } => {
            uses_local(checker, arena, data.subject, local)
                || arms_use_local(checker, arena, &data.arms, local)
        }
        Expr::BlockExpr { block, .. } => {
            let expressions = list_block_expressions(arena, block);
            expressions
                .iter()
                .any(|&expr| uses_local(checker, arena, expr, local))
        }
        Expr::ArrowExpr { id, .. } => captures_local(checker, *id, local),
        _ => false,
    }
}

fn captures_local(checker: &Checker, arrow_id: NodeId, local: i32) -> bool {
    let body = &checker.bodies[checker.body];
    body.closure_index
        .get(&arrow_id)
        .is_some_and(|&index| body.closures[index].captures.contains(&local))
}

/// Rejects passing a local mutably alongside a stack closure capturing the same local
pub fn check_borrowed(checker: &mut Checker, arena: &AstArena, arguments: &[Arg]) {
    let body = checker.body;
    for (index, argument) in arguments.iter().enumerate() {
        let closure = find_stack_closure(checker, arena, argument.value);
        if closure < 0 {
            continue;
        }
        let mut names = Vec::new();
        collect_assigned_in_expr(arena, argument.value, &mut names);
        let captures = checker.bodies[body].closures[closure].captures.clone();
        for captured in captures {
            let local = get_local(checker, captured).clone();
            let by_reference = local.is_mutable || is_reference_capture(checker, closure, captured);
            if !by_reference
                || !names
                    .iter()
                    .any(|candidate| candidate == local.name.as_str())
            {
                continue;
            }
            for (other, other_arg) in arguments.iter().enumerate() {
                if other != index && uses_local(checker, arena, other_arg.value, captured) {
                    report_error(
                        checker,
                        get_expression_pos(arena, other_arg.value),
                        "E0614",
                        &format!(
                            "{} is assigned by a closure passed to this call, so no other argument can use it",
                            quote_go(&local.name)
                        ),
                    );
                }
            }
        }
    }
}

fn find_stack_closure(checker: &Checker, arena: &AstArena, expr_id: ExprId) -> i32 {
    let body = &checker.bodies[checker.body];
    if let Expr::ArrowExpr { id, .. } = &arena[expr_id]
        && let Some(&closure) = body.closure_index.get(id)
        && body.closures[closure].stack
    {
        return closure;
    }
    -1
}

/// Collects all expression IDs contained directly or indirectly within `block`
#[must_use]
pub fn list_block_expressions(arena: &AstArena, block: &Block) -> Vec<ExprId> {
    let mut found = Vec::new();
    collect_block_expressions(arena, block, &mut found);
    found
}

fn collect_block_expressions(arena: &AstArena, block: &Block, found: &mut Vec<ExprId>) {
    for &statement in &block.statements {
        collect_statement_expressions(arena, statement, found);
    }
}

fn collect_statement_expressions(
    arena: &AstArena,
    stmt_id: nox_syntax::arena::StmtId,
    found: &mut Vec<ExprId>,
) {
    match &arena[stmt_id] {
        Stmt::BlockStmt(block) => collect_block_expressions(arena, block, found),
        Stmt::VarStmt(data) => collect_expression_and_arms(arena, data.value, found),
        Stmt::YieldStmt(data) => collect_expression_and_arms(arena, data.value, found),
        Stmt::AssignStmt { target, value, .. } | Stmt::CompoundAssignStmt { target, value, .. } => {
            collect_expression_and_arms(arena, *target, found);
            collect_expression_and_arms(arena, *value, found);
        }
        Stmt::ExprStmt { expression, .. } => collect_expression_and_arms(arena, *expression, found),
        Stmt::ReturnStmt { value, .. } => {
            if let Some(returned) = value {
                collect_expression_and_arms(arena, *returned, found);
            }
        }
        Stmt::IfStmt(data) => {
            let mut current_condition = data.condition;
            let mut current_then = &data.then;
            let mut current_else = data.or_else;
            loop {
                collect_expression_and_arms(arena, current_condition, found);
                collect_block_expressions(arena, current_then, found);
                if let Some(other) = current_else {
                    if let Stmt::IfStmt(next_if) = &arena[other] {
                        current_condition = next_if.condition;
                        current_then = &next_if.then;
                        current_else = next_if.or_else;
                        continue;
                    }
                    collect_statement_expressions(arena, other, found);
                }
                break;
            }
        }
        Stmt::WhileStmt(data) => {
            collect_expression_and_arms(arena, data.condition, found);
            collect_block_expressions(arena, &data.body, found);
        }
        Stmt::CForStmt(data) => {
            if let Some(declaration) = data.init {
                collect_statement_expressions(arena, declaration, found);
            }
            if let Some(loop_condition) = data.condition {
                collect_expression_and_arms(arena, loop_condition, found);
            }
            if let Some(step_statement) = data.step {
                collect_statement_expressions(arena, step_statement, found);
            }
            collect_block_expressions(arena, &data.body, found);
        }
        Stmt::ForStmt(data) => {
            collect_expression_and_arms(arena, data.iterable, found);
            collect_block_expressions(arena, &data.body, found);
        }
        Stmt::BreakStmt { .. } | Stmt::ContinueStmt { .. } => {}
    }
}

fn collect_expression_and_arms(arena: &AstArena, expr_id: ExprId, found: &mut Vec<ExprId>) {
    found.push(expr_id);
    if let Expr::MatchExpr { data, .. } = &arena[expr_id] {
        for arm in &data.arms {
            if let Some(guard) = arm.guard {
                collect_expression_and_arms(arena, guard, found);
            }
            if let Some(arm_body) = arm.body {
                collect_expression_and_arms(arena, arm_body, found);
            }
            if let Some(arm_block) = &arm.block {
                collect_block_expressions(arena, arm_block, found);
            }
        }
    }
}

fn arms_use_local(checker: &Checker, arena: &AstArena, arms: &[MatchArm], local: i32) -> bool {
    arms.iter().any(|arm| {
        arm.guard
            .is_some_and(|guard| uses_local(checker, arena, guard, local))
            || arm
                .body
                .is_some_and(|arm_body| uses_local(checker, arena, arm_body, local))
            || arm.block.as_ref().is_some_and(|arm_block| {
                list_block_expressions(arena, arm_block)
                    .iter()
                    .any(|&expr| uses_local(checker, arena, expr, local))
            })
    })
}

fn any_uses_local(checker: &Checker, arena: &AstArena, expressions: &[ExprId], local: i32) -> bool {
    expressions
        .iter()
        .any(|&expression| uses_local(checker, arena, expression, local))
}

fn arguments_use_local(checker: &Checker, arena: &AstArena, arguments: &[Arg], local: i32) -> bool {
    arguments
        .iter()
        .any(|arg| uses_local(checker, arena, arg.value, local))
}

fn fields_use_local(checker: &Checker, arena: &AstArena, fields: &[FieldInit], local: i32) -> bool {
    fields
        .iter()
        .any(|field| uses_local(checker, arena, field.value, local))
}

/// Dispatches type checking for a call targeting stdlib builtin `builtin`
#[expect(
    clippy::too_many_arguments,
    reason = "matches checkBuiltinCall signature"
)]
pub fn check_builtin_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    node_id: NodeId,
    pos: Pos,
    arguments: &[Arg],
    builtin: i32,
    want: Option<&Type>,
) -> Type {
    set_ref(checker, node_id, BodyRef::Builtin(builtin));
    let info = checker.registry.functions[builtin].clone();
    check_builtin_target_use(checker, pos, &info.name);
    if !info.check.is_empty() && info.check != "fixed" {
        let mut call_want = want.cloned();
        if info.check.starts_with("checkSimd")
            && let Some(written) = checker.call_type_arguments.get(&node_id).cloned()
            && written.len() == 1
        {
            call_want = Some(resolve_type(checker, &written[0]));
            checker.call_type_arguments.insert(node_id, Vec::new());
        }
        return walker.check_std_call(
            checker,
            arena,
            pos,
            arguments,
            &info.name,
            &info.check,
            call_want.as_ref(),
        );
    }

    let parameters: Vec<Type> = info
        .parameters
        .iter()
        .map(|text| std_type(checker, text))
        .collect();
    let result = if info.result.is_empty() {
        Type::TVoid
    } else {
        std_type(checker, &info.result)
    };
    if info.check == "fixed" {
        return check_fixed_call(
            checker,
            walker,
            arena,
            pos,
            arguments,
            &info.name,
            &parameters,
            &result,
        );
    }

    let arg_count = arguments.len();
    let param_count = parameters.len();
    if arg_count != param_count {
        report_error(
            checker,
            pos,
            "E0311",
            &format!(
                "{} takes {param_count} arguments, found {arg_count}",
                info.name
            ),
        );
    }
    let mut mutables = Vec::new();
    for (index, arg) in arguments.iter().enumerate() {
        let is_mutable = info.mutables.get(index).copied().unwrap_or(false);
        let param_want = parameters.get(index);
        let got = check_expression(checker, walker, arena, arg.value, param_want);
        if is_mutable && !arg.is_mutable {
            report_error(
                checker,
                pos,
                "E0312",
                &format!(
                    "{} changes its argument; write `mutable` before it",
                    info.name
                ),
            );
        } else if !is_mutable && arg.is_mutable {
            report_error(
                checker,
                pos,
                "E0313",
                &format!(
                    "{} does not change its arguments; remove `mutable`",
                    info.name
                ),
            );
        } else if is_mutable {
            check_mutable_argument(checker, arena, arg.value);
            mutables.push(index);
        }
        checker.loose_functions = true;
        expect_type(
            checker,
            get_expression_pos(arena, arg.value),
            param_want,
            &got,
        );
        checker.loose_functions = false;
    }
    check_exclusive(checker, arena, arguments, &mutables);
    result
}

/// Checks a call with a fixed parameter type list and returns `result`
#[expect(
    clippy::too_many_arguments,
    reason = "matches checkFixedCall signature"
)]
pub fn check_fixed_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    parameters: &[Type],
    result: &Type,
) -> Type {
    let arg_count = arguments.len();
    if arg_count != parameters.len() {
        report_error(
            checker,
            pos,
            "E0311",
            &format!(
                "{name} takes {} arguments, found {arg_count}",
                parameters.len()
            ),
        );
        check_arguments_loosely(checker, walker, arena, arguments);
        return result.clone();
    }
    for (index, arg) in arguments.iter().enumerate() {
        if arg.is_mutable {
            report_error(
                checker,
                pos,
                "E0313",
                &format!("{name} does not change its arguments; remove `mutable`"),
            );
        }
        let got = check_expression(checker, walker, arena, arg.value, Some(&parameters[index]));
        checker.loose_functions = true;
        expect_type(
            checker,
            get_expression_pos(arena, arg.value),
            Some(&parameters[index]),
            &got,
        );
        checker.loose_functions = false;
    }
    result.clone()
}

/// Validates that `value` is a mutable local place that may be passed as a `mutable` argument
pub fn check_mutable_argument(checker: &mut Checker, arena: &AstArena, value: ExprId) {
    let pos = get_expression_pos(arena, value);
    if check_const_write(checker, pos, arena, value, true) {
        return;
    }
    let root = find_assigned_local(checker, arena, value);
    if root < 0 {
        report_error(
            checker,
            pos,
            "E0314",
            "a mutable argument must be a variable, a field or an element",
        );
        return;
    }
    mark_assigned(checker, root);
    check_contents_change(checker, pos, root, arena, value, true);
}

/// Checks whether modifying contents through `target` rooted at `root` is allowed
pub fn check_contents_change(
    checker: &mut Checker,
    pos: Pos,
    root: i32,
    arena: &AstArena,
    target: ExprId,
    passing: bool,
) {
    let local = get_local(checker, root).clone();
    if can_change_contents(&local) {
        mark_changed_capture(checker, pos, root);
        return;
    }
    let name = quote_go(&local.name);
    let plain = local.name;
    if local.param {
        if passing {
            report_error(
                checker,
                pos,
                "E0315",
                &format!(
                    "parameter {name} is read-only; declare it as `mutable {plain}` to pass it on as mutable"
                ),
            );
        } else {
            report_error(
                checker,
                pos,
                "E0227",
                &format!(
                    "parameter {name} is read-only; declare it as `mutable {plain}` to change the caller's value, or copy it first with `copy({plain})`"
                ),
            );
        }
        return;
    }

    let copy_hint = format!("copy it first with `copy({plain})`");
    let message = if local.binding == BindingKind::Loop && !local.loop_source.is_empty() {
        let source = &local.loop_source;
        let intro = format!(
            "{name} is a copy of an element of {source}, so changing it would not change {source}"
        );
        if local.loop_contents {
            format!("{intro}; write `for (mutable {plain} of {source})`, or {copy_hint}")
        } else {
            let place = describe_place(arena, target);
            let path = place.strip_prefix(plain.as_str()).unwrap_or("");
            format!("{intro}; write through the source, `{source}[index]{path}`, or {copy_hint}")
        }
    } else if local.binding == BindingKind::Loop {
        format!("{name} is a copy of an element, so it cannot be changed; {copy_hint}")
    } else if local.binding == BindingKind::Pattern {
        format!(
            "{name} is bound by a pattern to a copy of part of the value, so it cannot be changed; {copy_hint}"
        )
    } else {
        format!(
            "{name} is destructured from a copy of the value, so it cannot be changed; {copy_hint}"
        )
    };
    report_error(checker, pos, "E0950", &message);
}

/// Formats an assignment target place expression (such as `a.b[i]`) for diagnostics
#[must_use]
pub fn describe_place(arena: &AstArena, expr_id: ExprId) -> String {
    let mut parts = Vec::new();
    let mut current = expr_id;
    let mut root = "...";
    loop {
        match &arena[current] {
            Expr::Ident { name, .. } => {
                root = name.as_str();
                break;
            }
            Expr::FieldExpr { target, name, .. } => {
                parts.push(format!(".{name}"));
                current = *target;
            }
            Expr::IndexExpr { target, index, .. } => {
                parts.push(format!("[{}]", describe_index(arena, *index)));
                current = *target;
            }
            _ => break,
        }
    }
    let mut text = root.to_owned();
    for part in parts.iter().rev() {
        text.push_str(part);
    }
    text
}

fn describe_index(arena: &AstArena, index: ExprId) -> &str {
    match &arena[index] {
        Expr::Ident { name, .. } => name.as_str(),
        Expr::IntLit { text, .. } => text.as_str(),
        _ => "...",
    }
}

/// Returns the root local index referenced by place expression `expr_id`, or `-1`
#[must_use]
pub fn find_assigned_local(checker: &Checker, arena: &AstArena, expr_id: ExprId) -> i32 {
    let mut current = expr_id;
    loop {
        match &arena[current] {
            Expr::Ident { id, .. } => {
                return if let BodyRef::Local(index) = get_ref(checker, *id) {
                    *index
                } else {
                    -1
                };
            }
            Expr::FieldExpr { id, target, .. } => {
                if *get_ref(checker, *id) != BodyRef::Unresolved {
                    return -1;
                }
                current = *target;
            }
            Expr::IndexExpr { target, .. } => {
                if let Some(Type::TStruct(struct_index)) =
                    get_node_type(checker, get_expression_id(arena, *target))
                    && checker.structs[*struct_index].tuple
                {
                    return -1;
                }
                current = *target;
            }
            _ => return -1,
        }
    }
}

/// Reports an error if `expr_id` attempts to mutate a `const` binding, returning whether it did
pub fn check_const_write(
    checker: &mut Checker,
    pos: Pos,
    arena: &AstArena,
    expr_id: ExprId,
    in_place: bool,
) -> bool {
    let scope = checker.current;
    let mut current = expr_id;
    let mut whole = !in_place;
    loop {
        match &arena[current] {
            Expr::Ident { name, .. } => {
                if find_local(checker, name) >= 0
                    || !checker.scopes[scope].consts.contains_key(name)
                {
                    return false;
                }
                let hint = build_constant_hint(checker, scope, name, name, whole);
                report_error(
                    checker,
                    pos,
                    "E0290",
                    &format!(
                        "constant {} cannot be changed; copy it into a local first{hint}",
                        quote_go(name)
                    ),
                );
                return true;
            }
            Expr::FieldExpr { target, name, .. } => {
                if let Expr::Ident { name: alias, .. } = &arena[*target]
                    && find_local(checker, alias) < 0
                    && module_has_const(checker, alias, name)
                {
                    let module_scope = find_constant_scope(checker, alias);
                    let hint = build_constant_hint(
                        checker,
                        module_scope,
                        name,
                        &format!("{alias}.{name}"),
                        whole,
                    );
                    report_error(
                        checker,
                        pos,
                        "E0290",
                        &format!(
                            "constant {} cannot be changed; copy it into a local first{hint}",
                            quote_go(name)
                        ),
                    );
                    return true;
                }
                current = *target;
                whole = false;
            }
            Expr::IndexExpr { target, .. } => {
                current = *target;
                whole = false;
            }
            _ => return false,
        }
    }
}

fn find_constant_scope(checker: &Checker, alias: &str) -> i32 {
    checker.scopes[checker.current]
        .modules
        .get(alias)
        .map_or(-1, |path| member_scope(checker, path))
}

fn module_has_const(checker: &Checker, alias: &str, name: &str) -> bool {
    let Some(path) = checker.scopes[checker.current].modules.get(alias) else {
        return false;
    };
    let module_scope = member_scope(checker, path);
    if module_scope < 0 {
        return false;
    }
    checker.scopes[module_scope].declarations.iter().any(
        |declaration| matches!(declaration, Decl::Const(const_decl) if const_decl.name == name),
    )
}

/// Resolves and caches the type of top-level constant `index` (growing the stack for cycles)
pub fn check_const_type(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    index: i32,
    pos: Pos,
) -> Type {
    stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
        check_const_type_inner(checker, walker, index, pos)
    })
}

fn check_const_type_inner(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    index: i32,
    pos: Pos,
) -> Type {
    let info = checker.consts[index].clone();
    if info.state == CONST_DONE {
        return info.value_type.unwrap_or(Type::TVoid);
    }
    if info.state == CONST_BUSY {
        report_error(
            checker,
            pos,
            "E0191",
            &format!(
                "constant {} is defined in terms of itself",
                quote_go(&info.name)
            ),
        );
        return Type::TVoid;
    }
    checker.consts[index].state = CONST_BUSY;

    let arena = Arc::clone(&checker.scopes[info.scope].arena);
    let saved_scope = enter(checker, info.scope);
    let saved_body = start_body(
        checker,
        "const",
        &info.name,
        Vec::new(),
        BodyRoot::RootExpr(Arc::clone(&arena), info.declaration.value),
        Type::TVoid,
        Map::default(),
    );
    key_body(checker, &format!("const|{index}"));
    let mut want = None;
    if let Some(type_expression) = &info.declaration.ty {
        let saved_chain = enter_typeof_chain(checker, &info.name);
        want = Some(resolve_type(checker, type_expression));
        checker.typeof_chain = saved_chain;
    }
    let error_count = checker.errors.len();
    let mut found = check_expression(
        checker,
        walker,
        &arena,
        info.declaration.value,
        want.as_ref(),
    );
    if let Some(declared) = want {
        expect_type(
            checker,
            get_expression_pos(&arena, info.declaration.value),
            Some(&declared),
            &found,
        );
        found = declared;
    } else if matches!(found, Type::TFunc(_)) {
        expect_type(
            checker,
            get_expression_pos(&arena, info.declaration.value),
            Some(&found),
            &found,
        );
    }

    if checker.errors.len() == error_count {
        if found == Type::TVoid {
            report_error(
                checker,
                info.declaration.pos,
                "E0225",
                "this expression has no value",
            );
        } else {
            check_const_value(checker, &arena, &info.name, info.declaration.value);
        }
    }
    checker.consts[index].value_type = Some(found.clone());
    checker.consts[index].state = CONST_DONE;
    checker.program_consts.push(index);
    finish_body(checker, saved_body);
    enter(checker, saved_scope);
    found
}

fn check_const_value(checker: &mut Checker, arena: &AstArena, name: &str, value: ExprId) -> bool {
    match &arena[value] {
        Expr::IntLit { .. }
        | Expr::FloatLit { .. }
        | Expr::StringLit { .. }
        | Expr::CharLit { .. }
        | Expr::BoolLit { .. }
        | Expr::TemplateParts { .. }
        | Expr::Ident { .. } => true,
        Expr::TemplateLit { parts, .. } => check_const_values(checker, arena, name, parts),
        Expr::FieldExpr { id, target, .. } => check_const_field(checker, arena, name, *id, *target),
        Expr::UnaryExpr { operand, .. } => check_const_value(checker, arena, name, *operand),
        Expr::BinaryExpr { .. } => check_const_binary(checker, arena, name, value),
        Expr::CallExpr { id, pos, data } => check_const_call(
            checker,
            arena,
            name,
            *id,
            *pos,
            data.callee,
            &data.arguments,
        ),
        Expr::StructLit { data, .. } => {
            check_const_struct(checker, arena, name, &data.fields, data.spread)
        }
        Expr::ArrayLit { elements, .. } => check_const_values(checker, arena, name, elements),
        Expr::MapLit { data, .. } => {
            check_const_map(checker, arena, name, &data.keys, &data.values)
        }
        Expr::ArrowExpr { pos, .. } => reject_const_part(checker, name, *pos, "a closure"),
        Expr::AwaitExpr { pos, .. } => reject_const_part(checker, name, *pos, "await"),
        Expr::AsyncExpr { pos, .. } => reject_const_part(checker, name, *pos, "an async task"),
        Expr::MatchExpr { pos, .. } => reject_const_part(checker, name, *pos, "a match"),
        Expr::BlockExpr { pos, .. } => reject_const_part(
            checker,
            name,
            *pos,
            if is_conditional(arena, value) {
                "a conditional expression"
            } else {
                "a block expression"
            },
        ),
        Expr::IsExpr { pos, .. } => reject_const_part(checker, name, *pos, "an `is` test"),
        Expr::IndexExpr { pos, .. } => reject_const_part(checker, name, *pos, "an element read"),
    }
}

fn reject_const_part(checker: &mut Checker, name: &str, pos: Pos, what: &str) -> bool {
    report_error(
        checker,
        pos,
        "E0193",
        &format!(
            "constant {} cannot use {what}; a top-level constant holds literals, constructors, structs, arrays, function names and other constants",
            quote_go(name)
        ),
    );
    false
}

fn check_const_values(
    checker: &mut Checker,
    arena: &AstArena,
    name: &str,
    values: &[ExprId],
) -> bool {
    values
        .iter()
        .all(|&value| check_const_value(checker, arena, name, value))
}

fn check_const_binary(checker: &mut Checker, arena: &AstArena, name: &str, value: ExprId) -> bool {
    let mut rights = Vec::new();
    let mut current = value;
    while let Expr::BinaryExpr { left, right, .. } = &arena[current] {
        rights.push(*right);
        current = *left;
    }
    if !check_const_value(checker, arena, name, current) {
        return false;
    }
    rights
        .iter()
        .rev()
        .all(|&right| check_const_value(checker, arena, name, right))
}

fn check_const_field(
    checker: &mut Checker,
    arena: &AstArena,
    name: &str,
    node_id: NodeId,
    target: ExprId,
) -> bool {
    let mut current_id = node_id;
    let mut current = target;
    loop {
        if *get_ref(checker, current_id) != BodyRef::Unresolved {
            return true;
        }
        if let Expr::FieldExpr {
            id: next_id,
            target: next_target,
            ..
        } = &arena[current]
        {
            current_id = *next_id;
            current = *next_target;
        } else {
            break;
        }
    }
    check_const_value(checker, arena, name, current)
}

fn check_const_call(
    checker: &mut Checker,
    arena: &AstArena,
    name: &str,
    node_id: NodeId,
    pos: Pos,
    callee: ExprId,
    arguments: &[Arg],
) -> bool {
    let body_ref = get_ref(checker, node_id).clone();
    if matches!(body_ref, BodyRef::Constructor(_, _) | BodyRef::Distinct(_))
        || is_const_function_call(checker, &body_ref)
    {
        return arguments
            .iter()
            .all(|arg| check_const_value(checker, arena, name, arg.value));
    }
    report_error(
        checker,
        pos,
        "E0192",
        &format!(
            "constant {} cannot call function {}; a top-level constant holds literals, constructors, structs, arrays, function names and other constants",
            quote_go(name),
            quote_go(&describe_callee(arena, callee))
        ),
    );
    false
}

fn is_const_function_call(checker: &Checker, body_ref: &BodyRef) -> bool {
    if let BodyRef::Function(func_index) = body_ref {
        find_attribute(&checker.functions[*func_index].declaration, "const").is_some()
    } else {
        false
    }
}

fn check_const_struct(
    checker: &mut Checker,
    arena: &AstArena,
    name: &str,
    fields: &[FieldInit],
    spread: Option<ExprId>,
) -> bool {
    if let Some(spread_expression) = spread
        && !check_const_value(checker, arena, name, spread_expression)
    {
        return false;
    }
    fields
        .iter()
        .all(|field| check_const_value(checker, arena, name, field.value))
}

fn check_const_map(
    checker: &mut Checker,
    arena: &AstArena,
    name: &str,
    keys: &[ExprId],
    values: &[ExprId],
) -> bool {
    keys.iter().zip(values).all(|(&key, &value)| {
        check_const_value(checker, arena, name, key)
            && check_const_value(checker, arena, name, value)
    })
}

/// Formats a call target expression for error messages
#[must_use]
pub fn describe_callee(arena: &AstArena, callee: ExprId) -> String {
    let mut names = Vec::new();
    let mut current = callee;
    let mut text = "a function value".to_owned();
    loop {
        match &arena[current] {
            Expr::Ident { name, .. } => {
                text = name.to_string();
                break;
            }
            Expr::FieldExpr { target, name, .. } => {
                names.push(name.as_str());
                current = *target;
            }
            _ => break,
        }
    }
    for name in names.iter().rev() {
        let joined = format!("{text}.{name}");
        joined
            .strip_prefix('.')
            .unwrap_or(&joined)
            .clone_into(&mut text);
    }
    text
}
