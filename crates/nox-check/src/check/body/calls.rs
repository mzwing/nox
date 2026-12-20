//! Function, generic, trait, dynamic, distinct, and module call checking (`check/calls.nra`)

use std::borrow::Cow;
use std::sync::Arc;

use nox_project::deriveshape::{HIDDEN_UNWRAP, is_shape_to_value_name, shape_function_name};
use nox_syntax::arena::{AstArena, ExprId};
use nox_syntax::ast::{Arg, Decl, Expr, NodeId, Param, Pos, is_tagged_arguments};
use nox_syntax::fixes::{Fix, create_edit, create_fix, insert_at, move_column, std_alias_path};
use nox_syntax::parser::quote_go;
use smol_str::SmolStr;

use crate::check::body::asyncvoid::{bind_thread_void, check_void_bindings};
use crate::check::body::closures::{
    check_call_through_value, check_generic_arguments, check_value_call,
};
use crate::check::body::ctors::check_constructor;
use crate::check::body::exprs::{
    check_arguments, check_arguments_loosely, check_builtin_call, check_expression, contains_open,
    describe_type, expect_type, find_alias, find_field, find_module_enum, is_enum_name,
    is_implicit_effect_parameter, report_missing_import,
};
use crate::check::body::funcvalues::find_module_function;
use crate::check::body::implementations::{find_implementation, set_implementation_ref};
use crate::check::body::instances::add_func_instance;
use crate::check::body::taggedtemplates::check_tag;
use crate::check::buildconditions::check_target_use;
use crate::check::check::{
    BodyRef, Checker, Walker, any_type_parameter, build_import_fix, contains_type_parameter,
    find_local, get_expression_id, get_expression_pos, get_node_type, has_named_argument,
    lookup_trait, report_error, report_error_fix, set_node_type, set_ref, starts_upper,
    type_string,
};
use crate::check::constgenerics::{describe_unknown_parameter, note_instance_call};
use crate::check::contracts::record_contract_call;
use crate::check::dynamic::{is_dynamic_name, is_self_mutable};
use crate::check::generics::unify;
use crate::check::paramdefaults::{
    check_filled_defaults, count_required, fill_arguments, find_passed_parameters,
    find_written_indexes, has_defaults, leaves_out_defaults,
};
use crate::check::refinements::{find_check_type, prove_refined_from};
use crate::check::resolve::{resolve_type_arguments, substitute};
use crate::check::scopes::{exported, extension_scope, source_scope};
use crate::check::threadcheck::check_thread_call;
use crate::check::traits::{
    check_bounds, check_shape_visible, find_trait_func, is_shape_trait, report_shape_problem,
    type_implements,
};
use crate::collections::Map;
use crate::std::stdcopy::check_copy_call;
use crate::std::stdregex::{check_regex_checked_use, find_callee_alias};
use crate::types::Type;

/// Checks a call expression and resolves its callee target and result type
#[expect(clippy::too_many_arguments, reason = "matches checkCall signature")]
pub fn check_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    node_id: NodeId,
    pos: Pos,
    callee: ExprId,
    arguments: &[Arg],
    want: Option<&Type>,
) -> Type {
    if is_tagged_arguments(arena, arguments)
        && let Some(failed_type) = check_tag(checker, walker, arena, callee, arguments, want)
    {
        return failed_type;
    }
    match &arena[callee] {
        Expr::Ident {
            pos: callee_pos,
            name,
            ..
        } => check_named_call(
            checker,
            walker,
            arena,
            node_id,
            pos,
            callee,
            *callee_pos,
            name,
            arguments,
            want,
        ),
        Expr::FieldExpr {
            id: callee_id,
            pos: callee_pos,
            target,
            name,
        } => check_dotted_call(
            checker,
            walker,
            arena,
            node_id,
            pos,
            callee,
            *callee_id,
            *callee_pos,
            *target,
            name,
            arguments,
            want,
        ),
        _ => check_value_call(checker, walker, arena, node_id, pos, callee, arguments),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches checkNamedCall signature"
)]
fn check_named_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    node_id: NodeId,
    pos: Pos,
    callee: ExprId,
    callee_pos: Pos,
    name: &str,
    arguments: &[Arg],
    want: Option<&Type>,
) -> Type {
    let scope = checker.current;
    if find_local(checker, name) >= 0 || checker.scopes[scope].consts.contains_key(name) {
        return check_value_call(checker, walker, arena, node_id, pos, callee, arguments);
    }

    if let Some(&builtin) = checker.registry.prelude.get(name) {
        if name == "copy" {
            return check_copy_call(
                checker, walker, arena, node_id, callee_pos, arguments, builtin, want,
            );
        }
        return check_builtin_call(
            checker, walker, arena, node_id, pos, arguments, builtin, want,
        );
    }
    if let Some(&builtin) = checker.scopes[scope].imported.get(name) {
        return check_builtin_call(
            checker, walker, arena, node_id, pos, arguments, builtin, want,
        );
    }
    if let Some(&func_index) = checker.scopes[scope].functions.get(name) {
        check_regex_checked_use(checker, pos, func_index, "", name, true);
        return check_function_call(
            checker, walker, arena, node_id, pos, func_index, arguments, want,
        );
    }
    if let Some(result) = check_constructor(
        checker, walker, arena, callee_pos, "", name, arguments, want,
    ) {
        if result.enum_index >= 0 {
            set_ref(
                checker,
                node_id,
                BodyRef::Constructor(result.enum_index, result.variant),
            );
        }
        return result.constructor_type;
    }
    report_error(
        checker,
        callee_pos,
        "E0305",
        &format!("unknown function {}", quote_go(name)),
    );
    check_arguments_loosely(checker, walker, arena, arguments);
    Type::TVoid
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches checkFunctionCall signature"
)]
fn check_function_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    node_id: NodeId,
    pos: Pos,
    func_index: i32,
    arguments: &[Arg],
    want: Option<&Type>,
) -> Type {
    check_target_use(checker, pos, func_index);
    let info = checker.functions[func_index].clone();
    let parameters = &info.declaration.parameters;
    let is_generic = !info.type_parameters.is_empty();

    let Some(ordered) =
        match_named_arguments(checker, node_id, pos, &info.name, arguments, parameters)
    else {
        set_ref(checker, node_id, BodyRef::Function(func_index));
        check_arguments_loosely(checker, walker, arena, arguments);
        return if is_generic { Type::TVoid } else { info.result };
    };
    let passed_parameters = find_passed_parameters(parameters, arguments);
    if is_generic {
        let generic_result = check_generic_call(
            checker,
            walker,
            arena,
            node_id,
            pos,
            func_index,
            &ordered,
            &passed_parameters,
            want,
        );
        check_filled_defaults(checker, walker, node_id, func_index, arguments);
        record_filled_contract_call(checker, func_index, arena, parameters, arguments, &ordered);
        if checker.threads {
            check_thread_call(checker, func_index, arena, &ordered, pos, &generic_result);
        }
        return generic_result;
    }
    set_ref(checker, node_id, BodyRef::Function(func_index));
    let wants: Vec<Option<Type>> = passed_parameters
        .iter()
        .map(|param| Some(checker.param_types[param.id].clone()))
        .collect();
    let saved_callee = checker.callee_index;
    checker.callee_index = func_index;
    check_arguments(
        checker,
        walker,
        arena,
        pos,
        &ordered,
        &passed_parameters,
        &wants,
    );
    checker.callee_index = saved_callee;
    check_filled_defaults(checker, walker, node_id, func_index, arguments);
    record_filled_contract_call(checker, func_index, arena, parameters, arguments, &ordered);
    checker.functions[func_index].result.clone()
}

fn record_filled_contract_call(
    checker: &mut Checker,
    func_index: i32,
    arena: &AstArena,
    parameters: &[Param],
    arguments: &[Arg],
    ordered: &[Arg],
) {
    if leaves_out_defaults(parameters, arguments) {
        let callee_scope = checker.functions[func_index].scope;
        let callee_arena = Arc::clone(&checker.scopes[callee_scope].arena);
        let written = find_written_indexes(parameters, arguments);
        let filled = fill_arguments(&callee_arena, parameters, arguments);
        record_contract_call(
            checker,
            func_index,
            arena,
            Some((&callee_arena, &written)),
            &filled,
        );
        return;
    }
    record_contract_call(checker, func_index, arena, None, ordered);
}

fn match_named_arguments<'a>(
    checker: &mut Checker,
    node_id: NodeId,
    pos: Pos,
    callee_name: &str,
    arguments: &'a [Arg],
    parameters: &[Param],
) -> Option<Cow<'a, [Arg]>> {
    let has_named = has_named_argument(arguments);
    let with_defaults = has_defaults(parameters);
    if !has_named && !with_defaults {
        return Some(Cow::Borrowed(arguments));
    }
    let argument_count = arguments.len();
    let parameter_count = parameters.len();

    let mut passed = vec![-1_i32; parameter_count];
    let mut unknown = Vec::new();
    let mut failed = false;
    let mut seen_named = false;
    for (index, argument) in arguments.iter().enumerate() {
        let index_i32 = i32::try_from(index).unwrap_or(i32::MAX);
        if let Some(argument_name) = &argument.name {
            seen_named = true;
            let parameter = find_parameter(parameters, argument_name);
            let Ok(param_slot) = usize::try_from(parameter) else {
                unknown.push(index);
                continue;
            };
            if passed[param_slot] >= 0 {
                report_error(
                    checker,
                    argument.pos,
                    "E0329",
                    &format!("parameter {} is passed twice", quote_go(argument_name)),
                );
                failed = true;
            } else {
                passed[param_slot] = index_i32;
            }
        } else if seen_named {
            report_error(
                checker,
                argument.pos,
                "E0330",
                "a positional argument cannot follow a named one; name it, or move it before the named arguments",
            );
            failed = true;
        } else if index < parameter_count {
            passed[index] = index_i32;
        }
    }
    let required = count_required(parameters);
    if !failed
        && with_defaults
        && (argument_count > parameter_count || (!has_named && argument_count < required))
    {
        report_error(
            checker,
            pos,
            "E0316",
            &format!(
                "this call passes {argument_count} arguments, the function takes {required} to {parameter_count}"
            ),
        );
        return None;
    }
    if !failed && argument_count > parameter_count {
        report_error(
            checker,
            pos,
            "E0316",
            &format!(
                "this call passes {argument_count} arguments, the function takes {parameter_count}"
            ),
        );
        return None;
    }

    for index in unknown {
        report_unknown_parameter(checker, callee_name, &arguments[index], parameters, &passed);
        failed = true;
    }
    if failed {
        return None;
    }
    for (parameter, &slot) in passed.iter().enumerate() {
        if slot < 0 && parameters[parameter].default.is_none() {
            report_error(
                checker,
                pos,
                "E0331",
                &format!(
                    "this call passes no argument for parameter {}",
                    quote_go(&parameters[parameter].name)
                ),
            );
            failed = true;
        }
    }
    if failed {
        return None;
    }

    let mut reordered = false;
    let mut ordered = Vec::with_capacity(argument_count);
    let mut order = Vec::with_capacity(argument_count);
    for &written in &passed {
        let Ok(written_slot) = usize::try_from(written) else {
            continue;
        };
        if written_slot != order.len() {
            reordered = true;
        }
        order.push(written_slot);
        ordered.push(arguments[written_slot].clone());
    }
    if !reordered {
        return Some(Cow::Borrowed(arguments));
    }
    checker.argument_orders.insert(node_id, order);
    Some(Cow::Owned(ordered))
}

fn find_parameter(parameters: &[Param], name: &str) -> i32 {
    for (index, parameter) in parameters.iter().enumerate() {
        if parameter.name == name {
            return i32::try_from(index).unwrap_or(-1);
        }
    }
    -1
}

fn report_unknown_parameter(
    checker: &mut Checker,
    callee_name: &str,
    argument: &Arg,
    parameters: &[Param],
    passed: &[i32],
) {
    let argument_name = argument.name.as_deref().unwrap_or("");
    let mut close_name = "";
    let mut close_count = 0;
    for (index, parameter) in parameters.iter().enumerate() {
        let parameter_name = parameter.name.as_str();
        if passed[index] < 0 && is_close_name(argument_name, parameter_name) {
            close_name = parameter_name;
            close_count += 1;
        }
    }
    if close_count != 1 {
        report_error(
            checker,
            argument.pos,
            "E0328",
            &format!("{callee_name} has no parameter {}", quote_go(argument_name)),
        );
        return;
    }
    let name_end = move_column(
        argument.pos,
        i32::try_from(argument_name.chars().count()).unwrap_or(0),
    );
    let rename = create_fix(
        format!("rename to {close_name}"),
        vec![create_edit(argument.pos, name_end, close_name)],
    );
    report_error_fix(
        checker,
        argument.pos,
        "E0328",
        vec![rename],
        &format!(
            "{callee_name} has no parameter {}; did you mean {}?",
            quote_go(argument_name),
            quote_go(close_name)
        ),
    );
}

fn is_close_name(left: &str, right: &str) -> bool {
    let left_chars: Vec<char> = left.chars().collect();
    let right_chars: Vec<char> = right.chars().collect();
    let left_count = left_chars.len();
    let right_count = right_chars.len();
    let longest = left_count.max(right_count);

    let mut previous: Vec<usize> = (0..=right_count).collect();
    for row in 1..=left_count {
        let mut diagonal = previous[0];
        previous[0] = row;
        for column in 1..=right_count {
            let cost = usize::from(left_chars[row - 1] != right_chars[column - 1]);
            let above = previous[column];
            let best = (diagonal + cost)
                .min(above + 1)
                .min(previous[column - 1] + 1);
            previous[column] = best;
            diagonal = above;
        }
    }
    let distance = previous[right_count];
    distance <= 2 && distance * 2 < longest
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches checkDottedCall signature"
)]
fn check_dotted_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    node_id: NodeId,
    pos: Pos,
    callee: ExprId,
    callee_id: NodeId,
    callee_pos: Pos,
    target: ExprId,
    name: &str,
    arguments: &[Arg],
    want: Option<&Type>,
) -> Type {
    let scope = checker.current;
    if let Expr::Ident {
        pos: target_pos,
        name: alias,
        ..
    } = &arena[target]
        && find_local(checker, alias) < 0
    {
        let trait_index = lookup_trait(checker, alias);
        if trait_index >= 0 {
            return check_trait_call(
                checker,
                walker,
                arena,
                node_id,
                pos,
                trait_index,
                name,
                arguments,
                want,
            );
        }
        if let Some(path) = checker.scopes[scope].modules.get(alias).cloned() {
            let module_scope = source_scope(checker, &path);
            if module_scope >= 0 {
                return check_module_call(
                    checker,
                    walker,
                    arena,
                    node_id,
                    pos,
                    callee,
                    callee_pos,
                    module_scope,
                    name,
                    arguments,
                    want,
                );
            }
            if let Some(&builtin) = checker
                .registry
                .modules
                .get(&path)
                .and_then(|module| module.functions.get(name))
            {
                return check_builtin_call(
                    checker, walker, arena, node_id, pos, arguments, builtin, want,
                );
            }
            let extension = extension_scope(checker, &path);
            if extension >= 0 && checker.scopes[extension].exports.contains_key(name) {
                return check_module_call(
                    checker, walker, arena, node_id, pos, callee, callee_pos, extension, name,
                    arguments, want,
                );
            }
            report_error(
                checker,
                callee_pos,
                "E0306",
                &format!(
                    "module {} has no function {}",
                    quote_go(&path),
                    quote_go(name)
                ),
            );
            check_arguments_loosely(checker, walker, arena, arguments);
            return Type::TVoid;
        }
        if is_dynamic_name(checker, alias) {
            return check_dynamic_of(checker, walker, arena, node_id, pos, name, arguments, want);
        }
        if report_missing_import(checker, *target_pos, alias, name) {
            check_arguments_loosely(checker, walker, arena, arguments);
            return Type::TVoid;
        }
        if let Some(&Type::TDistinct(distinct_index)) = checker.scopes[scope].types.get(alias) {
            return check_distinct_call(
                checker,
                walker,
                arena,
                node_id,
                pos,
                callee_pos,
                distinct_index,
                name,
                arguments,
            );
        }
        if is_enum_name(checker, alias) {
            return check_constructor_call(
                checker, walker, arena, node_id, callee_pos, alias, name, arguments, want,
            );
        }
        if !checker.scopes[scope].types.contains_key(alias) && starts_upper(alias) {
            let import_fixes = std_alias_path(alias)
                .map_or_default(|alias_path| vec![build_import_fix(checker, alias, alias_path)]);
            report_error_fix(
                checker,
                *target_pos,
                "E0308",
                import_fixes,
                &format!(
                    "unknown module {}; import it first, for example `import * as {alias} from \"std/...\"`",
                    quote_go(alias)
                ),
            );
            check_arguments_loosely(checker, walker, arena, arguments);
            return Type::TVoid;
        }
    }
    let module_enum = find_module_enum(checker, arena, target);
    if !module_enum.is_empty() {
        return check_constructor_call(
            checker,
            walker,
            arena,
            node_id,
            callee_pos,
            &module_enum,
            name,
            arguments,
            want,
        );
    }

    let target_type = check_expression(checker, walker, arena, target, None);
    if let Type::TStruct(index) = target_type {
        let field_index = find_field(&checker.structs[index].fields, name);
        if let Ok(field_slot) = usize::try_from(field_index) {
            let field_type = checker.structs[index].fields[field_slot].ty.clone();
            if let Type::TFunc(func) = &field_type {
                let parameter_types = func.parameters.to_vec();
                let result_type = func.result.clone();
                set_node_type(checker, callee_id, field_type);
                return check_call_through_value(
                    checker,
                    walker,
                    arena,
                    node_id,
                    pos,
                    callee,
                    arguments,
                    &parameter_types,
                    &result_type,
                );
            }
        }
    }
    let text = type_string(checker, &target_type);
    let push_fixes = build_array_push_fix(
        checker,
        arena,
        pos,
        callee_pos,
        target,
        name,
        &target_type,
        arguments.len(),
    );
    report_error_fix(
        checker,
        callee_pos,
        "E0309",
        push_fixes,
        &format!(
            "there are no method calls; call a module function such as Module.{name}(value, ...) (value has type {text})"
        ),
    );
    check_arguments_loosely(checker, walker, arena, arguments);
    Type::TVoid
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches buildArrayPushFix signature"
)]
fn build_array_push_fix(
    checker: &Checker,
    arena: &AstArena,
    call_pos: Pos,
    callee_pos: Pos,
    target: ExprId,
    name: &str,
    target_type: &Type,
    argument_count: usize,
) -> Vec<Fix> {
    if !matches!(target_type, Type::TArray(_)) || name != "push" || argument_count == 0 {
        return Vec::new();
    }
    let Expr::Ident {
        name: target_name, ..
    } = &arena[target]
    else {
        return Vec::new();
    };
    let target_pos = get_expression_pos(arena, target);
    let dot = Pos {
        line: callee_pos.line,
        column: callee_pos.column - 1,
    };
    let name_end = target_pos.column + i32::try_from(target_name.chars().count()).unwrap_or(0);
    let member_chars = i32::try_from(name.chars().count()).unwrap_or(0);
    if target_pos.line != dot.line
        || name_end != dot.column
        || call_pos.line != dot.line
        || call_pos.column != callee_pos.column + member_chars
    {
        return Vec::new();
    }
    let mut alias = find_alias(checker, "std/array");
    let is_imported = !alias.is_empty();
    if !is_imported {
        "Arrays".clone_into(&mut alias);
    }
    let mut edits = vec![
        insert_at(target_pos, format!("{alias}.push(mutable ")),
        create_edit(dot, move_column(call_pos, 1), ", "),
    ];
    if !is_imported
        && let Some(import_edit) = build_import_fix(checker, "Arrays", "std/array")
            .edits
            .into_iter()
            .next()
    {
        edits.push(import_edit);
    }
    vec![create_fix(format!("call {alias}.push"), edits)]
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches checkConstructorCall signature"
)]
fn check_constructor_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    node_id: NodeId,
    callee_pos: Pos,
    enum_name: &str,
    name: &str,
    arguments: &[Arg],
    want: Option<&Type>,
) -> Type {
    if let Some(result) = check_constructor(
        checker, walker, arena, callee_pos, enum_name, name, arguments, want,
    ) {
        if result.enum_index >= 0 {
            set_ref(
                checker,
                node_id,
                BodyRef::Constructor(result.enum_index, result.variant),
            );
        }
        return result.constructor_type;
    }
    Type::TVoid
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches checkModuleCall signature"
)]
fn check_module_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    node_id: NodeId,
    pos: Pos,
    callee: ExprId,
    callee_pos: Pos,
    module_scope: i32,
    name: &str,
    arguments: &[Arg],
    want: Option<&Type>,
) -> Type {
    let mut export_name = name;
    if checker.scopes[module_scope].path == "std/coroutine" {
        if name == "resume" {
            export_name = "resumeGenerator";
        } else if name == "send" {
            export_name = "resumeCoroutine";
        }
    }
    if export_name != name && !arguments.is_empty() && !arguments[0].is_mutable {
        report_error(
            checker,
            pos,
            "E0293",
            "Co.resume changes the generator; write Co.resume(mutable g) or Co.send(mutable g, input)",
        );
        check_arguments_loosely(checker, walker, arena, arguments);
        return Type::TVoid;
    }
    let found = exported(checker, callee_pos, module_scope, export_name);
    if matches!(found, Some(Decl::Const(_))) {
        return check_value_call(checker, walker, arena, node_id, pos, callee, arguments);
    }
    if let Some(Decl::Func(func_decl)) = found {
        let func_index = find_module_function(checker, module_scope, &func_decl);
        if func_index >= 0 {
            let alias = find_callee_alias(arena, callee).to_owned();
            check_regex_checked_use(checker, pos, func_index, &alias, name, true);
            return check_function_call(
                checker, walker, arena, node_id, pos, func_index, arguments, want,
            );
        }
    }
    check_arguments_loosely(checker, walker, arena, arguments);
    Type::TVoid
}

fn get_argument_type(checker: &Checker, arena: &AstArena, arg: &Arg) -> Type {
    get_node_type(checker, get_expression_id(arena, arg.value))
        .cloned()
        .unwrap_or(Type::TVoid)
}

fn shape_mismatch(checker: &Checker, pattern: &Type, actual: &Type, parameters: &[i32]) -> bool {
    if !contains_open(checker, pattern, parameters) {
        return false;
    }
    match pattern {
        Type::TArray(pattern_element) => {
            let Type::TArray(actual_element) = actual else {
                return true;
            };
            shape_mismatch(checker, pattern_element, actual_element, parameters)
        }
        Type::TBox(pattern_element) => {
            let Type::TBox(actual_element) = actual else {
                return true;
            };
            shape_mismatch(checker, pattern_element, actual_element, parameters)
        }
        Type::TPtr(pattern_element) => {
            let Type::TPtr(actual_element) = actual else {
                return true;
            };
            shape_mismatch(checker, pattern_element, actual_element, parameters)
        }
        Type::TGenerator(pattern_gen) => {
            let Type::TGenerator(actual_gen) = actual else {
                return true;
            };
            shape_mismatch(
                checker,
                &pattern_gen.element,
                &actual_gen.element,
                parameters,
            )
        }
        Type::TAsyncGenerator(pattern_gen) => {
            let Type::TAsyncGenerator(actual_gen) = actual else {
                return true;
            };
            shape_mismatch(
                checker,
                &pattern_gen.element,
                &actual_gen.element,
                parameters,
            )
        }
        Type::TAsync(pattern_value) => {
            let Type::TAsync(actual_value) = actual else {
                return true;
            };
            shape_mismatch(checker, pattern_value, actual_value, parameters)
        }
        Type::TMap(pattern_pair) => {
            let Type::TMap(actual_pair) = actual else {
                return true;
            };
            shape_mismatch(checker, &pattern_pair.0, &actual_pair.0, parameters)
                || shape_mismatch(checker, &pattern_pair.1, &actual_pair.1, parameters)
        }
        Type::TFunc(pattern_func) => {
            let Type::TFunc(actual_func) = actual else {
                return true;
            };
            if actual_func.parameters.len() != pattern_func.parameters.len() {
                return false;
            }
            any_shape_mismatch(
                checker,
                &pattern_func.parameters,
                &actual_func.parameters,
                parameters,
            ) || shape_mismatch(
                checker,
                &pattern_func.result,
                &actual_func.result,
                parameters,
            )
        }
        Type::TStruct(pattern_index) => {
            if let Type::TStruct(actual_index) = actual {
                let pattern_info = &checker.structs[*pattern_index];
                let actual_info = &checker.structs[*actual_index];
                if actual_info.name == pattern_info.name
                    && actual_info.module == pattern_info.module
                    && actual_info.arguments.len() == pattern_info.arguments.len()
                {
                    return any_shape_mismatch(
                        checker,
                        &pattern_info.arguments,
                        &actual_info.arguments,
                        parameters,
                    );
                }
            }
            true
        }
        Type::TEnum(pattern_index) => {
            if let Type::TEnum(actual_index) = actual {
                let pattern_info = &checker.enums[*pattern_index];
                let actual_info = &checker.enums[*actual_index];
                if actual_info.name == pattern_info.name
                    && actual_info.module == pattern_info.module
                    && actual_info.arguments.len() == pattern_info.arguments.len()
                {
                    return any_shape_mismatch(
                        checker,
                        &pattern_info.arguments,
                        &actual_info.arguments,
                        parameters,
                    );
                }
            }
            true
        }
        _ => false,
    }
}

fn any_shape_mismatch(
    checker: &Checker,
    patterns: &[Type],
    actuals: &[Type],
    parameters: &[i32],
) -> bool {
    patterns
        .iter()
        .zip(actuals)
        .any(|(pattern, actual)| shape_mismatch(checker, pattern, actual, parameters))
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches checkGenericCall signature"
)]
fn check_generic_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    node_id: NodeId,
    pos: Pos,
    func_index: i32,
    arguments: &[Arg],
    passed_parameters: &[Param],
    want: Option<&Type>,
) -> Type {
    let info = checker.functions[func_index].clone();
    let type_parameters = &info.type_parameters;
    let mut bindings = Map::default();
    if let Some(written) = checker.call_type_arguments.get(&node_id)
        && !written.is_empty()
    {
        if let Some(given) = take_type_arguments(
            checker,
            walker,
            arena,
            node_id,
            pos,
            &info.name,
            type_parameters,
            arguments,
        ) {
            for (index, &param) in type_parameters.iter().enumerate() {
                bindings.insert(param, given[index].clone());
            }
        } else {
            return Type::TVoid;
        }
    }
    if let Some(wanted) = want {
        unify(checker, &info.result, wanted, &mut bindings);
    }

    let saved_callee = checker.callee_index;
    checker.callee_index = func_index;
    check_generic_arguments(
        checker,
        walker,
        arena,
        pos,
        arguments,
        passed_parameters,
        type_parameters,
        &bindings,
    );
    checker.callee_index = saved_callee;
    for (arg, param) in arguments.iter().zip(passed_parameters) {
        let arg_type = get_argument_type(checker, arena, arg);
        let param_type = &checker.param_types[param.id];
        unify(checker, param_type, &arg_type, &mut bindings);
        bind_thread_void(checker, &info.module, param_type, &arg_type, &mut bindings);
    }

    let mut mismatch = false;
    for (arg, param) in arguments.iter().zip(passed_parameters) {
        let arg_type = get_argument_type(checker, arena, arg);
        let declared = checker.param_types[param.id].clone();
        let param_type = substitute(checker, &declared, &bindings);
        if arg_type != Type::TVoid
            && contains_open(checker, &param_type, type_parameters)
            && shape_mismatch(checker, &param_type, &arg_type, type_parameters)
        {
            let message = format!(
                "expected {}, found {}; the argument does not fit the generic parameter",
                describe_type(checker, &param_type, &arg_type),
                describe_type(checker, &arg_type, &param_type)
            );
            report_error(
                checker,
                get_expression_pos(arena, arg.value),
                "E0325",
                &message,
            );
            mismatch = true;
        }
    }

    let mut type_arguments = Vec::with_capacity(type_parameters.len());
    for &param in type_parameters {
        if let Some(bound) = bindings.get(&param) {
            type_arguments.push(bound.clone());
        } else if mismatch {
            let partial = substitute(checker, &info.result, &bindings);
            return if contains_open(checker, &partial, type_parameters) {
                Type::TVoid
            } else {
                partial
            };
        } else {
            let message = describe_unknown_parameter(checker, param, &info.name, "call");
            report_error(checker, pos, "E0220", &message);
            return Type::TVoid;
        }
    }
    let mut signature = Vec::with_capacity(1 + info.declaration.parameters.len());
    signature.push(info.result.clone());
    for parameter in &info.declaration.parameters {
        signature.push(checker.param_types[parameter.id].clone());
    }
    if !check_void_bindings(
        checker,
        pos,
        &info.name,
        type_parameters,
        &type_arguments,
        &signature,
    ) {
        return Type::TVoid;
    }
    let bounds_hold = check_bounds(
        checker,
        pos,
        &info.declaration,
        type_parameters,
        &type_arguments,
    );
    for (arg, param) in arguments.iter().zip(passed_parameters) {
        let declared = checker.param_types[param.id].clone();
        let param_type = substitute(checker, &declared, &bindings);
        let arg_type = get_argument_type(checker, arena, arg);
        checker.loose_functions = is_implicit_effect_parameter(checker, func_index, param);
        expect_type(
            checker,
            get_expression_pos(arena, arg.value),
            Some(&param_type),
            &arg_type,
        );
        checker.loose_functions = false;
    }
    let result = substitute(checker, &info.result, &bindings);
    set_ref(checker, node_id, BodyRef::Function(func_index));
    if bounds_hold && !any_type_parameter(checker, &type_arguments) {
        let file = checker.scopes[checker.current].file.clone();
        note_instance_call(
            checker,
            func_index,
            &type_arguments,
            &file,
            pos.line,
            pos.column,
        );
        let instance = add_func_instance(checker, func_index, &type_arguments);
        let body = checker.body;
        checker.bodies[body].instance_refs.insert(node_id, instance);
    }
    result
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches checkTraitCall signature"
)]
fn check_trait_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    node_id: NodeId,
    pos: Pos,
    trait_index: i32,
    name: &str,
    arguments: &[Arg],
    want: Option<&Type>,
) -> Type {
    let trait_name = checker.traits[trait_index].name.clone();
    let func_index = find_trait_func(checker, trait_index, name);
    let Ok(func_slot) = usize::try_from(func_index) else {
        report_error(
            checker,
            pos,
            "E0518",
            &format!("trait {trait_name} has no function {}", quote_go(name)),
        );
        check_arguments_loosely(checker, walker, arena, arguments);
        return Type::TVoid;
    };
    let trait_func = checker.traits[trait_index].functions[func_slot].clone();
    let parameters = &trait_func.declaration.parameters;
    let Some(ordered) = match_named_arguments(
        checker,
        node_id,
        pos,
        &format!("{trait_name}.{name}"),
        arguments,
        parameters,
    ) else {
        check_arguments_loosely(checker, walker, arena, arguments);
        return Type::TVoid;
    };
    let self_parameter = checker.traits[trait_index].self_parameter;
    let self_list = [self_parameter];
    let mut bindings = Map::default();
    if let Some(written) = checker.call_type_arguments.get(&node_id)
        && !written.is_empty()
    {
        if let Some(given) = take_type_arguments(
            checker,
            walker,
            arena,
            node_id,
            pos,
            &format!("{trait_name}.{name}"),
            &self_list,
            arguments,
        ) {
            bindings.insert(self_parameter, given[0].clone());
        } else {
            return Type::TVoid;
        }
    }
    if let Some(wanted) = want {
        unify(checker, &trait_func.result, wanted, &mut bindings);
    }

    let wants: Vec<Option<Type>> = trait_func
        .parameters
        .iter()
        .map(|param_type| {
            let param_want = substitute(checker, param_type, &bindings);
            if contains_open(checker, &param_want, &self_list) {
                None
            } else {
                Some(param_want)
            }
        })
        .collect();
    check_arguments(checker, walker, arena, pos, &ordered, parameters, &wants);
    for (arg, param_type) in ordered.iter().zip(&trait_func.parameters) {
        let arg_type = get_argument_type(checker, arena, arg);
        unify(checker, param_type, &arg_type, &mut bindings);
    }
    let self_type = if let Some(bound) = bindings.get(&self_parameter) {
        bound.clone()
    } else if !is_self_in_parameters(checker, &trait_func.parameters, &self_list) {
        let message = format!(
            "{trait_name}.{name} has Self only in its result; name the type, as in {trait_name}.{name}<Type>(...)"
        );
        report_error(checker, pos, "E0529", &message);
        return Type::TVoid;
    } else if !ordered.is_empty() && get_argument_type(checker, arena, &ordered[0]) == Type::TVoid {
        return if contains_open(checker, &trait_func.result, &self_list) {
            Type::TVoid
        } else {
            trait_func.result
        };
    } else {
        report_error(
            checker,
            pos,
            "E0522",
            &format!(
                "cannot tell which type's {trait_name}.{name} to call here; add a type annotation"
            ),
        );
        return Type::TVoid;
    };

    for (arg, param) in ordered.iter().zip(&trait_func.parameters) {
        let param_type = substitute(checker, param, &bindings);
        let arg_type = get_argument_type(checker, arena, arg);
        expect_type(
            checker,
            get_expression_pos(arena, arg.value),
            Some(&param_type),
            &arg_type,
        );
    }
    let result = substitute(checker, &trait_func.result, &bindings);

    if self_type == Type::TDynamic(trait_index) {
        check_dynamic_call(checker, node_id, pos, trait_index, func_slot);
        return result;
    }
    if !type_implements(checker, &self_type, trait_index) {
        if let Type::TParam(param) = self_type {
            let param_name = &checker.parameters[param].name;
            report_error(
                checker,
                pos,
                "E0523",
                &format!(
                    "{trait_name}.{name} needs {param_name} to implement {trait_name}; declare it as <{param_name}: {trait_name}>"
                ),
            );
        } else if is_shape_trait(checker, trait_index) {
            report_shape_problem(checker, pos, &self_type, trait_index);
        } else {
            let message = format!(
                "{} does not implement {trait_name}",
                type_string(checker, &self_type)
            );
            report_error(checker, pos, "E0524", &message);
        }
        return result;
    }
    if contains_type_parameter(checker, &self_type) {
        return result;
    }
    if is_shape_trait(checker, trait_index) {
        check_shape_visible(checker, pos, &self_type, trait_index);
    }
    if let Some(program) = find_implementation(checker, &self_type, trait_index, name) {
        set_implementation_ref(checker, node_id, program);
    } else if is_shape_trait(checker, trait_index) {
        set_shape_ref(checker, node_id, &self_type, name);
    } else {
        set_ref(
            checker,
            node_id,
            BodyRef::TraitFunction(trait_index, Box::new(SmolStr::new(name))),
        );
        let body = checker.body;
        checker.bodies[body].trait_self.insert(node_id, self_type);
    }
    result
}

struct ShapeProvider {
    prefix: String,
    type_arguments: Vec<Type>,
}

fn find_shape_provider(checker: &Checker, ty: &Type) -> Option<ShapeProvider> {
    match ty {
        Type::TBool => Some(ShapeProvider {
            prefix: "bool".to_owned(),
            type_arguments: Vec::new(),
        }),
        Type::TInt => Some(ShapeProvider {
            prefix: "int".to_owned(),
            type_arguments: Vec::new(),
        }),
        Type::TF64 => Some(ShapeProvider {
            prefix: "float".to_owned(),
            type_arguments: Vec::new(),
        }),
        Type::TChar => Some(ShapeProvider {
            prefix: "char".to_owned(),
            type_arguments: Vec::new(),
        }),
        Type::TStr => Some(ShapeProvider {
            prefix: "string".to_owned(),
            type_arguments: Vec::new(),
        }),
        Type::TArray(element) => Some(ShapeProvider {
            prefix: "array".to_owned(),
            type_arguments: vec![(**element).clone()],
        }),
        Type::TMap(pair) => Some(ShapeProvider {
            prefix: "map".to_owned(),
            type_arguments: vec![pair.1.clone()],
        }),
        Type::TEnum(index) => {
            let info = &checker.enums[*index];
            if info.module.is_empty() && info.name == "Option" {
                Some(ShapeProvider {
                    prefix: "option".to_owned(),
                    type_arguments: info.arguments.clone(),
                })
            } else {
                None
            }
        }
        Type::TStruct(index) => {
            let info = &checker.structs[*index];
            if info.tuple {
                Some(ShapeProvider {
                    prefix: format!("tuple{}", info.arguments.len()),
                    type_arguments: info.arguments.clone(),
                })
            } else {
                None
            }
        }
        _ => None,
    }
}

fn set_shape_ref(checker: &mut Checker, node_id: NodeId, self_type: &Type, name: &str) {
    if let Some(provider) = find_shape_provider(checker, self_type) {
        let suffix = if name == "toValue" {
            "ToValue"
        } else {
            "FromValue"
        };
        let function_name = format!("{}{suffix}", provider.prefix);
        for (index, info) in checker.functions.iter().enumerate() {
            if info.module == "std/shape" && info.name == function_name {
                let func_index = i32::try_from(index).unwrap_or(-1);
                set_ref(checker, node_id, BodyRef::Function(func_index));
                if !provider.type_arguments.is_empty() {
                    let instance = add_func_instance(checker, func_index, &provider.type_arguments);
                    let body = checker.body;
                    checker.bodies[body].instance_refs.insert(node_id, instance);
                }
                return;
            }
        }
        return;
    }
    let (module, type_name, type_arguments) = match self_type {
        Type::TStruct(index) => {
            let info = &checker.structs[*index];
            (
                info.module.clone(),
                info.name.clone(),
                info.arguments.clone(),
            )
        }
        Type::TEnum(index) => {
            let info = &checker.enums[*index];
            (
                info.module.clone(),
                info.name.clone(),
                info.arguments.clone(),
            )
        }
        Type::TDistinct(index) => {
            let info = &checker.distincts[*index];
            (info.module.clone(), info.name.clone(), Vec::new())
        }
        _ => return,
    };
    let function_name = shape_function_name(name, &type_name);
    for (index, info) in checker.functions.iter().enumerate() {
        if info.module == module && info.name == function_name {
            let func_index = i32::try_from(index).unwrap_or(-1);
            set_ref(checker, node_id, BodyRef::Function(func_index));
            if !type_arguments.is_empty() {
                let instance = add_func_instance(checker, func_index, &type_arguments);
                let body = checker.body;
                checker.bodies[body].instance_refs.insert(node_id, instance);
            }
            return;
        }
    }
}

fn is_self_in_parameters(checker: &Checker, parameters: &[Type], self_list: &[i32]) -> bool {
    parameters
        .iter()
        .any(|parameter| contains_open(checker, parameter, self_list))
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches takeTypeArguments signature"
)]
fn take_type_arguments(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    node_id: NodeId,
    pos: Pos,
    name: &str,
    parameters: &[i32],
    arguments: &[Arg],
) -> Option<Vec<Type>> {
    let written = checker
        .call_type_arguments
        .insert(node_id, Vec::new())
        .unwrap_or_default();
    let count = parameters.len();
    if written.len() != count {
        report_error(
            checker,
            pos,
            "E0327",
            &format!(
                "{name} takes {count} type arguments, found {}",
                written.len()
            ),
        );
        check_arguments_loosely(checker, walker, arena, arguments);
        return None;
    }
    Some(resolve_type_arguments(checker, &written, parameters))
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches checkDistinctCall signature"
)]
fn check_distinct_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    node_id: NodeId,
    pos: Pos,
    callee_pos: Pos,
    distinct_index: i32,
    name: &str,
    arguments: &[Arg],
) -> Type {
    set_ref(checker, node_id, BodyRef::Distinct(distinct_index));
    let info = checker.distincts[distinct_index].clone();
    let distinct_type = Type::TDistinct(distinct_index);
    let base = info.base.unwrap_or(Type::TVoid);
    let unwrap = find_unwrap_name(checker, distinct_index);

    let is_from = name == "from";
    let is_check = name == "check" && info.refined;
    if is_from || is_check {
        if info.opaque && info.module != checker.scopes[checker.current].path {
            report_error(
                checker,
                callee_pos,
                "E0321",
                &format!(
                    "{}.{name} is not available outside module {}: {} is an opaque distinct type",
                    info.name,
                    quote_go(&info.module),
                    info.name
                ),
            );
        }
    } else if name != unwrap && !(name == HIDDEN_UNWRAP && is_in_shape_to_value(checker)) {
        let functions = if info.refined {
            format!("from, check and {unwrap}")
        } else {
            format!("from and {unwrap}")
        };
        report_error(
            checker,
            callee_pos,
            "E0322",
            &format!(
                "{} has no function {}; a distinct type has {functions}",
                info.name,
                quote_go(name)
            ),
        );
        check_arguments_loosely(checker, walker, arena, arguments);
        return Type::TVoid;
    }
    if arguments.len() != 1 {
        report_error(
            checker,
            pos,
            "E0311",
            &format!(
                "{}.{name} takes 1 arguments, found {}",
                info.name,
                arguments.len()
            ),
        );
        check_arguments_loosely(checker, walker, arena, arguments);
        return Type::TVoid;
    }

    let value = arguments[0].value;
    let value_pos = get_expression_pos(arena, value);
    if is_from || is_check {
        let value_type = check_expression(checker, walker, arena, value, Some(&base));
        expect_type(checker, value_pos, Some(&base), &value_type);
        if is_check {
            return find_check_type(checker, distinct_index);
        }
        prove_refined_from(checker, distinct_index, arena, value);
        return distinct_type;
    }
    let value_type = check_expression(checker, walker, arena, value, Some(&distinct_type));
    expect_type(checker, value_pos, Some(&distinct_type), &value_type);
    base
}

fn is_in_shape_to_value(checker: &Checker) -> bool {
    checker
        .bodies
        .get(checker.body)
        .is_some_and(|body| body.kind == "func" && is_shape_to_value_name(&body.name))
}

fn find_unwrap_name(checker: &Checker, distinct_index: i32) -> String {
    let mut underlying = Type::TDistinct(distinct_index);
    while let Type::TDistinct(index) = underlying {
        let Some(base) = &checker.distincts[index].base else {
            break;
        };
        underlying = base.clone();
    }
    let mut text = type_string(checker, &underlying);
    if let Some(angle) = text.find('<') {
        text.truncate(angle);
    }
    let mut chars = text.chars();
    let Some(first) = chars.next() else {
        return "to".to_owned();
    };
    format!("to{}{}", first.to_ascii_uppercase(), chars.as_str())
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches checkDynamicOf signature"
)]
fn check_dynamic_of(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    node_id: NodeId,
    pos: Pos,
    name: &str,
    arguments: &[Arg],
    want: Option<&Type>,
) -> Type {
    if name != "of" {
        report_error(
            checker,
            pos,
            "E1024",
            &format!("Dynamic has no function {name}; Dynamic.of(value) is its only function"),
        );
        check_arguments_loosely(checker, walker, arena, arguments);
        return Type::TVoid;
    }
    if arguments.len() != 1 || arguments[0].name.is_some() || arguments[0].is_mutable {
        report_error(checker, pos, "E1024", "Dynamic.of takes one value");
        check_arguments_loosely(checker, walker, arena, arguments);
        return Type::TVoid;
    }
    let Some(Type::TDynamic(trait_index)) = want else {
        report_error(
            checker,
            pos,
            "E1024",
            "Dynamic.of needs an expected Dynamic<Trait> type; annotate it, as in `const item: Dynamic<Show> = Dynamic.of(value)`",
        );
        check_arguments_loosely(checker, walker, arena, arguments);
        return Type::TVoid;
    };
    let trait_index = *trait_index;
    let value_type = check_expression(checker, walker, arena, arguments[0].value, None);
    let result = Type::TDynamic(trait_index);
    if value_type == Type::TVoid {
        return result;
    }
    let trait_name = checker.traits[trait_index].name.clone();
    if !type_implements(checker, &value_type, trait_index) {
        if let Type::TParam(parameter) = value_type {
            let parameter_name = &checker.parameters[parameter].name;
            report_error(
                checker,
                arguments[0].pos,
                "E0523",
                &format!(
                    "Dynamic.of needs {parameter_name} to implement {trait_name}; declare it as <{parameter_name}: {trait_name}>"
                ),
            );
        } else {
            let message = format!(
                "{} does not implement {trait_name}",
                type_string(checker, &value_type)
            );
            report_error(checker, arguments[0].pos, "E0524", &message);
        }
        return result;
    }
    if !contains_type_parameter(checker, &value_type) {
        let trait_functions = checker.traits[trait_index].functions.clone();
        for trait_function in trait_functions {
            find_implementation(checker, &value_type, trait_index, &trait_function.name);
        }
    }
    let body = checker.body;
    checker.bodies[body].trait_self.insert(node_id, value_type);
    result
}

fn check_dynamic_call(
    checker: &mut Checker,
    node_id: NodeId,
    pos: Pos,
    trait_index: i32,
    func_index: usize,
) {
    if is_self_mutable(checker, trait_index, func_index) {
        let trait_info = &checker.traits[trait_index];
        let trait_name = &trait_info.name;
        let function_name = &trait_info.functions[func_index].name;
        report_error(
            checker,
            pos,
            "E1025",
            &format!(
                "{trait_name}.{function_name} takes a mutable Self, and a Dynamic<{trait_name}> cannot be passed to it: its value is shared by every copy"
            ),
        );
        return;
    }
    let body = checker.body;
    checker.bodies[body]
        .trait_self
        .insert(node_id, Type::TDynamic(trait_index));
}
