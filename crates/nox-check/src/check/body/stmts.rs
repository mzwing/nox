//! Statement checking, loop borrow rules, narrowing transitions, and statement-level mutable-conflict detection

use std::sync::Arc;

use nox_syntax::arena::{AstArena, ExprId, PatId, StmtId};
use nox_syntax::ast::{
    Block, Expr, LoopReference, NodeId, Pos, Stmt, TypeExpr, YieldBinding, collect_chain,
    find_chain_child,
};
use nox_syntax::fixes::{Fix, create_edit, create_fix, insert_at};
use nox_syntax::parser::quote_go;
use smol_str::SmolStr;

use crate::check::analysis::deadcode::check_dead_code;
use crate::check::body::asynccheck::{
    check_discarded_name, check_discarded_pattern, holds_handle, report_unused_handle,
};
use crate::check::body::asyncgenerators::check_stream_yield;
use crate::check::body::asyncvoid::is_void_instance;
use crate::check::body::exprs::{
    check_const_write, check_contents_change, check_expression, check_no_mutable_escape,
    describe_place, expect_type, find_assigned_local,
};
use crate::check::body::fixedarrays::{seed_counter_fact, seed_range_facts};
use crate::check::body::forawait::{
    check_for_await_place, find_stream_element, report_mutable_stream_loop,
    report_plain_stream_loop,
};
use crate::check::body::funcvalues::mark_captured_write;
use crate::check::body::match_expr::{check_destructure, check_is, check_match};
use crate::check::body::patterns::{
    are_arguments_irrefutable, bind_pattern_locals, collect_pattern_locals, end_narrowing,
    find_narrowable, find_other_variant, get_pattern_id, set_narrowed,
};
use crate::check::buildconditions::record_build_condition;
use crate::check::check::{
    BindingKind, BlockContext, BodyRef, Checker, LoopBorrow, Walker, declare_local, find_local,
    get_expression_id, get_expression_pos, get_local, get_node_type, get_ref, is_conditional,
    is_contents_type, is_numeric, mark_assigned, pop_scope, push_scope, report_error,
    report_error_fix, set_binding, set_node_type, type_string,
};
use crate::check::contracts::{
    prove_result, reject_delegated_results, seed_loop_facts, seed_pattern_facts, seed_result_local,
};
use crate::check::operands::{
    check_divisor, check_shift_count, collect_assigned_in_block, collect_assigned_in_expr,
    collect_assigned_in_statement, narrow_by_condition, record_constant_local,
};
use crate::check::pathends::{find_c_for_open_path, find_while_open_path, is_path_ending_call};
use crate::check::resolve::{enter_typeof_chain, find_tuple_type, resolve_type};
use crate::check::simdtypes::{check_vector_operator, is_vector};
use crate::collections::Map;
use crate::types::{GeneratorType, Type, is_integer};

/// Type-checks every statement inside `block`
pub fn check_block(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    block: &Block,
) {
    push_scope(checker);
    for &statement in &block.statements {
        check_statement(checker, walker, arena, statement);
    }
    check_dead_code(checker, arena, block);
    pop_scope(checker);
}

/// Type-checks one statement node
pub fn check_statement(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    stmt_id: StmtId,
) {
    stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
        check_statement_inner(checker, walker, arena, stmt_id);
    });
}

fn check_statement_inner(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    stmt_id: StmtId,
) {
    // Emit runs mutable calls before the rest of the statement, so a read anywhere in it sees writes
    match &arena[stmt_id] {
        Stmt::VarStmt(data) => end_expression_narrowing(checker, arena, data.value),
        Stmt::YieldStmt(data) => end_expression_narrowing(checker, arena, data.value),
        Stmt::AssignStmt { target, value, .. } | Stmt::CompoundAssignStmt { target, value, .. } => {
            end_expression_narrowing(checker, arena, *target);
            end_expression_narrowing(checker, arena, *value);
        }
        Stmt::ExprStmt { expression, .. } => end_expression_narrowing(checker, arena, *expression),
        Stmt::ReturnStmt {
            value: Some(returned),
            ..
        } => {
            end_expression_narrowing(checker, arena, *returned);
        }
        Stmt::IfStmt(data) => end_expression_narrowing(checker, arena, data.condition),
        Stmt::ForStmt(data) => end_expression_narrowing(checker, arena, data.iterable),
        _ => {}
    }

    match &arena[stmt_id] {
        Stmt::BlockStmt(block) => check_block(checker, walker, arena, block),
        Stmt::VarStmt(data) => check_variable(
            checker,
            walker,
            arena,
            data.id,
            data.pos,
            data.is_mutable,
            &data.name,
            data.pattern,
            data.ty.as_ref(),
            data.value,
        ),
        Stmt::AssignStmt { pos, target, value } => {
            check_assignment(checker, walker, arena, *pos, *target, "=", *value);
        }
        Stmt::CompoundAssignStmt {
            pos,
            target,
            operator,
            value,
        } => check_assignment(checker, walker, arena, *pos, *target, operator, *value),
        Stmt::ExprStmt { pos, expression } => {
            check_expression_statement(checker, walker, arena, *pos, *expression);
        }
        Stmt::ReturnStmt { pos, value } => check_return(checker, walker, arena, *pos, *value),
        Stmt::IfStmt(data) => check_if(
            checker,
            walker,
            arena,
            data.condition,
            &data.then,
            data.or_else,
        ),
        Stmt::WhileStmt(data) => {
            check_while(
                checker,
                walker,
                arena,
                data.pos,
                &data.label,
                data.condition,
                &data.body,
            );
        }
        Stmt::CForStmt(data) => check_c_for(
            checker,
            walker,
            arena,
            data.pos,
            &data.label,
            data.init,
            data.condition,
            data.step,
            &data.body,
        ),
        Stmt::ForStmt(data) => check_for(
            checker,
            walker,
            arena,
            data.id,
            data.pos,
            &data.label,
            &data.name,
            data.iterable,
            &data.body,
            data.reference.as_ref(),
            data.await_pos,
        ),
        Stmt::BreakStmt { pos, label } => check_loop_exit(
            checker,
            *pos,
            label,
            "break",
            "E0233",
            "break must be inside a loop",
        ),
        Stmt::ContinueStmt { pos, label } => check_loop_exit(
            checker,
            *pos,
            label,
            "continue",
            "E0234",
            "continue must be inside a loop",
        ),
        Stmt::YieldStmt(data) => check_yield(
            checker,
            walker,
            arena,
            data.pos,
            data.value,
            data.delegate,
            data.binding.as_ref(),
        ),
    }

    check_mutable_conflicts(checker, arena, stmt_id);
}

fn check_loop_exit(
    checker: &mut Checker,
    pos: Pos,
    label: &str,
    word: &str,
    code: &str,
    message: &str,
) {
    if !checker.blocks.is_empty() {
        // Inside a block expression only its own loops can be left
        let reaches = if label.is_empty() {
            checker.loops == 0 && has_outer_loops(checker)
        } else {
            !has_label(&checker.labels, label) && has_outer_label(checker, label)
        };
        if reaches {
            report_error(
                checker,
                pos,
                "E0932",
                &format!(
                    "{word} cannot leave a block expression; it can only leave a loop inside the block"
                ),
            );
            return;
        }
    }
    if label.is_empty() {
        if checker.loops == 0 {
            report_error(checker, pos, code, message);
        }
        return;
    }
    if has_label(&checker.labels, label) {
        return;
    }
    report_error(
        checker,
        pos,
        "E0916",
        &format!("no enclosing loop is labeled \"{label}\""),
    );
}

fn has_outer_loops(checker: &Checker) -> bool {
    checker.blocks.iter().any(|context| context.loops > 0)
}

fn has_outer_label(checker: &Checker, label: &str) -> bool {
    checker
        .blocks
        .iter()
        .any(|context| has_label(&context.labels, label))
}

fn has_label(labels: &[SmolStr], label: &str) -> bool {
    labels.iter().any(|name| name.as_str() == label)
}

fn enter_loop(checker: &mut Checker, pos: Pos, label: &str) {
    checker.loops += 1;
    if label.is_empty() {
        return;
    }
    if has_label(&checker.labels, label) || has_outer_label(checker, label) {
        report_error(
            checker,
            pos,
            "E0917",
            &format!("label \"{label}\" is already used by an enclosing loop"),
        );
    }
    checker.labels.push(SmolStr::new(label));
}

fn leave_loop(checker: &mut Checker, label: &str) {
    checker.loops -= 1;
    if !label.is_empty() {
        checker.labels.pop();
    }
}

fn check_condition(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    condition: ExprId,
) {
    let found = check_expression(checker, walker, arena, condition, Some(&Type::TBool));
    expect_type(
        checker,
        get_expression_pos(arena, condition),
        Some(&Type::TBool),
        &found,
    );
}

#[expect(
    clippy::too_many_arguments,
    reason = "mirrors VarStmt fields directly from statement dispatch"
)]
fn check_variable(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    node_id: NodeId,
    pos: Pos,
    is_mutable: bool,
    name: &str,
    pattern: Option<PatId>,
    ty: Option<&TypeExpr>,
    value: ExprId,
) {
    if let Some(declared_pattern) = pattern {
        check_destructure(
            checker,
            walker,
            arena,
            is_mutable,
            declared_pattern,
            ty,
            value,
        );
        check_discarded_pattern(checker, arena, declared_pattern);
        return;
    }

    let want = if let Some(type_expression) = ty {
        let busy_key = format!("typeof|{name}");
        checker.busy.insert(busy_key.clone(), true);
        let saved_chain = enter_typeof_chain(checker, name);
        let resolved = resolve_type(checker, type_expression);
        checker.typeof_chain = saved_chain;
        checker.busy.insert(busy_key, false);
        Some(resolved)
    } else {
        None
    };
    let error_count = checker.errors.len();
    let mut found = check_expression(checker, walker, arena, value, want.as_ref());
    if let Some(declared) = want {
        expect_type(
            checker,
            get_expression_pos(arena, value),
            Some(&declared),
            &found,
        );
        found = declared;
    }

    if found == Type::TVoid && checker.errors.len() == error_count {
        report_error(checker, pos, "E0225", "this expression has no value");
    }
    check_discarded_name(checker, pos, name, &found);
    let local = declare_local(checker, node_id, pos, name, found, is_mutable, false);
    if is_mutable && name != "_" {
        let let_pos = if is_loop_source(arena, value) {
            checker.scopes[checker.current]
                .facts
                .let_positions
                .get(&node_id)
                .copied()
                .unwrap_or(Pos { line: 0, column: 0 })
        } else {
            pos
        };
        let entry = &mut checker.bodies[checker.body].locals[local];
        entry.let_line = let_pos.line;
        entry.let_column = let_pos.column;
    }
    set_binding(checker, local, arena, value, BindingKind::Plain);
    record_constant_local(checker, local, arena, value);
    seed_result_local(checker, local, arena, value);
}

fn is_loop_source(arena: &AstArena, value: ExprId) -> bool {
    matches!(&arena[value], Expr::Ident { name, .. } if name.starts_with("__for_"))
}

fn check_assignment(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    target: ExprId,
    operator: &str,
    value: ExprId,
) {
    if check_const_write(checker, pos, arena, target, false) {
        check_expression(checker, walker, arena, value, None);
        return;
    }

    // Writing a local does not read it, except mutable parameters whose mutations callers observe
    let mut written_local = -1;
    let mut was_used = false;
    if let Expr::Ident {
        pos: target_pos,
        name: target_name,
        ..
    } = &arena[target]
    {
        let found = find_local(checker, target_name);
        if operator == "="
            && found >= 0
            && !(get_local(checker, found).param && get_local(checker, found).is_mutable)
        {
            written_local = found;
            was_used = get_local(checker, found).used;
            let body = checker.body;
            checker.bodies[body].locals[found].writes.push(*target_pos);
        }
    }
    checker.assigning_id = get_expression_id(arena, target);
    let target_type = check_expression(checker, walker, arena, target, None);
    checker.assigning_id = -1;
    if written_local >= 0 {
        let body = checker.body;
        checker.bodies[body].locals[written_local].used = was_used;
    }

    // A map element has no old value to combine with, so only plain assignment writes one
    if operator != "="
        && let Expr::IndexExpr {
            target: map_target, ..
        } = &arena[target]
        && matches!(
            get_node_type(checker, get_expression_id(arena, *map_target)),
            Some(Type::TMap(..))
        )
    {
        report_error(
            checker,
            pos,
            "E0226",
            "only variables, fields and array elements take a compound assignment",
        );
        check_expression(checker, walker, arena, value, None);
        return;
    }

    let root = find_assigned_local(checker, arena, target);
    if root >= 0 {
        mark_assigned(checker, root);
    }
    let is_whole = matches!(&arena[target], Expr::Ident { .. });
    if root < 0 {
        report_error(
            checker,
            pos,
            "E0226",
            "only variables, fields and array elements can be assigned",
        );
    } else if is_whole {
        let info = get_local(checker, root);
        let binding = info.binding;
        let is_param = info.param;
        let is_mutable = info.is_mutable;
        let quoted = quote_go(&info.name);
        if binding == BindingKind::Reference {
            report_error(
                checker,
                pos,
                "E0958",
                &format!(
                    "loop element {quoted} cannot be assigned whole; `mutable` reaches its fields and elements, so assign those, or write an index loop to replace the element"
                ),
            );
        } else if is_param && is_mutable {
            report_error(
                checker,
                pos,
                "E0949",
                &format!(
                    "mutable parameter {quoted} cannot be assigned whole; `mutable` reaches its fields and elements, so return the new value instead"
                ),
            );
        } else if !is_mutable {
            report_error(
                checker,
                pos,
                "E0227",
                &format!("{quoted} is constant; declare it with `let` to change it"),
            );
        } else {
            mark_captured_write(checker, root);
        }
    } else {
        check_contents_change(checker, pos, root, arena, target, false);
    }
    if !is_whole {
        check_no_mutable_escape(checker, arena, value);
    }
    if operator != "=" {
        check_compound_operand(checker, walker, arena, pos, &target_type, operator, value);
        end_narrowing(checker, root);
        return;
    }
    let value_type = check_expression(checker, walker, arena, value, Some(&target_type));
    // Effect pass tracks what a local holds, so loose function assignments need not fit its type yet
    checker.loose_functions = is_whole;
    expect_type(
        checker,
        get_expression_pos(arena, value),
        Some(&target_type),
        &value_type,
    );
    checker.loose_functions = false;
    end_narrowing(checker, root);
}

fn check_compound_operand(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    target_type: &Type,
    operator: &str,
    value: ExprId,
) {
    let target_text = type_string(checker, target_type);
    if operator == "++" || operator == "--" {
        if !is_integer(target_type) {
            report_error(
                checker,
                pos,
                "E0963",
                &format!(
                    "{operator} needs an integer variable, found {target_text}; write `x += 1.0` for a float"
                ),
            );
            check_expression(checker, walker, arena, value, None);
            return;
        }
        check_expression(checker, walker, arena, value, Some(target_type));
        return;
    }
    let value_type = check_expression(checker, walker, arena, value, Some(target_type));
    let arithmetic = operator.strip_suffix('=').unwrap_or(operator);
    if is_vector(target_type) || is_vector(&value_type) {
        check_vector_operator(checker, pos, arithmetic, target_type, &value_type);
        return;
    }
    let value_text = type_string(checker, &value_type);
    if &value_type == target_type {
        if arithmetic == "/" || arithmetic == "%" {
            check_divisor(checker, arena, value, target_type);
        } else if arithmetic == "<<" || arithmetic == ">>" {
            check_shift_count(checker, arena, value, target_type);
        }
    }
    if &value_type != target_type {
        report_error(
            checker,
            pos,
            "E0962",
            &format!(
                "{operator} needs a value of the same type as its target, found {target_text} and {value_text}"
            ),
        );
        return;
    }
    let allowed = match arithmetic {
        "+" if *target_type == Type::TStr => true,
        "+" | "-" | "*" | "/" | "%" => is_numeric(target_type),
        _ => is_integer(target_type),
    };
    if !allowed {
        report_error(
            checker,
            pos,
            "E0962",
            &format!("{operator} cannot be applied to {target_text}"),
        );
    }
}

fn check_expression_statement(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    expression: ExprId,
) {
    if let Expr::MatchExpr {
        pos: match_pos,
        data,
        ..
    } = &arena[expression]
    {
        check_match(
            checker,
            walker,
            arena,
            *match_pos,
            data.subject,
            &data.arms,
            None,
            false,
        );
        return;
    }
    if is_conditional(arena, expression) {
        report_error(
            checker,
            get_expression_pos(arena, expression),
            "E0934",
            "the value of a conditional expression must be used; write an `if` statement instead",
        );
        return;
    }
    check_expression(checker, walker, arena, expression, None);

    let expression_id = get_expression_id(arena, expression);
    if get_node_type(checker, expression_id).is_some_and(|ty| holds_handle(checker, ty)) {
        report_unused_handle(checker, pos);
        return;
    }

    let stands_alone = matches!(
        &arena[expression],
        Expr::CallExpr { .. } | Expr::AwaitExpr { .. }
    );
    if stands_alone {
        if get_node_type(checker, expression_id).is_some_and(|found| is_result(checker, found)) {
            report_error(
                checker,
                pos,
                "E0229",
                "this call returns a Result that is not checked; handle it, or discard it with `const _ = ...`",
            );
        }
    } else {
        report_error(checker, pos, "E0228", "this expression does nothing");
    }
}

fn check_return(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    value: Option<ExprId>,
) {
    if !checker.blocks.is_empty() {
        check_block_return(checker, walker, arena, pos, value);
        return;
    }
    if checker.generator {
        if value.is_some() {
            report_error(
                checker,
                pos,
                "E0292",
                "return in a generator takes no value; yield the value, then return",
            );
        }
        return;
    }
    if checker.inferring {
        if let Some(inferred) = value {
            check_no_mutable_escape(checker, arena, inferred);
            check_expression(checker, walker, arena, inferred, None);
        }
        return;
    }
    let want = checker.result_type.clone();
    if let Some(expression) = value {
        check_no_mutable_escape(checker, arena, expression);
        let errors_before = checker.errors.len();
        let found = check_expression(checker, walker, arena, expression, Some(&want));
        if want == Type::TVoid {
            // An instance whose T is void may still write `return expr` of type void
            if !(found == Type::TVoid && is_void_instance(checker)) {
                report_error(checker, pos, "E0231", "this function returns nothing");
            }
            return;
        }
        expect_type(
            checker,
            get_expression_pos(arena, expression),
            Some(&want),
            &found,
        );
        if checker.errors.len() == errors_before && checker.bodies[checker.body].arrow_depth == 0 {
            prove_result(checker, arena, expression);
        }
    } else if want != Type::TVoid {
        let text = type_string(checker, &want);
        report_error(
            checker,
            pos,
            "E0230",
            &format!("this function must return a {text}"),
        );
    }
}

/// Type-checks a block expression and returns its resulting type
pub fn check_block_expression(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    expression: ExprId,
    want: Option<&Type>,
) -> Type {
    if let Expr::BlockExpr { pos, block, .. } = &arena[expression] {
        return check_block_body(checker, walker, arena, *pos, block, want);
    }
    Type::TVoid
}

/// Type-checks a block body used as an expression value with optional expected type
pub fn check_block_body(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    block: &Block,
    want: Option<&Type>,
) -> Type {
    let context = BlockContext {
        result: want.cloned(),
        returns: 0,
        loops: checker.loops,
        labels: std::mem::take(&mut checker.labels),
        cond: block.pos != pos,
        reported: false,
    };
    checker.blocks.push(context);
    checker.loops = 0;
    check_block(checker, walker, arena, block);
    let Some(finished) = checker.blocks.pop() else {
        return Type::TVoid;
    };
    checker.loops = finished.loops;
    checker.labels = finished.labels;
    if finished.returns == 0 {
        report_error(
            checker,
            pos,
            "E0933",
            "a block expression needs `return value`; Narra has no object literals, so write a struct literal such as `Point { x: 1 }`",
        );
        return Type::TVoid;
    }
    if !ends_in_return(checker, checker.body, arena, block) {
        report_error(
            checker,
            pos,
            "E0931",
            "a block expression must end every path with `return value`",
        );
    }
    finished.result.unwrap_or(Type::TVoid)
}

fn check_block_return(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    value: Option<ExprId>,
) {
    let last = checker.blocks.len() - 1;
    checker.blocks[last].returns += 1;
    let Some(expression) = value else {
        report_error(
            checker,
            pos,
            "E0931",
            "a block expression must end every path with `return value`",
        );
        return;
    };
    check_no_mutable_escape(checker, arena, expression);
    let expected = checker.blocks[last].result.clone();
    let error_count = checker.errors.len();
    let found = check_expression(checker, walker, arena, expression, expected.as_ref());
    if found == Type::TVoid {
        if checker.errors.len() == error_count {
            if checker.blocks[last].cond {
                if !checker.blocks[last].reported {
                    checker.blocks[last].reported = true;
                    report_error(
                        checker,
                        pos,
                        "E0934",
                        "both branches of a conditional expression must have a value",
                    );
                }
            } else {
                report_error(
                    checker,
                    pos,
                    "E0931",
                    "a block expression must end every path with `return value`",
                );
            }
        }
        return;
    }
    if expected.is_some() {
        expect_type(
            checker,
            get_expression_pos(arena, expression),
            expected.as_ref(),
            &found,
        );
    } else {
        checker.blocks[last].result = Some(found);
    }
}

fn ends_in_return(checker: &Checker, body_index: i32, arena: &AstArena, block: &Block) -> bool {
    block
        .statements
        .last()
        .is_some_and(|&statement| statement_ends_in_return(checker, body_index, arena, statement))
}

fn statement_ends_in_return(
    checker: &Checker,
    body_index: i32,
    arena: &AstArena,
    stmt_id: StmtId,
) -> bool {
    match &arena[stmt_id] {
        Stmt::ReturnStmt { .. } => true,
        Stmt::BlockStmt(block) => ends_in_return(checker, body_index, arena, block),
        Stmt::IfStmt(data) => if_branches_match(
            checker,
            body_index,
            arena,
            &data.then,
            data.or_else,
            ends_in_return,
            statement_ends_in_return,
        ),
        Stmt::ExprStmt { expression, .. } => {
            is_path_ending_call(checker, body_index, arena, *expression)
                || match_ends_in_return(checker, body_index, arena, *expression)
        }
        Stmt::WhileStmt(data) => {
            find_while_open_path(arena, &data.label, data.condition, &data.body).is_none()
        }
        Stmt::CForStmt(data) => {
            find_c_for_open_path(arena, &data.label, data.condition, &data.body).is_none()
        }
        _ => false,
    }
}

fn if_branches_match(
    checker: &Checker,
    body_index: i32,
    arena: &AstArena,
    then: &Block,
    or_else: Option<StmtId>,
    check_block_fn: fn(&Checker, i32, &AstArena, &Block) -> bool,
    check_stmt_fn: fn(&Checker, i32, &AstArena, StmtId) -> bool,
) -> bool {
    let mut current_then = then;
    let mut current_else = or_else;
    while let Some(other) = current_else {
        if !check_block_fn(checker, body_index, arena, current_then) {
            return false;
        }
        if let Stmt::IfStmt(data) = &arena[other] {
            current_then = &data.then;
            current_else = data.or_else;
            continue;
        }
        return check_stmt_fn(checker, body_index, arena, other);
    }
    false
}

fn match_ends_in_return(
    checker: &Checker,
    body_index: i32,
    arena: &AstArena,
    expr_id: ExprId,
) -> bool {
    let Expr::MatchExpr { data, .. } = &arena[expr_id] else {
        return false;
    };
    if data.arms.is_empty() {
        return false;
    }
    for arm in &data.arms {
        if let Some(arm_block) = &arm.block {
            if !ends_in_return(checker, body_index, arena, arm_block) {
                return false;
            }
        } else if let Some(arm_body) = arm.body {
            if !is_path_ending_call(checker, body_index, arena, arm_body) {
                return false;
            }
        } else {
            return false;
        }
    }
    true
}

struct IfFacts {
    subject: i32,
    other_variant: i32,
}

fn check_if(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    condition: ExprId,
    then: &Block,
    or_else: Option<StmtId>,
) {
    let mut open_scopes = 0;
    let mut current_condition = condition;
    let mut current_then = then;
    let mut current_else = or_else;
    loop {
        let facts = check_if_branch(
            checker,
            walker,
            arena,
            current_condition,
            current_then,
            current_else,
        );
        if let Some(other) = current_else {
            push_scope(checker);
            open_scopes += 1;
            if facts.other_variant >= 0 {
                set_narrowed(checker, facts.subject, facts.other_variant);
            }
            narrow_by_condition(checker, arena, current_condition, false);
            if let Stmt::IfStmt(data) = &arena[other] {
                end_expression_narrowing(checker, arena, data.condition);
                current_condition = data.condition;
                current_then = &data.then;
                current_else = data.or_else;
                continue;
            }
            check_statement(checker, walker, arena, other);
        } else if diverges(checker, checker.body, arena, current_then) {
            if facts.other_variant >= 0 {
                set_narrowed(checker, facts.subject, facts.other_variant);
            }
            narrow_by_condition(checker, arena, current_condition, false);
        }
        break;
    }
    for _ in 0..open_scopes {
        pop_scope(checker);
    }
}

fn check_if_branch(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    condition: ExprId,
    then: &Block,
    or_else: Option<StmtId>,
) -> IfFacts {
    let (test_pattern, tested_value, subject) = if let Expr::IsExpr {
        id: test_id,
        pos: test_pos,
        subject: test_subject,
        pattern,
    } = &arena[condition]
    {
        let found = check_is(
            checker,
            walker,
            arena,
            *test_pos,
            *test_subject,
            *pattern,
            true,
        );
        set_node_type(checker, *test_id, found.clone());
        expect_type(checker, *test_pos, Some(&Type::TBool), &found);
        (
            Some(*pattern),
            Some(*test_subject),
            find_narrowable(checker, arena, *test_subject),
        )
    } else {
        check_condition(checker, walker, arena, condition);
        (None, None, -1)
    };
    record_build_condition(checker, arena, condition, then, or_else);

    let (enum_index, mut variant_index) = if let Some(tested_pattern) = test_pattern
        && let BodyRef::Constructor(test_enum, test_variant) =
            *get_ref(checker, get_pattern_id(arena, tested_pattern))
    {
        (test_enum, test_variant)
    } else {
        (-1, -1)
    };
    if subject < 0 {
        variant_index = -1;
    }

    push_scope(checker);
    if let Some(bound_pattern) = test_pattern {
        let mut locals = Vec::new();
        collect_pattern_locals(checker, arena, bound_pattern, &mut locals);
        bind_pattern_locals(checker, &locals);
        if let Some(tested_subject) = tested_value {
            seed_pattern_facts(checker, arena, tested_subject, bound_pattern);
        }
    }
    if variant_index >= 0 {
        set_narrowed(checker, subject, variant_index);
    }
    narrow_by_condition(checker, arena, condition, true);
    for &statement in &then.statements {
        check_statement(checker, walker, arena, statement);
    }
    check_dead_code(checker, arena, then);
    pop_scope(checker);

    let other_variant = if test_pattern
        .is_some_and(|field_pattern| !are_arguments_irrefutable(checker, arena, field_pattern))
    {
        -1
    } else {
        find_other_variant(checker, enum_index, variant_index)
    };
    IfFacts {
        subject,
        other_variant,
    }
}

fn check_while(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    label: &str,
    condition: ExprId,
    body: &Block,
) {
    end_loop_narrowing(checker, arena, Some(condition), body);
    check_condition(checker, walker, arena, condition);
    enter_loop(checker, pos, label);
    push_scope(checker);
    narrow_by_condition(checker, arena, condition, true);
    check_block(checker, walker, arena, body);
    pop_scope(checker);
    leave_loop(checker, label);
}

#[expect(
    clippy::too_many_arguments,
    reason = "mirrors CForStmt fields directly from statement dispatch"
)]
fn check_c_for(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    label: &str,
    init: Option<StmtId>,
    condition: Option<ExprId>,
    step: Option<StmtId>,
    body: &Block,
) {
    push_scope(checker);
    if let Some(declaration) = init {
        check_statement(checker, walker, arena, declaration);
    }
    end_loop_narrowing(checker, arena, condition, body);
    let mut step_names = Vec::new();
    if let Some(step_statement) = step {
        collect_assigned_in_statement(arena, step_statement, &mut step_names);
    }
    end_narrowing_names(checker, &step_names);
    let mut assigned_names = Vec::new();
    if let Some(tested_condition) = condition {
        collect_assigned_in_expr(arena, tested_condition, &mut assigned_names);
    }
    collect_assigned_in_block(arena, body, &mut assigned_names);
    seed_counter_fact(checker, arena, init, condition, step, &assigned_names);
    if let Some(loop_condition) = condition {
        let found = check_expression(checker, walker, arena, loop_condition, Some(&Type::TBool));
        if found != Type::TBool {
            let found_text = type_string(checker, &found);
            report_error(
                checker,
                get_expression_pos(arena, loop_condition),
                "E0959",
                &format!("the condition of a for loop must be a bool, found {found_text}"),
            );
        }
    }
    enter_loop(checker, pos, label);
    push_scope(checker);
    if let Some(held_condition) = condition {
        narrow_by_condition(checker, arena, held_condition, true);
    }
    check_block(checker, walker, arena, body);
    pop_scope(checker);
    leave_loop(checker, label);
    end_narrowing_names(checker, &step_names);
    if let Some(step_statement) = step {
        check_statement(checker, walker, arena, step_statement);
    }
    pop_scope(checker);
}

fn check_loop_iterable(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    iterable: ExprId,
) -> (Pos, Type) {
    let outer_line = checker.for_source_line;
    let outer_column = checker.for_source_column;
    let iterable_pos = get_expression_pos(arena, iterable);
    checker.for_source_line = iterable_pos.line;
    checker.for_source_column = iterable_pos.column;
    let iterable_type = check_expression(checker, walker, arena, iterable, None);
    checker.for_source_line = outer_line;
    checker.for_source_column = outer_column;
    (iterable_pos, iterable_type)
}

fn resolve_loop_builtin(
    checker: &Checker,
    arena: &AstArena,
    iterable: ExprId,
) -> (String, ExprId, Type) {
    let mut builtin = String::new();
    let mut source = iterable;
    let mut first_argument = Type::TVoid;
    if let Expr::CallExpr { id, data, .. } = &arena[iterable] {
        if let BodyRef::Builtin(index) = *get_ref(checker, *id) {
            builtin = checker.registry.functions[index].name.to_string();
        }
        if let Some(first) = data.arguments.first() {
            if let Some(argument_type) =
                get_node_type(checker, get_expression_id(arena, first.value))
            {
                first_argument = argument_type.clone();
            }
            if builtin == "Array.values" || builtin == "Array.entries" {
                source = first.value;
            }
        }
    }
    (builtin, source, first_argument)
}

#[expect(
    clippy::too_many_arguments,
    reason = "mirrors ForStmt fields directly from statement dispatch"
)]
fn check_for(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    node_id: NodeId,
    pos: Pos,
    label: &str,
    name: &str,
    iterable: ExprId,
    body: &Block,
    reference: Option<&LoopReference>,
    await_pos: Option<Pos>,
) {
    if let Some(written) = await_pos {
        check_for_await_place(checker, written);
    }
    if let Some(marker) = reference {
        if await_pos.is_some() {
            report_mutable_stream_loop(checker, pos);
        } else {
            check_reference_for(
                checker, walker, arena, node_id, pos, label, name, iterable, body, marker,
            );
            return;
        }
    }

    let (_, iterable_type) = check_loop_iterable(checker, walker, arena, iterable);
    let (builtin, source, first_argument) = resolve_loop_builtin(checker, arena, iterable);
    end_loop_narrowing(checker, arena, None, body);
    let mut element = Type::TVoid;
    if await_pos.is_some() {
        element = find_stream_element(checker, arena, iterable, &iterable_type);
    } else if builtin == "Range.upTo" || builtin == "Range.between" {
        element = Type::TInt;
    } else if builtin == "Array.values" || builtin == "Array.entries" {
        if let Type::TArray(array_element) = first_argument {
            element = if builtin == "Array.entries" {
                find_tuple_type(checker, vec![Type::TInt, (*array_element).clone()])
            } else {
                (*array_element).clone()
            };
        }
    } else if builtin == "Map.keys" || builtin == "Map.entries" {
        if let Type::TArray(array_element) = &iterable_type {
            element = (**array_element).clone();
        }
    } else if let Type::TGenerator(gen_ty) = &iterable_type {
        element = gen_ty.element.clone();
        if gen_ty.input != Type::TVoid {
            report_error(
                checker,
                get_expression_pos(arena, iterable),
                "E0293",
                "for ... of cannot iterate a coroutine, which needs an input on each resume; call Co.send(mutable g, input)",
            );
        }
    } else if iterable_type == Type::TRange {
        element = Type::TInt;
    } else if let Type::TArray(array_element) = &iterable_type {
        element = (**array_element).clone();
    } else if let Type::TFixedArray(pair) = &iterable_type {
        element = pair.0.clone();
    } else if matches!(iterable_type, Type::TAsyncGenerator(..)) {
        report_plain_stream_loop(checker, arena, iterable, &iterable_type);
    } else {
        let text = type_string(checker, &iterable_type);
        report_error(
            checker,
            get_expression_pos(arena, iterable),
            "E0232",
            &format!(
                "for ... of needs a Range, an Array, a Generator, Str.chars, Array.entries, Map.keys or Map.entries, found {text}"
            ),
        );
    }

    push_scope(checker);
    let local = declare_local(checker, node_id, pos, name, element, false, false);
    let body_index = checker.body;
    checker.bodies[body_index].locals[local].binding = BindingKind::Loop;
    seed_loop_facts(checker, local, arena, iterable);
    if let Expr::CallExpr { data, .. } = &arena[iterable] {
        let range_values: Vec<ExprId> = data
            .arguments
            .iter()
            .map(|argument| argument.value)
            .collect();
        seed_range_facts(checker, local, &builtin, arena, &range_values);
    }
    if find_assigned_local(checker, arena, source) >= 0
        && let Some(Type::TArray(source_element)) =
            get_node_type(checker, get_expression_id(arena, source)).cloned()
    {
        let contents = is_contents_type(checker, &source_element);
        let entry = &mut checker.bodies[body_index].locals[local];
        entry.loop_source = describe_place(arena, source);
        entry.loop_contents = contents;
    }
    enter_loop(checker, pos, label);
    check_block(checker, walker, arena, body);
    leave_loop(checker, label);
    pop_scope(checker);
}

#[expect(
    clippy::too_many_arguments,
    reason = "mirrors ForStmt fields with LoopReference from check_for"
)]
fn check_reference_for(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    node_id: NodeId,
    pos: Pos,
    label: &str,
    name: &str,
    iterable: ExprId,
    body: &Block,
    marker: &LoopReference,
) {
    if checker.async_body {
        report_error(
            checker,
            pos,
            "E1105",
            "`for (mutable ...)` is not allowed in an async body; change the elements through an index, as in `items[index].field = value`",
        );
    }
    if checker.generator && !checker.async_body && checker.bodies[checker.body].arrow_depth == 0 {
        report_error(
            checker,
            pos,
            "E0957",
            "`for (mutable ...)` is not supported in a function* body yet; change the elements through an index, as in `items[index].field = value`",
        );
    }

    let (iterable_pos, iterable_type) = check_loop_iterable(checker, walker, arena, iterable);
    let (builtin, source, _) = resolve_loop_builtin(checker, arena, iterable);
    let source_pos = get_expression_pos(arena, source);
    let source_type = get_node_type(checker, get_expression_id(arena, source)).cloned();
    let element = match &source_type {
        Some(Type::TArray(array_element)) => (**array_element).clone(),
        Some(Type::TMap(pair)) => pair.1.clone(),
        _ => Type::TVoid,
    };
    let mut valid = true;
    if !marker.index_name.is_empty() && builtin != "Array.entries" {
        report_error(
            checker,
            iterable_pos,
            "E0954",
            &format!(
                "`#[{}, mutable {name}]` needs `Arrays.entries(items)` as the source; without the index, write `for (mutable {name} of items)`",
                marker.index_name
            ),
        );
        valid = false;
    } else if marker.index_name.is_empty() && builtin == "Array.entries" {
        report_error(
            checker,
            iterable_pos,
            "E0954",
            &format!(
                "Arrays.entries gives #[index, item] tuples; write `for (const #[index, mutable {name}] of Arrays.entries(items))`"
            ),
        );
        valid = false;
    } else if !matches!(source_type, Some(Type::TArray(..))) {
        let text = type_string(checker, &iterable_type);
        report_error(
            checker,
            iterable_pos,
            "E0954",
            &format!("`for (mutable ...)` changes the elements of an Array in place, found {text}"),
        );
        valid = false;
    }

    let mut root = -1;
    if valid && !check_const_write(checker, source_pos, arena, source, true) {
        root = find_assigned_local(checker, arena, source);
        if root < 0 {
            report_error(
                checker,
                source_pos,
                "E0954",
                "the source of `for (mutable ...)` must be a variable, a field or an element, so the loop can change it in place; store the array in a local first",
            );
        } else {
            mark_assigned(checker, root);
            check_contents_change(checker, source_pos, root, arena, source, true);
        }
    }
    if root >= 0 && !is_contents_type(checker, &element) {
        let source_text = describe_place(arena, source);
        let element_text = type_string(checker, &element);
        report_error(
            checker,
            pos,
            "E0955",
            &format!(
                "the elements of {source_text} are {element_text}, which have no contents to change in place; loop over the indexes and assign `{source_text}[i] = ...`"
            ),
        );
    }

    end_loop_narrowing(checker, arena, None, body);
    push_scope(checker);
    let body_index = checker.body;
    if !marker.index_name.is_empty() {
        let index_local = declare_local(
            checker,
            marker.index_id,
            pos,
            &marker.index_name,
            Type::TInt,
            false,
            false,
        );
        checker.bodies[body_index].locals[index_local].binding = BindingKind::Loop;
    }
    let local = declare_local(checker, node_id, pos, name, element, true, false);
    checker.bodies[body_index].locals[local].binding = BindingKind::Reference;

    let outer_borrows = checker.loop_borrows.clone();
    if root >= 0 {
        checker.loop_borrows.push(LoopBorrow {
            local: root,
            path: find_place_path(arena, source),
            source: describe_place(arena, source),
            name: SmolStr::new(name),
        });
    }
    enter_loop(checker, pos, label);
    check_block(checker, walker, arena, body);
    leave_loop(checker, label);
    checker.loop_borrows = outer_borrows;
    if checker.loop_borrows.is_empty() {
        checker.borrow_checked.clear();
    }
    pop_scope(checker);
}

fn find_place_path(arena: &AstArena, place: ExprId) -> Vec<SmolStr> {
    // "[]" stands for an element: `game.players[0]` gives `["players", "[]"]`
    let mut reversed = Vec::new();
    let mut current = place;
    loop {
        match &arena[current] {
            Expr::FieldExpr { target, name, .. } => {
                reversed.push(name.clone());
                current = *target;
            }
            Expr::IndexExpr { target, .. } => {
                reversed.push(SmolStr::new_static("[]"));
                current = *target;
            }
            _ => break,
        }
    }
    reversed.reverse();
    reversed
}

fn check_yield(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    value: ExprId,
    delegate: bool,
    binding: Option<&YieldBinding>,
) {
    let word = if delegate { "yield*" } else { "yield" };
    let place = if checker.bodies[checker.body].arrow_depth > 0 {
        "inside an arrow function"
    } else if !checker.generator {
        "outside a generator"
    } else if !checker.blocks.is_empty() {
        "inside a block expression"
    } else {
        ""
    };
    if !place.is_empty() {
        report_error(
            checker,
            pos,
            "E0291",
            &format!(
                "{word} cannot be used {place}; it is valid only directly in a function* body"
            ),
        );
        check_expression(checker, walker, arena, value, None);
        declare_yield_input(checker, binding, Type::TVoid);
        return;
    }
    let result = checker.result_type.clone();
    if let Type::TAsyncGenerator(stream_gen) = result {
        check_stream_yield(
            checker,
            walker,
            arena,
            pos,
            value,
            delegate,
            binding,
            &stream_gen.element,
        );
        return;
    }
    if let Type::TGenerator(gen_ty) = result {
        if binding.is_some() && gen_ty.input == Type::TVoid {
            let function_name = &checker.functions[checker.function_index].name;
            report_error(
                checker,
                pos,
                "E0293",
                &format!(
                    "the value of yield is available only in a coroutine; declare {function_name} as Coroutine<In, Out>, or write `yield value` without a name"
                ),
            );
        }
        if delegate && gen_ty.input != Type::TVoid {
            report_error(
                checker,
                pos,
                "E0293",
                "yield* is not valid in a coroutine; a delegated generator has no input to receive",
            );
            check_expression(checker, walker, arena, value, None);
            return;
        }
        if !delegate {
            let errors_before = checker.errors.len();
            let found = check_expression(checker, walker, arena, value, Some(&gen_ty.element));
            expect_type(
                checker,
                get_expression_pos(arena, value),
                Some(&gen_ty.element),
                &found,
            );
            if checker.errors.len() == errors_before {
                prove_result(checker, arena, value);
            }
            declare_yield_input(checker, binding, gen_ty.input.clone());
            return;
        }
        reject_delegated_results(checker, pos);
        let found = check_expression(checker, walker, arena, value, None);
        let matches = matches!(
            &found,
            Type::TGenerator(other_gen) if other_gen.element == gen_ty.element
        );
        if !matches && found != Type::TVoid {
            let wanted = type_string(
                checker,
                &Type::TGenerator(Arc::new(GeneratorType {
                    element: gen_ty.element.clone(),
                    effects: Box::from([]),
                    binder: -1,
                    origin: -1,
                    input: Type::TVoid,
                })),
            );
            let text = type_string(checker, &found);
            report_error(
                checker,
                get_expression_pos(arena, value),
                "E0291",
                &format!("yield* needs a {wanted}, found {text}"),
            );
        }
        return;
    }
    check_expression(checker, walker, arena, value, None);
    declare_yield_input(checker, binding, Type::TVoid);
}

fn declare_yield_input(checker: &mut Checker, binding: Option<&YieldBinding>, ty: Type) {
    let Some(bound) = binding else {
        return;
    };
    let local = declare_local(
        checker,
        bound.id,
        bound.pos,
        &bound.name,
        ty,
        bound.is_mutable,
        false,
    );
    if bound.is_mutable {
        let entry = &mut checker.bodies[checker.body].locals[local];
        entry.let_line = bound.pos.line;
        entry.let_column = bound.pos.column;
    }
}

/// Returns whether `value_type` is the prelude `Result<T, E>` enum
#[must_use]
pub fn is_result(checker: &Checker, value_type: &Type) -> bool {
    if let Type::TEnum(index) = value_type {
        let info = &checker.enums[*index];
        return info.name == "Result" && info.arguments.len() == 2;
    }
    false
}

/// Returns whether control flow cannot fall through the end of `block`
#[must_use]
pub fn diverges(checker: &Checker, body_index: i32, arena: &AstArena, block: &Block) -> bool {
    block
        .statements
        .last()
        .is_some_and(|&statement| statement_diverges(checker, body_index, arena, statement))
}

fn statement_diverges(
    checker: &Checker,
    body_index: i32,
    arena: &AstArena,
    stmt_id: StmtId,
) -> bool {
    match &arena[stmt_id] {
        Stmt::ReturnStmt { .. } | Stmt::BreakStmt { .. } | Stmt::ContinueStmt { .. } => true,
        Stmt::ExprStmt { expression, .. } => {
            is_path_ending_call(checker, body_index, arena, *expression)
        }
        Stmt::IfStmt(data) => if_branches_match(
            checker,
            body_index,
            arena,
            &data.then,
            data.or_else,
            diverges,
            statement_diverges,
        ),
        Stmt::BlockStmt(block) => diverges(checker, body_index, arena, block),
        _ => false,
    }
}

fn end_narrowing_names(checker: &mut Checker, names: &[String]) {
    for name in names {
        let local = find_local(checker, name);
        end_narrowing(checker, local);
    }
}

fn end_loop_narrowing(
    checker: &mut Checker,
    arena: &AstArena,
    condition: Option<ExprId>,
    body: &Block,
) {
    let mut names = Vec::new();
    if let Some(test_expression) = condition {
        collect_assigned_in_expr(arena, test_expression, &mut names);
    }
    collect_assigned_in_block(arena, body, &mut names);
    end_narrowing_names(checker, &names);
}

fn end_expression_narrowing(checker: &mut Checker, arena: &AstArena, expr_id: ExprId) {
    let mut names = Vec::new();
    collect_assigned_in_expr(arena, expr_id, &mut names);
    end_narrowing_names(checker, &names);
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum UseKind {
    Read,
    Assign,
    Mutable,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum ArmOrigin {
    Ast(NodeId),
    Seq(usize),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ArmSlot {
    Subject,
    Branch(usize),
}

// One place in a match arm, logical operand, or statement of a block whose uses cannot run with siblings
#[derive(Clone, Copy)]
struct ArmStep {
    origin: ArmOrigin,
    slot: ArmSlot,
    is_match: bool,
    call_depth: usize,
}

struct ArmNode {
    step: ArmStep,
    parent: Option<usize>,
}

struct LocalUse {
    local: i32,
    pos: Pos,
    kind: UseKind,
    call: NodeId,
    chain: Vec<NodeId>,
    arms: Option<usize>,
    order: usize,
    callee_of: Option<NodeId>,
    can_hoist: bool,
}

struct UseCollector {
    found: Vec<LocalUse>,
    arm_nodes: Vec<ArmNode>,
    seq_counter: usize,
    calls: Map<NodeId, ExprId>,
    non_hoist_depth: usize,
}

impl UseCollector {
    fn extend_arms(
        &mut self,
        parent: Option<usize>,
        origin: ArmOrigin,
        slot: ArmSlot,
        is_match: bool,
        call_depth: usize,
    ) -> usize {
        let index = self.arm_nodes.len();
        self.arm_nodes.push(ArmNode {
            step: ArmStep {
                origin,
                slot,
                is_match,
                call_depth,
            },
            parent,
        });
        index
    }

    const fn next_seq_origin(&mut self) -> ArmOrigin {
        self.seq_counter += 1;
        ArmOrigin::Seq(self.seq_counter)
    }

    fn add_use(
        &mut self,
        local: i32,
        pos: Pos,
        kind: UseKind,
        call: NodeId,
        chain: &[NodeId],
        arms: Option<usize>,
    ) {
        let order = self.found.len();
        let can_hoist = self.non_hoist_depth == 0;
        self.found.push(LocalUse {
            local,
            pos,
            kind,
            call,
            chain: chain.to_vec(),
            arms,
            order,
            callee_of: None,
            can_hoist,
        });
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "tracks use context alongside arena"
)]
fn collect_root_use(
    checker: &Checker,
    arena: &AstArena,
    collector: &mut UseCollector,
    expr_id: ExprId,
    kind: UseKind,
    call: NodeId,
    chain: &[NodeId],
    arms: Option<usize>,
) {
    let mut indexes = Vec::new();
    let mut current = expr_id;
    loop {
        match &arena[current] {
            Expr::Ident { id, pos, .. } => {
                if let BodyRef::Local(local) = *get_ref(checker, *id) {
                    collector.add_use(local, *pos, kind, call, chain, arms);
                }
                break;
            }
            Expr::FieldExpr { target, .. } => {
                if find_assigned_local(checker, arena, current) >= 0 {
                    current = *target;
                } else {
                    collect_uses(checker, arena, collector, *target, chain, arms);
                    break;
                }
            }
            Expr::IndexExpr { target, index, .. } => {
                indexes.push(*index);
                current = *target;
            }
            _ => {
                collect_uses(checker, arena, collector, current, chain, arms);
                break;
            }
        }
    }
    for index in indexes.into_iter().rev() {
        collect_uses(checker, arena, collector, index, chain, arms);
    }
}

fn collect_chain_uses(
    checker: &Checker,
    arena: &AstArena,
    collector: &mut UseCollector,
    expr_id: ExprId,
    chain: &[NodeId],
    arms: Option<usize>,
) {
    // A chain is read base-first then link-by-link; logical operators open steps outermost-in
    let links = collect_chain(arena, expr_id);
    let mut arms_of_links = Vec::with_capacity(links.len());
    let mut current_arms = arms;
    for &link in &links {
        arms_of_links.push(current_arms);
        match &arena[link] {
            Expr::BinaryExpr { id, operator, .. } if operator == "&&" || operator == "||" => {
                current_arms = Some(collector.extend_arms(
                    current_arms,
                    ArmOrigin::Ast(*id),
                    ArmSlot::Branch(0),
                    false,
                    chain.len(),
                ));
            }
            Expr::CallExpr { id, .. } => {
                collector.calls.insert(*id, link);
            }
            _ => {}
        }
    }
    let first = collector.found.len();
    if let Some(&last_link) = links.last()
        && let Some(base) = find_chain_child(arena, last_link)
    {
        collect_uses(checker, arena, collector, base, chain, current_arms);
    }
    for (link, link_arms) in links.into_iter().zip(arms_of_links).rev() {
        match &arena[link] {
            Expr::IndexExpr { index, .. } => {
                collect_uses(checker, arena, collector, *index, chain, link_arms);
            }
            Expr::BinaryExpr {
                id,
                operator,
                right,
                ..
            } => {
                if operator == "&&" || operator == "||" {
                    collector.non_hoist_depth += 1;
                    let right_arms = Some(collector.extend_arms(
                        link_arms,
                        ArmOrigin::Ast(*id),
                        ArmSlot::Branch(1),
                        false,
                        chain.len(),
                    ));
                    collect_uses(checker, arena, collector, *right, chain, right_arms);
                    collector.non_hoist_depth -= 1;
                } else {
                    collect_uses(checker, arena, collector, *right, chain, link_arms);
                }
            }
            Expr::CallExpr { id, data, .. } => {
                // Mark the callee's uses so closure check handles calls whose callee is passed mutable
                let mut inner = Vec::with_capacity(chain.len() + 1);
                inner.extend_from_slice(chain);
                inner.push(*id);
                mark_callee(collector, first, *id);
                for argument in &data.arguments {
                    if argument.is_mutable {
                        collect_root_use(
                            checker,
                            arena,
                            collector,
                            argument.value,
                            UseKind::Mutable,
                            *id,
                            &inner,
                            link_arms,
                        );
                    } else {
                        collect_uses(checker, arena, collector, argument.value, &inner, link_arms);
                    }
                }
            }
            _ => {}
        }
    }
}

fn collect_uses(
    checker: &Checker,
    arena: &AstArena,
    collector: &mut UseCollector,
    expr_id: ExprId,
    chain: &[NodeId],
    arms: Option<usize>,
) {
    match &arena[expr_id] {
        Expr::Ident { id, pos, .. } => {
            if let BodyRef::Local(local) = *get_ref(checker, *id) {
                collector.add_use(local, *pos, UseKind::Read, -1, chain, arms);
            }
        }
        Expr::FieldExpr { .. }
        | Expr::IndexExpr { .. }
        | Expr::BinaryExpr { .. }
        | Expr::CallExpr { .. } => {
            collect_chain_uses(checker, arena, collector, expr_id, chain, arms);
        }
        Expr::IsExpr { subject, .. } => {
            collect_uses(checker, arena, collector, *subject, chain, arms);
        }
        Expr::UnaryExpr { operand, .. }
        | Expr::AwaitExpr { operand, .. }
        | Expr::AsyncExpr { body: operand, .. } => {
            collect_uses(checker, arena, collector, *operand, chain, arms);
        }
        Expr::TemplateLit { parts, .. }
        | Expr::ArrayLit {
            elements: parts, ..
        } => {
            for &part in parts {
                collect_uses(checker, arena, collector, part, chain, arms);
            }
        }
        Expr::StructLit { data, .. } => {
            for field in &data.fields {
                collect_uses(checker, arena, collector, field.value, chain, arms);
            }
            if let Some(source) = data.spread {
                collect_uses(checker, arena, collector, source, chain, arms);
            }
        }
        Expr::MapLit { data, .. } => {
            for (&key, &value) in data.keys.iter().zip(data.values.iter()) {
                collect_uses(checker, arena, collector, key, chain, arms);
                collect_uses(checker, arena, collector, value, chain, arms);
            }
        }
        Expr::BlockExpr { id, block, .. } => {
            let block_arms = Some(collector.extend_arms(
                arms,
                ArmOrigin::Ast(*id),
                ArmSlot::Branch(0),
                true,
                chain.len(),
            ));
            collect_block_uses(checker, arena, collector, block, chain, block_arms);
        }
        Expr::MatchExpr { id, data, .. } => {
            let subject_arms = Some(collector.extend_arms(
                arms,
                ArmOrigin::Ast(*id),
                ArmSlot::Subject,
                false,
                chain.len(),
            ));
            collect_uses(checker, arena, collector, data.subject, chain, subject_arms);
            collector.non_hoist_depth += 1;
            for (index, arm) in data.arms.iter().enumerate() {
                let arm_steps = Some(collector.extend_arms(
                    arms,
                    ArmOrigin::Ast(*id),
                    ArmSlot::Branch(index),
                    true,
                    chain.len(),
                ));
                if let Some(guard) = arm.guard {
                    collect_uses(checker, arena, collector, guard, chain, arm_steps);
                }
                if let Some(arm_body) = arm.body {
                    collect_uses(checker, arena, collector, arm_body, chain, arm_steps);
                }
                if let Some(arm_block) = &arm.block {
                    collect_block_uses(checker, arena, collector, arm_block, chain, arm_steps);
                }
            }
            collector.non_hoist_depth -= 1;
        }
        _ => {}
    }
}

fn collect_block_uses(
    checker: &Checker,
    arena: &AstArena,
    collector: &mut UseCollector,
    block: &Block,
    chain: &[NodeId],
    arms: Option<usize>,
) {
    let origin = collector.next_seq_origin();
    collector.non_hoist_depth += 1;
    for (index, &statement) in block.statements.iter().enumerate() {
        let steps =
            Some(collector.extend_arms(arms, origin, ArmSlot::Branch(index), false, chain.len()));
        collect_statement_uses(checker, arena, collector, statement, chain, steps);
    }
    collector.non_hoist_depth -= 1;
}

fn collect_statement_uses(
    checker: &Checker,
    arena: &AstArena,
    collector: &mut UseCollector,
    stmt_id: StmtId,
    chain: &[NodeId],
    arms: Option<usize>,
) {
    match &arena[stmt_id] {
        Stmt::BlockStmt(block) => {
            collect_block_uses(checker, arena, collector, block, chain, arms);
        }
        Stmt::VarStmt(data) => {
            collect_uses(checker, arena, collector, data.value, chain, arms);
        }
        Stmt::YieldStmt(data) => {
            collect_uses(checker, arena, collector, data.value, chain, arms);
        }
        Stmt::AssignStmt { target, value, .. } | Stmt::CompoundAssignStmt { target, value, .. } => {
            collect_root_use(
                checker,
                arena,
                collector,
                *target,
                UseKind::Assign,
                -1,
                chain,
                arms,
            );
            collect_uses(checker, arena, collector, *value, chain, arms);
        }
        Stmt::ExprStmt { expression, .. } => {
            collect_uses(checker, arena, collector, *expression, chain, arms);
        }
        Stmt::ReturnStmt {
            value: Some(returned),
            ..
        } => {
            collect_uses(checker, arena, collector, *returned, chain, arms);
        }
        Stmt::IfStmt(data) => {
            let mut current_arms = arms;
            let mut current_condition = data.condition;
            let mut current_then = &data.then;
            let mut current_else = data.or_else;
            loop {
                let origin = collector.next_seq_origin();
                let cond_arms = Some(collector.extend_arms(
                    current_arms,
                    origin,
                    ArmSlot::Branch(0),
                    false,
                    chain.len(),
                ));
                collect_uses(
                    checker,
                    arena,
                    collector,
                    current_condition,
                    chain,
                    cond_arms,
                );
                let then_arms = Some(collector.extend_arms(
                    current_arms,
                    origin,
                    ArmSlot::Branch(1),
                    false,
                    chain.len(),
                ));
                collect_block_uses(checker, arena, collector, current_then, chain, then_arms);
                if let Some(other) = current_else {
                    let else_arms = Some(collector.extend_arms(
                        current_arms,
                        origin,
                        ArmSlot::Branch(2),
                        false,
                        chain.len(),
                    ));
                    if let Stmt::IfStmt(next_if) = &arena[other] {
                        current_arms = else_arms;
                        current_condition = next_if.condition;
                        current_then = &next_if.then;
                        current_else = next_if.or_else;
                        continue;
                    }
                    collect_statement_uses(checker, arena, collector, other, chain, else_arms);
                }
                break;
            }
        }
        Stmt::WhileStmt(data) => {
            let origin = collector.next_seq_origin();
            let cond_arms =
                Some(collector.extend_arms(arms, origin, ArmSlot::Branch(0), false, chain.len()));
            collect_uses(checker, arena, collector, data.condition, chain, cond_arms);
            let body_arms =
                Some(collector.extend_arms(arms, origin, ArmSlot::Branch(1), false, chain.len()));
            collect_block_uses(checker, arena, collector, &data.body, chain, body_arms);
        }
        Stmt::CForStmt(data) => {
            if let Some(declaration) = data.init {
                collect_statement_uses(checker, arena, collector, declaration, chain, arms);
            }
            let origin = collector.next_seq_origin();
            if let Some(loop_condition) = data.condition {
                let cond_arms = Some(collector.extend_arms(
                    arms,
                    origin,
                    ArmSlot::Branch(0),
                    false,
                    chain.len(),
                ));
                collect_uses(checker, arena, collector, loop_condition, chain, cond_arms);
            }
            let body_arms =
                Some(collector.extend_arms(arms, origin, ArmSlot::Branch(1), false, chain.len()));
            collect_block_uses(checker, arena, collector, &data.body, chain, body_arms);
            if let Some(step_statement) = data.step {
                collect_statement_uses(checker, arena, collector, step_statement, chain, arms);
            }
        }
        Stmt::ForStmt(data) => {
            let origin = collector.next_seq_origin();
            let iter_arms =
                Some(collector.extend_arms(arms, origin, ArmSlot::Branch(0), false, chain.len()));
            collect_uses(checker, arena, collector, data.iterable, chain, iter_arms);
            let body_arms =
                Some(collector.extend_arms(arms, origin, ArmSlot::Branch(1), false, chain.len()));
            collect_block_uses(checker, arena, collector, &data.body, chain, body_arms);
        }
        _ => {}
    }
}

fn mark_callee(collector: &mut UseCollector, first: usize, call_id: NodeId) {
    for entry in &mut collector.found[first..] {
        if entry.callee_of.is_none() {
            entry.callee_of = Some(call_id);
        }
    }
}

fn is_inside_call(entry: &LocalUse, call_id: NodeId, arm_nodes: &[ArmNode]) -> bool {
    for (index, id) in entry.chain.iter().enumerate() {
        if *id != call_id {
            continue;
        }
        let mut current = entry.arms;
        while let Some(node_index) = current {
            let node = &arm_nodes[node_index];
            if node.step.is_match && node.step.call_depth > index {
                return false;
            }
            current = node.parent;
        }
        return true;
    }
    false
}

fn in_different_arms(first: Option<usize>, second: Option<usize>, arm_nodes: &[ArmNode]) -> bool {
    let mut arm_of_node = Map::default();
    let mut current = first;
    while let Some(node_index) = current {
        let node = &arm_nodes[node_index];
        arm_of_node.insert(node.step.origin, node.step.slot);
        current = node.parent;
    }
    current = second;
    while let Some(node_index) = current {
        let node = &arm_nodes[node_index];
        if let Some(arm) = arm_of_node.get(&node.step.origin)
            && *arm != node.step.slot
        {
            return true;
        }
        current = node.parent;
    }
    false
}

fn find_call_start(arena: &AstArena, expr_id: ExprId) -> Pos {
    let mut current = expr_id;
    loop {
        match &arena[current] {
            Expr::FieldExpr { target, .. } | Expr::IndexExpr { target, .. } => {
                current = *target;
            }
            Expr::CallExpr { data, .. } => {
                current = data.callee;
            }
            _ => return get_expression_pos(arena, current),
        }
    }
}

fn find_statement_pos(arena: &AstArena, stmt_id: StmtId) -> Pos {
    match &arena[stmt_id] {
        Stmt::VarStmt(data) => data.pos,
        Stmt::AssignStmt { pos, .. }
        | Stmt::CompoundAssignStmt { pos, .. }
        | Stmt::ExprStmt { pos, .. }
        | Stmt::ReturnStmt { pos, .. } => *pos,
        _ => Pos { line: 0, column: 0 },
    }
}

fn build_hoist_fix(
    checker: &Checker,
    arena: &AstArena,
    stmt_id: StmtId,
    call_id: NodeId,
    call: ExprId,
) -> Vec<Fix> {
    let scope = &checker.scopes[checker.current];
    if !scope.is_source || scope.facts.source.is_empty() {
        return Vec::new();
    }
    let Some(&end) = scope.facts.call_ends.get(&call_id) else {
        return Vec::new();
    };
    if matches!(get_node_type(checker, call_id), Some(Type::TVoid)) {
        return Vec::new();
    }
    let start = find_call_start(arena, call);
    if start.line != end.line || start.column == 1 {
        return Vec::new();
    }
    let statement_pos = find_statement_pos(arena, stmt_id);
    let lines: Vec<&str> = scope.facts.source.split('\n').collect();
    if statement_pos.line < 1 || statement_pos.column < 1 || start.line < 1 || end.column < 1 {
        return Vec::new();
    }
    let Ok(statement_line_idx) = usize::try_from(statement_pos.line - 1) else {
        return Vec::new();
    };
    let Ok(start_line_idx) = usize::try_from(start.line - 1) else {
        return Vec::new();
    };
    let Ok(statement_col) = usize::try_from(statement_pos.column - 1) else {
        return Vec::new();
    };
    let Ok(start_col) = usize::try_from(start.column - 1) else {
        return Vec::new();
    };
    let Ok(end_col) = usize::try_from(end.column - 1) else {
        return Vec::new();
    };
    if statement_line_idx >= lines.len() || start_line_idx >= lines.len() {
        return Vec::new();
    }
    let statement_line: Vec<char> = lines[statement_line_idx].chars().collect();
    if statement_col > statement_line.len()
        || !statement_line[..statement_col]
            .iter()
            .all(|c| matches!(c, ' ' | '\t' | '\r'))
    {
        return Vec::new();
    }
    let indent: String = statement_line[..statement_col].iter().collect();
    let call_line: Vec<char> = lines[start_line_idx].chars().collect();
    if end_col > call_line.len() || start_col > end_col {
        return Vec::new();
    }
    let text: String = call_line[start_col..end_col].iter().collect();
    let base = match &arena[call] {
        Expr::CallExpr { data, .. } => match &arena[data.callee] {
            Expr::Ident { name, .. } | Expr::FieldExpr { name, .. } => format!("{name}Result"),
            _ => String::from("result"),
        },
        _ => String::from("result"),
    };
    let mut name = base.clone();
    let mut number = 2_i32;
    while find_local(checker, &name) >= 0 {
        name = format!("{base}{number}");
        number += 1;
    }
    let line_start = Pos {
        line: statement_pos.line,
        column: 1,
    };
    vec![create_fix(
        "bind the call to a const before the statement",
        vec![
            insert_at(line_start, format!("{indent}const {name} = {text}\n")),
            create_edit(start, end, name),
        ],
    )]
}

fn check_mutable_conflicts(checker: &mut Checker, arena: &AstArena, stmt_id: StmtId) {
    let mut collector = UseCollector {
        found: Vec::new(),
        arm_nodes: Vec::new(),
        seq_counter: 0,
        calls: Map::default(),
        non_hoist_depth: 0,
    };
    let mut is_fixable = true;
    let no_calls: &[NodeId] = &[];
    match &arena[stmt_id] {
        Stmt::VarStmt(data) => {
            collect_uses(checker, arena, &mut collector, data.value, no_calls, None);
        }
        Stmt::AssignStmt { target, value, .. } | Stmt::CompoundAssignStmt { target, value, .. } => {
            collect_root_use(
                checker,
                arena,
                &mut collector,
                *target,
                UseKind::Assign,
                -1,
                no_calls,
                None,
            );
            collect_uses(checker, arena, &mut collector, *value, no_calls, None);
        }
        Stmt::ExprStmt { expression, .. } => {
            collect_uses(checker, arena, &mut collector, *expression, no_calls, None);
        }
        Stmt::ReturnStmt {
            value: Some(returned),
            ..
        } => {
            collect_uses(checker, arena, &mut collector, *returned, no_calls, None);
        }
        Stmt::IfStmt(data) => {
            is_fixable = false;
            collect_uses(
                checker,
                arena,
                &mut collector,
                data.condition,
                no_calls,
                None,
            );
        }
        Stmt::WhileStmt(data) => {
            is_fixable = false;
            collect_uses(
                checker,
                arena,
                &mut collector,
                data.condition,
                no_calls,
                None,
            );
        }
        Stmt::CForStmt(data) => {
            is_fixable = false;
            if let Some(loop_condition) = data.condition {
                collect_uses(
                    checker,
                    arena,
                    &mut collector,
                    loop_condition,
                    no_calls,
                    None,
                );
            }
        }
        Stmt::ForStmt(data) => {
            is_fixable = false;
            collect_uses(
                checker,
                arena,
                &mut collector,
                data.iterable,
                no_calls,
                None,
            );
        }
        Stmt::YieldStmt(data) => {
            is_fixable = false;
            collect_uses(checker, arena, &mut collector, data.value, no_calls, None);
        }
        _ => {}
    }

    let mut reported: Vec<i32> = Vec::new();
    let mutable_indices: Vec<usize> = collector
        .found
        .iter()
        .enumerate()
        .filter_map(|(index, entry)| (entry.kind == UseKind::Mutable).then_some(index))
        .collect();

    for entry in &collector.found {
        if reported.contains(&entry.local) {
            continue;
        }
        for &other_index in &mutable_indices {
            let other = &collector.found[other_index];
            if other.order == entry.order || other.local != entry.local {
                continue;
            }
            if entry.kind == UseKind::Mutable && other.order > entry.order {
                continue;
            }
            if entry
                .callee_of
                .is_some_and(|callee| other.chain.contains(&callee))
                || in_different_arms(entry.arms, other.arms, &collector.arm_nodes)
                || is_inside_call(entry, other.call, &collector.arm_nodes)
            {
                continue;
            }
            if entry.kind == UseKind::Mutable
                && is_inside_call(other, entry.call, &collector.arm_nodes)
            {
                continue;
            }
            reported.push(entry.local);
            let local_name = get_local(checker, entry.local).name.clone();
            let fixes = if is_fixable && other.can_hoist && !entry.chain.contains(&other.call) {
                collector
                    .calls
                    .get(&other.call)
                    .map_or_else(Vec::new, |&call| {
                        build_hoist_fix(checker, arena, stmt_id, other.call, call)
                    })
            } else {
                Vec::new()
            };
            report_error_fix(
                checker,
                entry.pos,
                "E0929",
                fixes,
                &format!(
                    "{} is passed as mutable in one call, so the rest of the expression cannot use it",
                    quote_go(&local_name)
                ),
            );
            break;
        }
    }
}
