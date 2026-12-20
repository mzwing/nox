//! Result-sharing (`from`) inference and verification (E0976) (`check/sharedresults.nra`)

use nox_syntax::arena::{AstArena, ExprId, PatId, StmtId};
use nox_syntax::ast::{
    Arg, Block, Expr, FieldInit, FuncDecl, NodeId, Param, Pos, Stmt, TypeExpr, collect_chain,
    find_chain_child,
};
use nox_syntax::fixes::{Fix, create_fix, insert_at};

use crate::check::analysis::find_body_declared_local;
use crate::check::check::{
    BodyRef, Checker, collect_pattern_locals, find_parameter_index, find_shared_parameter,
    get_node_type, get_ref, lookup_trait, report_error_fix,
};
use crate::collections::{Map, Set};
use crate::std::stdcopy::{can_share_type, is_copy_call, is_copy_tracked};
use crate::types::{Type, type_key};

#[derive(Clone, Debug)]
struct ReturnSite {
    owner: NodeId,
    value: ExprId,
}

#[derive(Clone, Debug)]
struct GivenValue {
    value: ExprId,
    next: i32,
}

struct SharingFacts {
    given_first: Map<i32, usize>,
    given_last: Map<i32, usize>,
    givens: Vec<GivenValue>,
    loop_sources: Map<i32, ExprId>,
    local_arrows: Map<i32, NodeId>,
    arrow_parents: Map<NodeId, NodeId>,
    arrows: Map<NodeId, ExprId>,
    returns: Vec<ReturnSite>,
    owner: NodeId,
    arrow: NodeId,
    held_type_sets: Map<String, Set<String>>,
}

pub(crate) fn check_shared_results(checker: &mut Checker, arena: &AstArena, func_decl: &FuncDecl) {
    if func_decl.generator {
        return;
    }
    if !has_arrows(checker)
        && (!can_share_type(checker, &checker.result_type)
            || !has_sharing_parameter(checker, func_decl))
    {
        return;
    }
    if let Some(block) = &func_decl.body {
        let held_type_sets = std::mem::take(&mut checker.held_type_sets);
        let mut facts = create_facts(held_type_sets);
        for parameter in &func_decl.parameters {
            note_declared(checker, &mut facts, parameter.id);
        }
        walk_block(checker, arena, &mut facts, block);
        check_function_returns(checker, arena, &facts, func_decl);
        check_arrow_returns(checker, arena, &facts);
        checker.held_type_sets = facts.held_type_sets;
    }
}

pub(crate) fn check_shared_results_in(checker: &mut Checker, arena: &AstArena, block: &Block) {
    if !has_arrows(checker) {
        return;
    }
    let held_type_sets = std::mem::take(&mut checker.held_type_sets);
    let mut facts = create_facts(held_type_sets);
    walk_block(checker, arena, &mut facts, block);
    check_arrow_returns(checker, arena, &facts);
    checker.held_type_sets = facts.held_type_sets;
}

fn has_sharing_parameter(checker: &Checker, func_decl: &FuncDecl) -> bool {
    let body = &checker.bodies[checker.body];
    func_decl.parameters.iter().any(|parameter| {
        let local = find_body_declared_local(checker, checker.body, parameter.id);
        local >= 0 && can_share_type(checker, &body.locals[local].local_type)
    })
}

fn has_arrows(checker: &Checker) -> bool {
    !checker.bodies[checker.body].closures.is_empty()
}

#[must_use]
pub(crate) fn find_shared_argument(
    checker: &Checker,
    arena: &AstArena,
    call: ExprId,
) -> Option<ExprId> {
    if let Expr::AwaitExpr { operand, .. } = &arena[call] {
        find_call_argument(checker, arena, *operand, true)
    } else {
        find_call_argument(checker, arena, call, false)
    }
}

fn find_call_argument(
    checker: &Checker,
    arena: &AstArena,
    call: ExprId,
    awaited: bool,
) -> Option<ExprId> {
    let Expr::CallExpr {
        id: node_id, data, ..
    } = &arena[call]
    else {
        return None;
    };
    if is_copy_call(checker, arena, call) {
        return None;
    }
    let mut parameters: &[Param] = &[];
    let mut shared = -1;
    let mut async_callee = false;
    match get_ref(checker, *node_id) {
        BodyRef::Function(index) => {
            let declaration = &checker.functions[*index].declaration;
            parameters = &declaration.parameters;
            shared = find_shared_parameter(declaration);
            async_callee = declaration.is_async;
        }
        BodyRef::Implementation(block, index) => {
            if let Ok(slot) = usize::try_from(*index) {
                let declaration = &checker.implementations[*block].functions[slot].declaration;
                parameters = &declaration.parameters;
                shared = find_shared_parameter(declaration);
            }
        }
        BodyRef::TraitFunction(trait_index, name) => {
            if let Some(trait_function) = checker.traits[*trait_index]
                .functions
                .iter()
                .find(|item| item.name == **name)
            {
                parameters = &trait_function.declaration.parameters;
                shared = find_shared_parameter(&trait_function.declaration);
            }
        }
        BodyRef::Unresolved => {
            let mut trait_index = -1;
            if let Some(Type::TDynamic(dynamic_trait)) =
                checker.bodies[checker.body].trait_self.get(node_id)
            {
                trait_index = *dynamic_trait;
            } else if let Expr::FieldExpr { target, .. } = &arena[data.callee]
                && let Expr::Ident { name: alias, .. } = &arena[*target]
            {
                trait_index = lookup_trait(checker, alias);
            }
            if trait_index >= 0
                && let Expr::FieldExpr { name, .. } = &arena[data.callee]
                && let Some(trait_function) = checker.traits[trait_index]
                    .functions
                    .iter()
                    .find(|item| item.name == *name)
            {
                parameters = &trait_function.declaration.parameters;
                shared = find_shared_parameter(&trait_function.declaration);
            }
        }
        BodyRef::Value => {
            if let Some(Type::TFunc(func)) = get_node_type(checker, arena[data.callee].id()) {
                shared = func.shared;
                async_callee = matches!(func.result, Type::TAsync(_));
            }
        }
        _ => {}
    }
    let shared_slot = usize::try_from(shared).ok()?;
    if awaited != async_callee {
        return None;
    }
    find_argument(&data.arguments, parameters, shared_slot)
}

fn find_argument(arguments: &[Arg], parameters: &[Param], index: usize) -> Option<ExprId> {
    for (position, argument) in arguments.iter().enumerate() {
        if let Some(name) = &argument.name {
            if parameters
                .get(index)
                .is_some_and(|parameter| parameter.name == *name)
            {
                return Some(argument.value);
            }
        } else if position == index {
            return Some(argument.value);
        }
    }
    None
}

fn create_facts(held_type_sets: Map<String, Set<String>>) -> SharingFacts {
    SharingFacts {
        given_first: Map::default(),
        given_last: Map::default(),
        givens: Vec::new(),
        loop_sources: Map::default(),
        local_arrows: Map::default(),
        arrow_parents: Map::default(),
        arrows: Map::default(),
        returns: Vec::new(),
        owner: -1,
        arrow: -1,
        held_type_sets,
    }
}

fn note_declared(checker: &Checker, facts: &mut SharingFacts, node_id: NodeId) {
    let local = find_body_declared_local(checker, checker.body, node_id);
    if local >= 0 {
        facts.local_arrows.insert(local, facts.arrow);
    }
}

fn add_given(facts: &mut SharingFacts, local: i32, value: ExprId) {
    let index = facts.givens.len();
    facts.givens.push(GivenValue { value, next: -1 });
    if let Some(&last) = facts.given_last.get(&local) {
        facts.givens[last].next = i32::try_from(index).unwrap_or(-1);
    } else {
        facts.given_first.insert(local, index);
    }
    facts.given_last.insert(local, index);
}

fn bind_pattern(
    checker: &Checker,
    arena: &AstArena,
    facts: &mut SharingFacts,
    pattern: PatId,
    subject: ExprId,
) {
    let mut locals = Vec::new();
    collect_pattern_locals(checker, arena, pattern, &mut locals);
    let arrow = facts.arrow;
    for local in locals {
        facts.local_arrows.insert(local, arrow);
        add_given(facts, local, subject);
    }
}

fn find_root_local(checker: &Checker, arena: &AstArena, place: ExprId) -> i32 {
    let mut current = place;
    while let Expr::FieldExpr { target, .. } | Expr::IndexExpr { target, .. } = &arena[current] {
        current = *target;
    }
    if let Expr::Ident { id, .. } = &arena[current]
        && let BodyRef::Local(index) = *get_ref(checker, *id)
    {
        return index;
    }
    -1
}

fn walk_block(checker: &Checker, arena: &AstArena, facts: &mut SharingFacts, block: &Block) {
    for &statement in &block.statements {
        walk_statement(checker, arena, facts, statement);
    }
}

fn walk_statement(
    checker: &Checker,
    arena: &AstArena,
    facts: &mut SharingFacts,
    statement: StmtId,
) {
    match &arena[statement] {
        Stmt::BlockStmt(block) => walk_block(checker, arena, facts, block),
        Stmt::VarStmt(data) => {
            walk_expression(checker, arena, facts, data.value);
            if let Some(bound) = data.pattern {
                bind_pattern(checker, arena, facts, bound, data.value);
            } else {
                let local = find_body_declared_local(checker, checker.body, data.id);
                if local >= 0 {
                    note_declared(checker, facts, data.id);
                    add_given(facts, local, data.value);
                }
            }
        }
        Stmt::AssignStmt { target, value, .. } => {
            walk_expression(checker, arena, facts, *target);
            walk_expression(checker, arena, facts, *value);
            let root = find_root_local(checker, arena, *target);
            if root >= 0 {
                add_given(facts, root, *value);
            }
        }
        Stmt::CompoundAssignStmt { target, value, .. } => {
            walk_expression(checker, arena, facts, *target);
            walk_expression(checker, arena, facts, *value);
        }
        Stmt::ExprStmt { expression, .. } => walk_expression(checker, arena, facts, *expression),
        Stmt::ReturnStmt {
            value: Some(returned),
            ..
        } => {
            walk_expression(checker, arena, facts, *returned);
            facts.returns.push(ReturnSite {
                owner: facts.owner,
                value: *returned,
            });
        }
        Stmt::ReturnStmt { value: None, .. }
        | Stmt::BreakStmt { .. }
        | Stmt::ContinueStmt { .. } => {}
        Stmt::IfStmt(data) => {
            let mut current = data.as_ref();
            loop {
                walk_expression(checker, arena, facts, current.condition);
                walk_block(checker, arena, facts, &current.then);
                if let Some(other) = current.or_else {
                    if let Stmt::IfStmt(next) = &arena[other] {
                        current = next.as_ref();
                        continue;
                    }
                    walk_statement(checker, arena, facts, other);
                }
                break;
            }
        }
        Stmt::WhileStmt(data) => {
            walk_expression(checker, arena, facts, data.condition);
            walk_block(checker, arena, facts, &data.body);
        }
        Stmt::CForStmt(data) => {
            if let Some(first) = data.init {
                walk_statement(checker, arena, facts, first);
            }
            if let Some(loop_condition) = data.condition {
                walk_expression(checker, arena, facts, loop_condition);
            }
            if let Some(next) = data.step {
                walk_statement(checker, arena, facts, next);
            }
            walk_block(checker, arena, facts, &data.body);
        }
        Stmt::ForStmt(data) => {
            walk_expression(checker, arena, facts, data.iterable);
            let local = find_body_declared_local(checker, checker.body, data.id);
            if local >= 0 {
                note_declared(checker, facts, data.id);
                facts.loop_sources.insert(local, data.iterable);
            }
            walk_block(checker, arena, facts, &data.body);
        }
        Stmt::YieldStmt(data) => {
            walk_expression(checker, arena, facts, data.value);
            if let Some(input) = &data.binding {
                note_declared(checker, facts, input.id);
            }
        }
    }
}

fn walk_expressions(
    checker: &Checker,
    arena: &AstArena,
    facts: &mut SharingFacts,
    expressions: &[ExprId],
) {
    for &expression in expressions {
        walk_expression(checker, arena, facts, expression);
    }
}

fn walk_chain(checker: &Checker, arena: &AstArena, facts: &mut SharingFacts, expression: ExprId) {
    let links = collect_chain(arena, expression);
    if let Some(&last) = links.last()
        && let Some(base) = find_chain_child(arena, last)
    {
        walk_expression(checker, arena, facts, base);
    }
    for link in links.into_iter().rev() {
        match &arena[link] {
            Expr::IndexExpr { index, .. } => walk_expression(checker, arena, facts, *index),
            Expr::BinaryExpr { right, .. } => walk_expression(checker, arena, facts, *right),
            Expr::CallExpr { data, .. } => {
                for argument in &data.arguments {
                    walk_expression(checker, arena, facts, argument.value);
                }
                note_mutable_arguments(checker, arena, facts, &data.arguments);
            }
            _ => {}
        }
    }
}

fn walk_expression(
    checker: &Checker,
    arena: &AstArena,
    facts: &mut SharingFacts,
    expression: ExprId,
) {
    match &arena[expression] {
        Expr::TemplateLit { parts, .. } => walk_expressions(checker, arena, facts, parts),
        Expr::FieldExpr { .. }
        | Expr::IndexExpr { .. }
        | Expr::BinaryExpr { .. }
        | Expr::CallExpr { .. } => walk_chain(checker, arena, facts, expression),
        Expr::IsExpr {
            subject, pattern, ..
        } => {
            walk_expression(checker, arena, facts, *subject);
            bind_pattern(checker, arena, facts, *pattern, *subject);
        }
        Expr::MapLit { data, .. } => {
            walk_expressions(checker, arena, facts, &data.keys);
            walk_expressions(checker, arena, facts, &data.values);
        }
        Expr::UnaryExpr { operand, .. } | Expr::AwaitExpr { operand, .. } => {
            walk_expression(checker, arena, facts, *operand);
        }
        Expr::AsyncExpr { body, .. } => {
            if let Expr::BlockExpr {
                id: block_id,
                block: task_block,
                ..
            } = &arena[*body]
            {
                facts.arrow_parents.insert(*block_id, facts.arrow);
                facts.arrows.insert(*block_id, expression);
                let saved_owner = facts.owner;
                let saved_arrow = facts.arrow;
                facts.owner = *block_id;
                facts.arrow = *block_id;
                walk_block(checker, arena, facts, task_block);
                facts.owner = saved_owner;
                facts.arrow = saved_arrow;
            } else {
                walk_expression(checker, arena, facts, *body);
            }
        }
        Expr::StructLit { data, .. } => {
            for field in &data.fields {
                walk_expression(checker, arena, facts, field.value);
            }
            if let Some(base) = data.spread {
                walk_expression(checker, arena, facts, base);
            }
        }
        Expr::ArrayLit { elements, .. } => walk_expressions(checker, arena, facts, elements),
        Expr::MatchExpr { data, .. } => {
            walk_expression(checker, arena, facts, data.subject);
            for arm in &data.arms {
                bind_pattern(checker, arena, facts, arm.pattern, data.subject);
                if let Some(guard) = arm.guard {
                    walk_expression(checker, arena, facts, guard);
                }
                if let Some(arm_body) = arm.body {
                    walk_expression(checker, arena, facts, arm_body);
                }
                if let Some(arm_block) = &arm.block {
                    walk_block(checker, arena, facts, arm_block);
                }
            }
        }
        Expr::BlockExpr { id, block, .. } => {
            let saved_owner = facts.owner;
            facts.owner = *id;
            walk_block(checker, arena, facts, block);
            facts.owner = saved_owner;
        }
        Expr::ArrowExpr { id, data, .. } => {
            facts.arrow_parents.insert(*id, facts.arrow);
            facts.arrows.insert(*id, expression);
            let saved_owner = facts.owner;
            let saved_arrow = facts.arrow;
            facts.owner = *id;
            facts.arrow = *id;
            for parameter in &data.parameters {
                note_declared(checker, facts, parameter.id);
            }
            if let Some(value) = data.body {
                walk_expression(checker, arena, facts, value);
                facts.returns.push(ReturnSite { owner: *id, value });
            }
            if let Some(arrow_block) = &data.block {
                walk_block(checker, arena, facts, arrow_block);
            }
            facts.owner = saved_owner;
            facts.arrow = saved_arrow;
        }
        _ => {}
    }
}

fn note_mutable_arguments(
    checker: &Checker,
    arena: &AstArena,
    facts: &mut SharingFacts,
    arguments: &[Arg],
) {
    for argument in arguments {
        if !argument.is_mutable {
            continue;
        }
        let root = find_root_local(checker, arena, argument.value);
        if root < 0 {
            continue;
        }
        let room_type = get_node_type(checker, arena[argument.value].id());
        if !can_hold_tracked(room_type) {
            continue;
        }
        let room_key = find_held_key(checker, facts, room_type);
        for other in arguments {
            if other.is_mutable {
                continue;
            }
            let other_type = get_node_type(checker, arena[other.value].id());
            if !can_hold_tracked(other_type) {
                continue;
            }
            let other_key = find_held_key(checker, facts, other_type);
            if have_common_held_types(facts, &room_key, &other_key) {
                add_given(facts, root, other.value);
            }
        }
    }
}

const fn can_hold_tracked(ty: Option<&Type>) -> bool {
    let Some(known) = ty else {
        return true;
    };
    matches!(
        known,
        Type::TStruct(_)
            | Type::TEnum(_)
            | Type::TDistinct(_)
            | Type::TParam(_)
            | Type::TArray(_)
            | Type::TFixedArray(_)
            | Type::TBox(_)
            | Type::TMap(_)
            | Type::TStringBuilder
            | Type::TGenerator(_)
            | Type::TAsync(_)
            | Type::TAsyncGenerator(_)
    )
}

fn find_held_key(checker: &Checker, facts: &mut SharingFacts, ty: Option<&Type>) -> String {
    if let Some(known) = ty {
        let type_name = type_key(known);
        if facts.held_type_sets.contains_key(&type_name) {
            return type_name;
        }
        let mut held = Set::default();
        let mut visited = Set::default();
        add_held_types(checker, known, &mut held, &mut visited);
        facts.held_type_sets.insert(type_name.clone(), held);
        return type_name;
    }
    if !facts.held_type_sets.contains_key("*") {
        let mut everything = Set::default();
        everything.insert("*".to_owned());
        facts.held_type_sets.insert("*".to_owned(), everything);
    }
    "*".to_owned()
}

fn have_common_held_types(facts: &SharingFacts, room_key: &str, other_key: &str) -> bool {
    let Some(room) = facts.held_type_sets.get(room_key) else {
        return false;
    };
    let Some(held) = facts.held_type_sets.get(other_key) else {
        return false;
    };
    have_common_type(room, held)
}

fn add_held_types(checker: &Checker, ty: &Type, held: &mut Set<String>, visited: &mut Set<String>) {
    let type_name = type_key(ty);
    if !visited.insert(type_name.clone()) {
        return;
    }
    if is_copy_tracked(checker, ty) {
        held.insert(type_name);
    }
    match ty {
        Type::TParam(_) => {
            held.insert("*".to_owned());
        }
        Type::TArray(element) | Type::TBox(element) | Type::TAsync(element) => {
            add_held_types(checker, element, held, visited);
        }
        Type::TFixedArray(pair) => add_held_types(checker, &pair.0, held, visited),
        Type::TGenerator(generator) => {
            add_held_types(checker, &generator.element, held, visited);
        }
        Type::TAsyncGenerator(generator) => {
            add_held_types(checker, &generator.element, held, visited);
        }
        Type::TMap(pair) => {
            add_held_types(checker, &pair.0, held, visited);
            add_held_types(checker, &pair.1, held, visited);
        }
        Type::TStruct(index) => {
            for field in &checker.structs[*index].fields {
                add_held_types(checker, &field.ty, held, visited);
            }
        }
        Type::TEnum(index) => {
            for variant in &checker.enums[*index].variants {
                for field in &variant.fields {
                    add_held_types(checker, &field.ty, held, visited);
                }
            }
        }
        _ => {}
    }
}

fn has_tracked_fields(checker: &Checker, ty: Option<&Type>, written: &[FieldInit]) -> bool {
    let Some(Type::TStruct(index)) = ty else {
        return true;
    };
    checker.structs[*index]
        .fields
        .iter()
        .any(|field| !is_field_written(written, &field.name) && can_share_type(checker, &field.ty))
}

fn is_field_written(written: &[FieldInit], name: &str) -> bool {
    written.iter().any(|field| field.name == name)
}

fn have_common_type(left: &Set<String>, right: &Set<String>) -> bool {
    if right.is_empty() {
        return false;
    }
    if left.contains("*") || right.contains("*") {
        return !left.is_empty();
    }
    right.iter().any(|key| left.contains(key))
}

struct SharingQuery {
    owner: NodeId,
    visited: Set<i32>,
    blocks: Set<NodeId>,
    found: Vec<i32>,
}

fn is_inside_arrow(facts: &SharingFacts, local: i32, arrow: NodeId) -> bool {
    let mut current = facts.local_arrows.get(&local).copied().unwrap_or(-1);
    while current >= 0 {
        if current == arrow {
            return true;
        }
        current = facts.arrow_parents.get(&current).copied().unwrap_or(-1);
    }
    false
}

fn is_stop_local(checker: &Checker, facts: &SharingFacts, owner: NodeId, local: i32) -> bool {
    let info = &checker.bodies[checker.body].locals[local];
    let declared_in = facts.local_arrows.get(&local).copied().unwrap_or(-1);
    if owner < 0 {
        return info.param && declared_in == -1;
    }
    if info.param && declared_in == owner {
        return true;
    }
    !is_inside_arrow(facts, local, owner)
}

fn add_found(query: &mut SharingQuery, local: i32) {
    if !query.found.contains(&local) {
        query.found.push(local);
    }
}

fn collect_shared(
    checker: &Checker,
    arena: &AstArena,
    facts: &SharingFacts,
    query: &mut SharingQuery,
    expression: ExprId,
) {
    let mut rights = Vec::new();
    let mut current = expression;
    loop {
        if let Some(ty) = get_node_type(checker, arena[current].id())
            && !can_share_type(checker, ty)
        {
            break;
        }
        match &arena[current] {
            Expr::FieldExpr { target, .. } | Expr::IndexExpr { target, .. } => current = *target,
            Expr::BinaryExpr { left, right, .. } => {
                rights.push(*right);
                current = *left;
            }
            _ => {
                collect_shared_node(checker, arena, facts, query, current);
                break;
            }
        }
    }
    for right in rights.into_iter().rev() {
        collect_shared(checker, arena, facts, query, right);
    }
}

fn collect_shared_node(
    checker: &Checker,
    arena: &AstArena,
    facts: &SharingFacts,
    query: &mut SharingQuery,
    expression: ExprId,
) {
    match &arena[expression] {
        Expr::Ident { id, .. } => {
            if let BodyRef::Local(local) = *get_ref(checker, *id) {
                follow_local(checker, arena, facts, query, local);
            }
        }
        Expr::CallExpr { id, data, .. } => {
            if matches!(get_ref(checker, *id), BodyRef::Constructor(_, _)) {
                for argument in &data.arguments {
                    collect_shared(checker, arena, facts, query, argument.value);
                }
            } else if let Some(argument) = find_shared_argument(checker, arena, expression) {
                collect_shared(checker, arena, facts, query, argument);
            }
        }
        Expr::StructLit { id, data, .. } => {
            for field in &data.fields {
                collect_shared(checker, arena, facts, query, field.value);
            }
            if let Some(base) = data.spread
                && has_tracked_fields(
                    checker,
                    get_node_type(checker, arena[base].id()),
                    &data.fields,
                )
            {
                let _ = id;
                collect_shared(checker, arena, facts, query, base);
            }
        }
        Expr::ArrayLit { elements, .. } => {
            for &element in elements {
                collect_shared(checker, arena, facts, query, element);
            }
        }
        Expr::MapLit { data, .. } => {
            for &key in &data.keys {
                collect_shared(checker, arena, facts, query, key);
            }
            for &value in &data.values {
                collect_shared(checker, arena, facts, query, value);
            }
        }
        Expr::MatchExpr { data, .. } => {
            for arm in &data.arms {
                if let Some(arm_body) = arm.body {
                    collect_shared(checker, arena, facts, query, arm_body);
                }
            }
        }
        Expr::BlockExpr { id, .. } => {
            if !query.blocks.insert(*id) {
                return;
            }
            for site in &facts.returns {
                if site.owner == *id {
                    collect_shared(checker, arena, facts, query, site.value);
                }
            }
        }
        Expr::UnaryExpr { operand, .. } => collect_shared(checker, arena, facts, query, *operand),
        Expr::AwaitExpr { operand, .. } => {
            if let Some(argument) = find_shared_argument(checker, arena, expression) {
                collect_shared(checker, arena, facts, query, argument);
            } else if matches!(arena[*operand], Expr::AsyncExpr { .. }) {
                collect_shared(checker, arena, facts, query, *operand);
            }
        }
        Expr::AsyncExpr { body, .. } => collect_shared(checker, arena, facts, query, *body),
        _ => {}
    }
}

fn follow_local(
    checker: &Checker,
    arena: &AstArena,
    facts: &SharingFacts,
    query: &mut SharingQuery,
    local: i32,
) {
    if is_stop_local(checker, facts, query.owner, local) {
        add_found(query, local);
        return;
    }
    if !query.visited.insert(local) {
        return;
    }
    if let Some(&first) = facts.given_first.get(&local) {
        let mut index = i32::try_from(first).unwrap_or(-1);
        while let Ok(slot) = usize::try_from(index)
            && slot < facts.givens.len()
        {
            collect_shared(checker, arena, facts, query, facts.givens[slot].value);
            index = facts.givens[slot].next;
        }
    }
    if let Some(&iterable) = facts.loop_sources.get(&local) {
        collect_iterable(checker, arena, facts, query, iterable);
    }
}

fn collect_iterable(
    checker: &Checker,
    arena: &AstArena,
    facts: &SharingFacts,
    query: &mut SharingQuery,
    iterable: ExprId,
) {
    if let Expr::CallExpr { id, data, .. } = &arena[iterable]
        && matches!(get_ref(checker, *id), BodyRef::Builtin(_))
    {
        for argument in &data.arguments {
            collect_shared(checker, arena, facts, query, argument.value);
        }
        return;
    }
    collect_shared(checker, arena, facts, query, iterable);
}

fn find_shared_locals(
    checker: &Checker,
    arena: &AstArena,
    facts: &SharingFacts,
    owner: NodeId,
    value: ExprId,
) -> Vec<i32> {
    let mut query = SharingQuery {
        owner,
        visited: Set::default(),
        blocks: Set::default(),
        found: Vec::new(),
    };
    collect_shared(checker, arena, facts, &mut query, value);
    query.found
}

fn check_function_returns(
    checker: &mut Checker,
    arena: &AstArena,
    facts: &SharingFacts,
    func_decl: &FuncDecl,
) {
    let shared = find_shared_parameter(func_decl);
    let mut reported = Set::default();
    for site in &facts.returns {
        if site.owner != -1 {
            continue;
        }
        for local in find_shared_locals(checker, arena, facts, -1, site.value) {
            let index = find_parameter_position(checker, &func_decl.parameters, local);
            let Ok(param_slot) = usize::try_from(index) else {
                continue;
            };
            if index == shared || !reported.insert(index) {
                continue;
            }
            report_shared_parameter(
                checker,
                arena,
                func_decl.result.as_ref(),
                &func_decl.parameters[param_slot].name,
                site,
            );
        }
    }
}

fn find_parameter_position(checker: &Checker, parameters: &[Param], local: i32) -> i32 {
    for (index, parameter) in parameters.iter().enumerate() {
        if find_body_declared_local(checker, checker.body, parameter.id) == local {
            return i32::try_from(index).unwrap_or(-1);
        }
    }
    -1
}

fn report_shared_parameter(
    checker: &mut Checker,
    arena: &AstArena,
    result: Option<&TypeExpr>,
    name: &str,
    site: &ReturnSite,
) {
    let pos = find_expression_start(arena, site.value);
    let mut fixes = Vec::new();
    let mut written = "";
    if let Some(result_type) = result {
        written = &result_type.result_from;
        if written.is_empty()
            && let Some(&end) = checker.scopes[checker.current]
                .facts
                .result_ends
                .get(&result_type.pos)
        {
            fixes.push(create_fix(
                format!("add from {name}"),
                vec![insert_at(end, format!(" from {name}"))],
            ));
        }
    }
    if !written.is_empty() {
        let copy_fixes = build_copy_fix(checker, arena, site.value);
        report_error_fix(
            checker,
            pos,
            "E0976",
            copy_fixes,
            &format!(
                "the result shares parameter \"{name}\", but the from marker names \"{written}\"; return a copy with copy(...)"
            ),
        );
        return;
    }
    report_error_fix(
        checker,
        pos,
        "E0976",
        fixes,
        &format!(
            "the result shares parameter \"{name}\"; write `from {name}` after the result type"
        ),
    );
}

fn check_arrow_returns(checker: &mut Checker, arena: &AstArena, facts: &SharingFacts) {
    for site in &facts.returns {
        let Some(&owner_expr) = facts.arrows.get(&site.owner) else {
            continue;
        };
        if matches!(arena[owner_expr], Expr::AsyncExpr { .. }) {
            for local in find_shared_locals(checker, arena, facts, site.owner, site.value) {
                let name = checker.bodies[checker.body].locals[local].name.clone();
                let copy_fixes = build_copy_fix(checker, arena, site.value);
                report_error_fix(
                    checker,
                    find_expression_start(arena, site.value),
                    "E0976",
                    copy_fixes,
                    &format!(
                        "the async block returns a value that shares captured \"{name}\"; return a copy with copy(...)"
                    ),
                );
            }
            continue;
        }
        if let Expr::ArrowExpr { data, .. } = &arena[owner_expr] {
            let shared =
                find_arrow_shared(checker, site.owner, data.result.as_ref(), &data.parameters);
            for local in find_shared_locals(checker, arena, facts, site.owner, site.value) {
                let index = find_parameter_position(checker, &data.parameters, local);
                if let Ok(param_slot) = usize::try_from(index) {
                    if index == shared {
                        continue;
                    }
                    let param_name = &data.parameters[param_slot].name;
                    if data.result.is_some() && !expects_fresh_result(checker, site.owner) {
                        report_shared_parameter(
                            checker,
                            arena,
                            data.result.as_ref(),
                            param_name,
                            site,
                        );
                    } else if data.result.is_none()
                        && shared < 0
                        && !expects_fresh_result(checker, site.owner)
                    {
                        let copy_fixes = build_copy_fix(checker, arena, site.value);
                        report_error_fix(
                            checker,
                            find_expression_start(arena, site.value),
                            "E0976",
                            copy_fixes,
                            &format!(
                                "the arrow function returns a value that shares its parameter \"{param_name}\"; write the result type with `from {param_name}`, or return a copy with copy(...)"
                            ),
                        );
                    } else {
                        let copy_fixes = build_copy_fix(checker, arena, site.value);
                        report_error_fix(
                            checker,
                            find_expression_start(arena, site.value),
                            "E0976",
                            copy_fixes,
                            &format!(
                                "the arrow function returns a value that shares its parameter \"{param_name}\", which its function type does not allow; return a copy with copy(...)"
                            ),
                        );
                    }
                } else {
                    let name = checker.bodies[checker.body].locals[local].name.clone();
                    let copy_fixes = build_copy_fix(checker, arena, site.value);
                    report_error_fix(
                        checker,
                        find_expression_start(arena, site.value),
                        "E0976",
                        copy_fixes,
                        &format!(
                            "the arrow function returns a value that shares captured \"{name}\"; a from marker can name only a parameter, so return a copy with copy(...)"
                        ),
                    );
                }
            }
        }
    }
}

fn find_arrow_shared(
    checker: &Checker,
    arrow_id: NodeId,
    result: Option<&TypeExpr>,
    parameters: &[Param],
) -> i32 {
    if let Some(Type::TFunc(func)) = get_node_type(checker, arrow_id) {
        return func.shared;
    }
    result.map_or(-1, |result_type| {
        find_parameter_index(parameters, &result_type.result_from)
    })
}

fn expects_fresh_result(checker: &Checker, arrow_id: NodeId) -> bool {
    let body = &checker.bodies[checker.body];
    body.closure_index
        .get(&arrow_id)
        .is_some_and(|&closure| body.closures[closure].expects_fresh)
}

fn build_copy_fix(checker: &Checker, arena: &AstArena, value: ExprId) -> Vec<Fix> {
    let value_id = arena[value].id();
    if let Some(value_type) = get_node_type(checker, value_id)
        && !can_share_type(checker, value_type)
    {
        return Vec::new();
    }
    let scope = &checker.scopes[checker.current];
    if let Some(&end) = scope.facts.value_ends.get(&value_id) {
        let start = find_expression_start(arena, value);
        return vec![create_fix(
            "copy the result",
            vec![insert_at(start, "copy("), insert_at(end, ")")],
        )];
    }
    Vec::new()
}

#[must_use]
pub(crate) fn find_expression_start(arena: &AstArena, expression: ExprId) -> Pos {
    let mut current = expression;
    while let Some(next) = find_chain_child(arena, current) {
        current = next;
    }
    arena[current].pos()
}
