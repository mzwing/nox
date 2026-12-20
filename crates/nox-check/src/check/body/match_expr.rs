//! Pattern resolution, `is`, `match`, and destructuring declarations (`check/match.nra`)

use nox_syntax::arena::{AstArena, ExprId, PatId};
use nox_syntax::ast::{Expr, FieldPattern, MatchArm, NodeId, PatCtorData, Pattern, Pos, TypeExpr};
use nox_syntax::fixes::{build_qualify_fix, create_edit, create_fix, insert_at};
use nox_syntax::parser::quote_go;
use smol_str::SmolStr;

use crate::check::body::arraypatterns::{
    check_destructure_lengths, is_instance_body, resolve_array_shape,
};
use crate::check::body::ctors::{find_enum_name, names_enum};
use crate::check::body::exprs::{check_expression, expect_type, find_field, is_hidden_struct};
use crate::check::body::patterns::{
    ArmTrie, CaseBudget, MATCH_WORK_LIMIT, bind_pattern_locals, collect_pattern_locals,
    count_pattern_nodes, create_arm_trie, find_missing_cases, get_pattern_id, get_pattern_pos,
    is_irrefutable, is_useful_arm, note_arm,
};
use crate::check::check::{
    BindingKind, BodyRef, Checker, LocalInfo, Walker, find_body_slot, find_import_at,
    get_expression_pos, get_local, get_ref, is_name_taken, pop_scope, push_scope, report_error,
    report_error_fix, set_binding, set_node_type, set_ref, starts_upper, type_string,
};
use crate::check::contracts::seed_pattern_facts;
use crate::check::resolve::resolve_type;
use crate::collections::Set;
use crate::types::{Type, is_integer};

fn find_variant(checker: &Checker, enum_index: i32, name: &str) -> i32 {
    for (index, variant) in checker.enums[enum_index].variants.iter().enumerate() {
        if variant.name == name {
            return i32::try_from(index).unwrap_or(-1);
        }
    }
    -1
}

fn create_pattern_local(
    checker: &mut Checker,
    node_id: NodeId,
    pos: Pos,
    name: &str,
    local_type: Type,
) {
    checker.local_count += 1;
    let body = checker.body;
    let shorthand = checker.scopes[checker.current]
        .facts
        .shorthand_ids
        .contains(&node_id);
    let local = LocalInfo {
        name: SmolStr::new(name),
        local_type,
        is_mutable: false,
        param: false,
        binding: BindingKind::Pattern,
        pos,
        no_escape: false,
        used: false,
        number: checker.local_count,
        name_pos: pos,
        shorthand,
        writes: Vec::new(),
        let_line: 0,
        let_column: 0,
        assigned: false,
        loop_source: String::new(),
        loop_contents: false,
        depth: 0,
    };
    let index = checker.bodies[body].locals.push(local);
    let slot = find_body_slot(&checker.bodies[body], node_id);
    if slot >= 0 {
        checker.bodies[body].declared[slot] = index;
    }
}

/// Resolves a match or destructuring pattern against `value_type` and binds its locals
pub fn resolve_pattern(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pattern: PatId,
    value_type: &Type,
) {
    let mut seen = Set::default();
    resolve_node(checker, walker, arena, pattern, value_type, &mut seen);
}

fn resolve_node(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pattern: PatId,
    value_type: &Type,
    seen: &mut Set<String>,
) {
    set_node_type(checker, get_pattern_id(arena, pattern), value_type.clone());
    match &arena[pattern] {
        Pattern::PatWildcard { .. } => {}
        Pattern::PatName { id, pos, name } => {
            resolve_name(checker, *id, *pos, name, value_type, seen);
        }
        Pattern::PatCtor { id, pos, data } => resolve_constructor(
            checker, walker, arena, pattern, *id, *pos, data, value_type, seen,
        ),
        Pattern::PatStruct { pos, fields, .. } => {
            resolve_struct(
                checker, walker, arena, pattern, *pos, fields, value_type, seen,
            );
        }
        Pattern::PatTuple { pos, arguments, .. } => {
            resolve_tuple(
                checker, walker, arena, pattern, *pos, arguments, value_type, seen,
            );
        }
        Pattern::PatArray {
            pos,
            elements,
            rest,
            ..
        } => resolve_array(
            checker, walker, arena, pattern, *pos, elements, *rest, value_type, seen,
        ),
        Pattern::PatLit { pos, literal, .. } => {
            resolve_literal(checker, walker, arena, *pos, *literal, value_type);
        }
        Pattern::PatOr { alternatives, .. } => {
            resolve_alternatives(checker, walker, arena, alternatives, value_type, seen);
        }
        Pattern::PatCompare { pos, operator, .. } => {
            if !is_integer(value_type) {
                let found = type_string(checker, value_type);
                report_error(
                    checker,
                    *pos,
                    "E0987",
                    &format!(
                        "the comparison pattern `{operator}` needs an integer value, found {found}"
                    ),
                );
            }
        }
    }
}

fn resolve_alternatives(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    alternatives: &[PatId],
    value_type: &Type,
    seen: &mut Set<String>,
) {
    resolve_node(checker, walker, arena, alternatives[0], value_type, seen);
    let mut first_locals = Vec::new();
    collect_pattern_locals(checker, arena, alternatives[0], &mut first_locals);
    for &alternative in &alternatives[1..] {
        let error_count = checker.errors.len();
        let mut alternative_seen = Set::default();
        resolve_node(
            checker,
            walker,
            arena,
            alternative,
            value_type,
            &mut alternative_seen,
        );
        if checker.errors.len() > error_count {
            continue;
        }
        let mut locals = Vec::new();
        collect_pattern_locals(checker, arena, alternative, &mut locals);
        if check_alternative_locals(checker, arena, alternative, &first_locals, &locals) {
            let mut node_ids = Vec::new();
            collect_name_ids(checker, arena, alternative, &mut node_ids);
            share_locals(checker, &first_locals, &node_ids);
        }
        for local in locals {
            checker.bodies[checker.body].locals[local].used = true;
        }
    }
}

fn find_local_by_name(checker: &Checker, locals: &[i32], name: &str) -> i32 {
    for &local in locals {
        if get_local(checker, local).name == name {
            return local;
        }
    }
    -1
}

fn check_alternative_locals(
    checker: &mut Checker,
    arena: &AstArena,
    alternative: PatId,
    first_locals: &[i32],
    locals: &[i32],
) -> bool {
    let pos = get_pattern_pos(arena, alternative);
    for &local in locals {
        let name = get_local(checker, local).name.clone();
        let first = find_local_by_name(checker, first_locals, &name);
        if first < 0 {
            let message = format!(
                "{} is bound in one alternative but not in the other; every alternative binds the same names",
                quote_go(&name)
            );
            report_error(checker, pos, "E0967", &message);
            return false;
        }
        let first_type = &get_local(checker, first).local_type;
        let ty = &get_local(checker, local).local_type;
        if first_type != ty {
            let message = format!(
                "{} has type {} here and {} in the first alternative; every alternative binds the same types",
                quote_go(&name),
                type_string(checker, ty),
                type_string(checker, first_type)
            );
            report_error(checker, pos, "E0968", &message);
            return false;
        }
    }
    for &first in first_locals {
        let name = get_local(checker, first).name.clone();
        if find_local_by_name(checker, locals, &name) < 0 {
            let message = format!(
                "{} is bound in one alternative but not in the other; every alternative binds the same names",
                quote_go(&name)
            );
            report_error(checker, pos, "E0967", &message);
            return false;
        }
    }
    true
}

fn collect_name_ids(
    checker: &Checker,
    arena: &AstArena,
    pat_id: PatId,
    node_ids: &mut Vec<NodeId>,
) {
    match &arena[pat_id] {
        Pattern::PatName { id, .. } => {
            let body = &checker.bodies[checker.body];
            let slot = find_body_slot(body, *id);
            if slot >= 0 && body.declared[slot] >= 0 {
                node_ids.push(*id);
            }
        }
        Pattern::PatCtor { data, .. } => {
            for &argument in &data.arguments {
                collect_name_ids(checker, arena, argument, node_ids);
            }
        }
        Pattern::PatTuple { arguments, .. } => {
            for &argument in arguments {
                collect_name_ids(checker, arena, argument, node_ids);
            }
        }
        Pattern::PatStruct { fields, .. } => {
            for field in fields {
                collect_name_ids(checker, arena, field.pattern, node_ids);
            }
        }
        Pattern::PatArray { elements, rest, .. } => {
            for &element in elements {
                collect_name_ids(checker, arena, element, node_ids);
            }
            if let Some(rest_pattern) = *rest {
                collect_name_ids(checker, arena, rest_pattern, node_ids);
            }
        }
        Pattern::PatOr { alternatives, .. } => {
            for &alternative in alternatives {
                collect_name_ids(checker, arena, alternative, node_ids);
            }
        }
        Pattern::PatWildcard { .. } | Pattern::PatLit { .. } | Pattern::PatCompare { .. } => {}
    }
}

fn share_locals(checker: &mut Checker, first_locals: &[i32], node_ids: &[NodeId]) {
    for &node_id in node_ids {
        let slot = find_body_slot(&checker.bodies[checker.body], node_id);
        let name = get_local(checker, checker.bodies[checker.body].declared[slot])
            .name
            .clone();
        let first = find_local_by_name(checker, first_locals, &name);
        if first >= 0 {
            checker.bodies[checker.body].declared[slot] = first;
        }
    }
}

fn resolve_name(
    checker: &mut Checker,
    node_id: NodeId,
    pos: Pos,
    name: &str,
    value_type: &Type,
    seen: &mut Set<String>,
) {
    if let Type::TEnum(enum_index) = value_type {
        let variant_index = find_variant(checker, *enum_index, name);
        if variant_index >= 0 {
            set_ref(
                checker,
                node_id,
                BodyRef::Constructor(*enum_index, variant_index),
            );
            require_qualified(checker, pos, name, *enum_index);
            return;
        }
        if starts_upper(name) {
            let message = format!(
                "enum {} has no constructor {}",
                type_string(checker, value_type),
                quote_go(name)
            );
            report_error(checker, pos, "E0304", &message);
            return;
        }
    } else if starts_upper(name) {
        let message = format!(
            "{name} is not a constructor of {}; a name that binds starts with a lowercase letter",
            type_string(checker, value_type)
        );
        report_error(checker, pos, "E0700", &message);
        return;
    }
    if !seen.insert(name.to_owned()) {
        report_error(
            checker,
            pos,
            "E0701",
            &format!("{} is bound twice in this pattern", quote_go(name)),
        );
        return;
    }
    if is_name_taken(checker, name) {
        report_error(
            checker,
            pos,
            "E0103",
            &format!(
                "{} is already declared in this function; shadowing is not allowed",
                quote_go(name)
            ),
        );
    }
    create_pattern_local(checker, node_id, pos, name, value_type.clone());
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches resolveConstructor signature"
)]
fn resolve_constructor(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pattern: PatId,
    node_id: NodeId,
    pos: Pos,
    data: &PatCtorData,
    value_type: &Type,
    seen: &mut Set<String>,
) {
    let enum_name = &data.enum_name;
    let name = &data.name;
    let arguments = &data.arguments;
    let bare = data.bare;
    let enum_index = read_enum_index(value_type);
    if enum_index < 0 {
        let message = format!(
            "constructor pattern {name} needs an enum value, found {}",
            type_string(checker, value_type)
        );
        report_error(checker, pos, "E0702", &message);
        bind_rest(checker, arena, pattern, seen);
        return;
    }
    if !enum_name.is_empty() && !names_enum(checker, enum_name, enum_index) {
        let message = format!(
            "{enum_name}.{name} does not match a value of type {}",
            type_string(checker, value_type)
        );
        report_error(checker, pos, "E0703", &message);
        bind_rest(checker, arena, pattern, seen);
        return;
    }
    let variant_index = find_variant(checker, enum_index, name);
    let Ok(variant_slot) = usize::try_from(variant_index) else {
        let message = format!(
            "enum {} has no constructor {}",
            type_string(checker, value_type),
            quote_go(name)
        );
        report_error(checker, pos, "E0304", &message);
        bind_rest(checker, arena, pattern, seen);
        return;
    };
    set_ref(
        checker,
        node_id,
        BodyRef::Constructor(enum_index, variant_index),
    );
    if enum_name.is_empty() {
        require_qualified(checker, pos, name, enum_index);
    }
    if bare {
        return;
    }
    let variant = checker.enums[enum_index].variants[variant_slot].clone();
    if arguments.len() != variant.fields.len() {
        report_error(
            checker,
            pos,
            "E0704",
            &format!(
                "{} has {} fields, the pattern lists {}",
                variant.name,
                variant.fields.len(),
                arguments.len()
            ),
        );
        bind_rest(checker, arena, pattern, seen);
        return;
    }
    for (&argument, field) in arguments.iter().zip(&variant.fields) {
        resolve_node(checker, walker, arena, argument, &field.ty, seen);
    }
}

const fn read_enum_index(enum_type: &Type) -> i32 {
    if let Type::TEnum(index) = enum_type {
        *index
    } else {
        -1
    }
}

#[expect(clippy::too_many_arguments, reason = "matches resolveStruct signature")]
fn resolve_struct(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pattern: PatId,
    pos: Pos,
    fields: &[FieldPattern],
    value_type: &Type,
    seen: &mut Set<String>,
) {
    let struct_index = if let Type::TStruct(index) = value_type
        && !checker.structs[*index].tuple
    {
        *index
    } else {
        -1
    };
    if struct_index < 0 {
        if *value_type != Type::TVoid {
            let message = format!(
                "a struct pattern needs a struct value, found {}",
                type_string(checker, value_type)
            );
            report_error(checker, pos, "E0705", &message);
        }
        bind_rest(checker, arena, pattern, seen);
        return;
    }
    let text = type_string(checker, value_type);
    if is_hidden_struct(checker, struct_index) {
        let message = format!(
            "cannot match the fields of {text}: it is an opaque struct of module {}",
            quote_go(&checker.structs[struct_index].module)
        );
        report_error(checker, pos, "E0720", &message);
    }
    let mut given = Set::default();
    let struct_fields = checker.structs[struct_index].fields.clone();
    for field_pattern in fields {
        let field_index = find_field(&struct_fields, &field_pattern.name);
        let Ok(field_slot) = usize::try_from(field_index) else {
            report_error(
                checker,
                field_pattern.pos,
                "E0204",
                &format!(
                    "struct {text} has no field {}",
                    quote_go(&field_pattern.name)
                ),
            );
            bind_rest(checker, arena, field_pattern.pattern, seen);
            continue;
        };
        if !given.insert(field_pattern.name.clone()) {
            report_error(
                checker,
                field_pattern.pos,
                "E0706",
                &format!("field {} is listed twice", quote_go(&field_pattern.name)),
            );
            bind_rest(checker, arena, field_pattern.pattern, seen);
            continue;
        }
        resolve_node(
            checker,
            walker,
            arena,
            field_pattern.pattern,
            &struct_fields[field_slot].ty,
            seen,
        );
    }
}

#[expect(clippy::too_many_arguments, reason = "matches resolveTuple signature")]
fn resolve_tuple(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pattern: PatId,
    pos: Pos,
    arguments: &[PatId],
    value_type: &Type,
    seen: &mut Set<String>,
) {
    let struct_index = if let Type::TStruct(index) = value_type
        && checker.structs[*index].tuple
    {
        *index
    } else {
        -1
    };
    if struct_index < 0 {
        if *value_type != Type::TVoid {
            let message = format!(
                "a tuple pattern needs a tuple value, found {}",
                type_string(checker, value_type)
            );
            report_error(checker, pos, "E0707", &message);
        }
        bind_rest(checker, arena, pattern, seen);
        return;
    }
    let struct_fields = checker.structs[struct_index].fields.clone();
    if arguments.len() != struct_fields.len() {
        let message = format!(
            "{} has {} elements, the pattern lists {}",
            type_string(checker, value_type),
            struct_fields.len(),
            arguments.len()
        );
        report_error(checker, pos, "E0708", &message);
        bind_rest(checker, arena, pattern, seen);
        return;
    }
    for (&argument, field) in arguments.iter().zip(&struct_fields) {
        resolve_node(checker, walker, arena, argument, &field.ty, seen);
    }
}

#[expect(clippy::too_many_arguments, reason = "matches resolveArray signature")]
fn resolve_array(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pattern: PatId,
    pos: Pos,
    elements: &[PatId],
    rest: Option<PatId>,
    value_type: &Type,
    seen: &mut Set<String>,
) {
    if let Some(element_type) =
        resolve_array_shape(checker, arena, pos, elements.len(), rest, value_type)
    {
        for &element in elements {
            resolve_node(checker, walker, arena, element, &element_type, seen);
        }
        if let Some(rest_pattern) = rest {
            resolve_node(checker, walker, arena, rest_pattern, value_type, seen);
        }
        return;
    }
    bind_rest(checker, arena, pattern, seen);
}

fn resolve_literal(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    literal: ExprId,
    value_type: &Type,
) {
    let is_primitive = is_integer(value_type)
        || matches!(
            value_type,
            Type::TF64 | Type::TF32 | Type::TBool | Type::TChar | Type::TStr | Type::TStringBuilder
        );
    if !is_primitive {
        let message = format!(
            "a literal pattern needs an int, f64, bool, char or string value, found {}",
            type_string(checker, value_type)
        );
        report_error(checker, pos, "E0709", &message);
        return;
    }
    let found = check_expression(checker, walker, arena, literal, Some(value_type));
    expect_type(checker, pos, Some(value_type), &found);
}

fn bind_rest(checker: &mut Checker, arena: &AstArena, pat_id: PatId, seen: &mut Set<String>) {
    match &arena[pat_id] {
        Pattern::PatName { id, pos, name } => {
            let body = &checker.bodies[checker.body];
            let slot = find_body_slot(body, *id);
            let is_declared = slot >= 0 && body.declared[slot] >= 0;
            if *get_ref(checker, *id) == BodyRef::Unresolved
                && !is_declared
                && !starts_upper(name)
                && seen.insert(name.to_string())
            {
                create_pattern_local(checker, *id, *pos, name, Type::TVoid);
            }
        }
        Pattern::PatCtor { data, .. } => {
            for &argument in &data.arguments {
                bind_rest(checker, arena, argument, seen);
            }
        }
        Pattern::PatTuple { arguments, .. } => {
            for &argument in arguments {
                bind_rest(checker, arena, argument, seen);
            }
        }
        Pattern::PatStruct { fields, .. } => {
            for field in fields {
                bind_rest(checker, arena, field.pattern, seen);
            }
        }
        Pattern::PatArray { elements, rest, .. } => {
            for &element in elements {
                bind_rest(checker, arena, element, seen);
            }
            if let Some(rest_pattern) = *rest {
                bind_rest(checker, arena, rest_pattern, seen);
            }
        }
        Pattern::PatOr { alternatives, .. } => {
            for &alternative in alternatives {
                bind_rest(checker, arena, alternative, seen);
            }
        }
        Pattern::PatWildcard { .. } | Pattern::PatLit { .. } | Pattern::PatCompare { .. } => {}
    }
}

fn require_qualified(checker: &mut Checker, pos: Pos, name: &str, enum_index: i32) {
    let info = checker.enums[enum_index].clone();
    if info.module.is_empty() {
        if (name == "Some" || name == "None") && info.name == "Option" {
            return;
        }
        if (name == "Ok" || name == "Err") && info.name == "Result" {
            return;
        }
    }
    let visible_name = find_enum_name(checker, enum_index);
    let is_visible = !visible_name.is_empty();
    let enum_name = if is_visible {
        visible_name
    } else {
        info.name.to_string()
    };
    let mut fix = build_qualify_fix(pos, &enum_name);
    if !is_visible && !info.module.is_empty() {
        fix.edits.push(insert_at(
            find_import_at(checker),
            format!("import {{ {enum_name} }} from \"{}\"\n", info.module),
        ));
    }
    report_error_fix(
        checker,
        pos,
        "E0323",
        vec![fix],
        &format!("constructor {name} needs its enum; write {enum_name}.{name}"),
    );
}

/// Type-checks a pattern-matching expression used in a boolean condition
pub fn check_pattern_expression(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    expr_id: ExprId,
    want: Option<&Type>,
) -> Type {
    match &arena[expr_id] {
        Expr::IsExpr {
            pos,
            subject,
            pattern,
            ..
        } => check_is(checker, walker, arena, *pos, *subject, *pattern, false),
        Expr::MatchExpr { pos, data, .. } => check_match(
            checker,
            walker,
            arena,
            *pos,
            data.subject,
            &data.arms,
            want,
            true,
        ),
        _ => Type::TVoid,
    }
}

fn find_alternatives(arena: &AstArena, pat_id: PatId) -> Option<Pos> {
    match &arena[pat_id] {
        Pattern::PatOr { pos, .. } => Some(*pos),
        Pattern::PatCtor { data, .. } => find_alternatives_in(arena, &data.arguments),
        Pattern::PatTuple { arguments, .. } => find_alternatives_in(arena, arguments),
        Pattern::PatArray { elements, .. } => find_alternatives_in(arena, elements),
        Pattern::PatStruct { fields, .. } => fields
            .iter()
            .find_map(|field| find_alternatives(arena, field.pattern)),
        _ => None,
    }
}

fn find_alternatives_in(arena: &AstArena, patterns: &[PatId]) -> Option<Pos> {
    patterns
        .iter()
        .find_map(|&pattern| find_alternatives(arena, pattern))
}

/// Type-checks an `is` pattern test expression
pub fn check_is(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    subject: ExprId,
    pattern: PatId,
    binds: bool,
) -> Type {
    let subject_type = check_expression(checker, walker, arena, subject, None);
    if let Some(alternatives_pos) = find_alternatives(arena, pattern) {
        report_error(
            checker,
            alternatives_pos,
            "E0974",
            "an `is` test takes one pattern, not alternatives; use `match` to list alternatives",
        );
        return Type::TBool;
    }
    resolve_pattern(checker, walker, arena, pattern, &subject_type);
    let mut locals = Vec::new();
    collect_pattern_locals(checker, arena, pattern, &mut locals);
    if !locals.is_empty() && !binds {
        report_error(
            checker,
            pos,
            "E0710",
            "an `is` pattern can only bind names when it is the whole condition of an if or a conditional expression",
        );
    }
    Type::TBool
}

fn report_covered_alternatives(
    checker: &mut Checker,
    arena: &AstArena,
    trie: &mut ArmTrie,
    rows: &[Vec<Option<PatId>>],
    pat_id: PatId,
    subject_type: &Type,
    budget: &mut CaseBudget,
) {
    if let Pattern::PatOr { alternatives, .. } = &arena[pat_id] {
        let mut previous = Vec::new();
        for &alternative in alternatives {
            if !is_useful_arm(
                checker,
                arena,
                trie,
                rows,
                &previous,
                alternative,
                subject_type,
                budget,
            ) {
                report_error(
                    checker,
                    get_pattern_pos(arena, alternative),
                    "E0974",
                    "this alternative is unreachable: the arms and alternatives before it already match every value it matches",
                );
            }
            note_arm(checker, arena, trie, alternative, subject_type);
            previous.push(vec![Some(alternative)]);
        }
    }
}

/// Type-checks a `match` expression, checking arm exhaustiveness and redundancy
#[expect(clippy::too_many_arguments, reason = "matches checkMatch signature")]
pub fn check_match(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    subject: ExprId,
    arms: &[MatchArm],
    want: Option<&Type>,
    is_value: bool,
) -> Type {
    let subject_type = check_expression(checker, walker, arena, subject, None);
    if subject_type == Type::TVoid {
        report_error(checker, pos, "E0711", "match needs a value, found void");
        return Type::TVoid;
    }
    let mut rows = Vec::new();
    let mut trie = create_arm_trie();
    let pattern_count: usize = arms
        .iter()
        .map(|arm| count_pattern_nodes(arena, arm.pattern))
        .sum();
    let mut budget = CaseBudget {
        remaining: 10,
        work: MATCH_WORK_LIMIT
            + 2 * i64::try_from(arms.len()).unwrap_or(0)
                * i64::try_from(pattern_count).unwrap_or(0),
        exhausted: false,
    };
    let mut pattern_failed = false;
    let mut result = want.cloned();
    let judges_arms = !is_instance_body(checker);
    for arm in arms {
        push_scope(checker);
        let error_count = checker.errors.len();
        resolve_pattern(checker, walker, arena, arm.pattern, &subject_type);
        if checker.errors.len() > error_count {
            pattern_failed = true;
            pop_scope(checker);
            continue;
        }
        let mut locals = Vec::new();
        collect_pattern_locals(checker, arena, arm.pattern, &mut locals);
        bind_pattern_locals(checker, &locals);
        seed_pattern_facts(checker, arena, subject, arm.pattern);

        if judges_arms
            && !matches!(arena[arm.pattern], Pattern::PatOr { .. })
            && !is_useful_arm(
                checker,
                arena,
                &trie,
                &rows,
                &[],
                arm.pattern,
                &subject_type,
                &mut budget,
            )
        {
            report_error_fix(
                checker,
                arm.pos,
                "E0983",
                vec![create_fix(
                    "remove the unreachable arm",
                    vec![create_edit(arm.pos, arm.next, "")],
                )],
                "this arm is unreachable: the arms before it already match every value it matches",
            );
        }

        if let Some(guard) = arm.guard {
            let guard_type = check_expression(checker, walker, arena, guard, Some(&Type::TBool));
            expect_type(
                checker,
                get_expression_pos(arena, guard),
                Some(&Type::TBool),
                &guard_type,
            );
        } else if judges_arms {
            report_covered_alternatives(
                checker,
                arena,
                &mut trie,
                &rows,
                arm.pattern,
                &subject_type,
                &mut budget,
            );
            rows.push(vec![Some(arm.pattern)]);
            note_arm(checker, arena, &mut trie, arm.pattern, &subject_type);
        }
        if let Some(block) = &arm.block {
            if is_value {
                let found =
                    walker.check_block_body(checker, arena, block.pos, block, result.as_ref());
                if result.is_none() {
                    result = Some(found.clone());
                }
                expect_type(checker, block.pos, result.as_ref(), &found);
            } else {
                walker.check_block(checker, arena, block);
            }
        } else if let Some(body) = arm.body {
            let found = check_expression(checker, walker, arena, body, result.as_ref());
            if is_value {
                if result.is_none() {
                    result = Some(found.clone());
                }
                expect_type(
                    checker,
                    get_expression_pos(arena, body),
                    result.as_ref(),
                    &found,
                );
            }
        }
        pop_scope(checker);
    }

    if !pattern_failed && judges_arms {
        let missing = find_missing_cases(
            checker,
            arena,
            &rows,
            std::slice::from_ref(&subject_type),
            &mut budget,
        );
        if budget.exhausted {
            report_error(
                checker,
                pos,
                "E0727",
                "this match has too many arms and columns to check; split it into smaller matches",
            );
        } else if !missing.is_empty() {
            let mut names = Vec::with_capacity(missing.len());
            let mut other = false;
            for example in missing {
                if example[0] == "_" {
                    other = true;
                }
                names.push(example[0].clone());
            }
            if other {
                let message = format!(
                    "match does not cover every {} value; add a `_` arm",
                    type_string(checker, &subject_type)
                );
                report_error(checker, pos, "E0713", &message);
            } else {
                report_error(
                    checker,
                    pos,
                    "E0714",
                    &format!(
                        "match does not cover {}; add the cases or a `_` arm",
                        names.join(", ")
                    ),
                );
            }
        }
    }
    if is_value {
        return result.unwrap_or(Type::TVoid);
    }
    Type::TVoid
}

/// Type-checks a destructuring binding declaration against its initializer value
pub fn check_destructure(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    is_mutable: bool,
    pattern: PatId,
    ty: Option<&TypeExpr>,
    value: ExprId,
) {
    let want = ty.map(|type_expression| resolve_type(checker, type_expression));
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
    if let Some(alternatives_pos) = find_alternatives(arena, pattern) {
        report_error(
            checker,
            alternatives_pos,
            "E0974",
            "a destructuring takes one pattern, not alternatives; use `match` to list alternatives",
        );
    }
    resolve_pattern(checker, walker, arena, pattern, &found);
    let has_length_error = check_destructure_lengths(checker, arena, pattern);
    if !has_length_error && !is_irrefutable(checker, arena, pattern) {
        let message = format!(
            "this pattern does not match every {}; use match or `is` to test a value",
            type_string(checker, &found)
        );
        report_error(checker, get_pattern_pos(arena, pattern), "E0715", &message);
    }

    let mut locals = Vec::new();
    collect_pattern_locals(checker, arena, pattern, &mut locals);
    for &index in &locals {
        let body = checker.body;
        checker.bodies[body].locals[index].is_mutable = is_mutable;
        set_binding(checker, index, arena, value, BindingKind::Destructured);
    }
    bind_pattern_locals(checker, &locals);
    seed_pattern_facts(checker, arena, value, pattern);
}
