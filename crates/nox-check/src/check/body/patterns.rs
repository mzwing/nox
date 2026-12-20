//! Pattern narrowing, irrefutability, exhaustiveness, and arm tries (`check/patterns.nra`)

use nox_syntax::arena::{AstArena, ExprId, PatId};
use nox_syntax::ast::{Expr, FieldPattern, NodeId, Pattern};

use crate::check::body::arraypatterns::{
    count_length_constructors, describe_length, find_length_limit, is_array_shape_irrefutable,
    is_length_column, list_length_types, specialize_array,
};
use crate::check::check::{BodyRef, Checker, get_ref};
pub use crate::check::check::{
    bind_pattern_locals, collect_pattern_locals, end_narrowing, fact_key, find_narrowable,
    find_narrowed, find_relation_count, get_pattern_pos, relation_count_key, relation_key,
    relation_partner_key, set_narrowed,
};
use crate::collections::Map;
use crate::types::Type;

/// Maximum work units spent analyzing match exhaustiveness and redundancy before bailing out
pub const MATCH_WORK_LIMIT: i64 = 4_000_000;

const WILDCARD_ID: usize = 0;
const END_ID: usize = 1;
const EDGE_STRIDE: usize = 33_554_432;

/// Returns the AST node ID attached to `pat_id`
#[must_use]
pub fn get_pattern_id(arena: &AstArena, pat_id: PatId) -> NodeId {
    arena[pat_id].id()
}

/// Returns the sibling variant index of a two-variant enum, or `-1` otherwise
#[must_use]
pub fn find_other_variant(checker: &Checker, enum_index: i32, variant_index: i32) -> i32 {
    if variant_index < 0 || checker.enums[enum_index].variants.len() != 2 {
        return -1;
    }
    1 - variant_index
}

/// Returns whether `pat_id` matches every value of its type
#[must_use]
pub fn is_irrefutable(checker: &Checker, arena: &AstArena, pat_id: PatId) -> bool {
    match &arena[pat_id] {
        Pattern::PatWildcard { .. } => true,
        Pattern::PatName { id, .. } => is_single_variant_or_binding(checker, *id),
        Pattern::PatCtor { id, data, .. } => {
            is_single_variant(checker, *id) && all_irrefutable(checker, arena, &data.arguments)
        }
        Pattern::PatStruct { fields, .. } => struct_fields_irrefutable(checker, arena, fields),
        Pattern::PatTuple { arguments, .. } => all_irrefutable(checker, arena, arguments),
        Pattern::PatArray {
            id, elements, rest, ..
        } => {
            is_array_shape_irrefutable(checker, *id, elements.len(), rest.is_some())
                && all_irrefutable(checker, arena, elements)
        }
        Pattern::PatOr { alternatives, .. } => is_any_irrefutable(checker, arena, alternatives),
        Pattern::PatLit { .. } | Pattern::PatCompare { .. } => false,
    }
}

fn is_any_irrefutable(checker: &Checker, arena: &AstArena, patterns: &[PatId]) -> bool {
    patterns
        .iter()
        .any(|&pattern| is_irrefutable(checker, arena, pattern))
}

fn is_single_variant_or_binding(checker: &Checker, node_id: NodeId) -> bool {
    if let BodyRef::Constructor(enum_index, _) = get_ref(checker, node_id) {
        return checker.enums[*enum_index].variants.len() == 1;
    }
    true
}

fn is_single_variant(checker: &Checker, node_id: NodeId) -> bool {
    if let BodyRef::Constructor(enum_index, _) = get_ref(checker, node_id) {
        return checker.enums[*enum_index].variants.len() == 1;
    }
    false
}

fn all_irrefutable(checker: &Checker, arena: &AstArena, patterns: &[PatId]) -> bool {
    patterns
        .iter()
        .all(|&pattern| is_irrefutable(checker, arena, pattern))
}

fn struct_fields_irrefutable(checker: &Checker, arena: &AstArena, fields: &[FieldPattern]) -> bool {
    fields
        .iter()
        .all(|field| is_irrefutable(checker, arena, field.pattern))
}

/// Returns whether every sub-pattern inside a constructor or tuple pattern is irrefutable
#[must_use]
pub fn are_arguments_irrefutable(checker: &Checker, arena: &AstArena, pat_id: PatId) -> bool {
    match &arena[pat_id] {
        Pattern::PatCtor { data, .. } => all_irrefutable(checker, arena, &data.arguments),
        Pattern::PatTuple { arguments, .. } => all_irrefutable(checker, arena, arguments),
        _ => true,
    }
}

fn create_wildcards(count: usize) -> Vec<Option<PatId>> {
    vec![None; count]
}

/// Returns whether `pattern` is absent or matches unconditionally like a wildcard
#[must_use]
pub fn is_wild(checker: &Checker, arena: &AstArena, pattern: Option<PatId>) -> bool {
    let Some(pat_id) = pattern else {
        return true;
    };
    match &arena[pat_id] {
        Pattern::PatWildcard { .. } => true,
        Pattern::PatName { id, .. } => matches!(get_ref(checker, *id), BodyRef::Unresolved),
        Pattern::PatArray {
            elements,
            rest: Some(_),
            ..
        } => elements.is_empty(),
        _ => false,
    }
}

fn count_constructors(checker: &Checker, ty: &Type) -> i32 {
    match ty {
        Type::TEnum(index) => i32::try_from(checker.enums[*index].variants.len()).unwrap_or(0),
        Type::TStruct(_) => 1,
        Type::TBool => 2,
        _ => -1,
    }
}

fn list_constructor_types(checker: &Checker, ty: &Type, constructor_index: usize) -> Vec<Type> {
    match ty {
        Type::TEnum(index) => checker.enums[*index].variants[constructor_index]
            .fields
            .iter()
            .map(|field| field.ty.clone())
            .collect(),
        Type::TStruct(index) => checker.structs[*index]
            .fields
            .iter()
            .map(|field| field.ty.clone())
            .collect(),
        _ => Vec::new(),
    }
}

fn find_specialized_head(
    checker: &Checker,
    arena: &AstArena,
    pattern: Option<PatId>,
    ty: &Type,
    selected: i32,
    constructor_index: usize,
    argument_count: usize,
) -> Vec<Option<PatId>> {
    if selected >= 0
        && let Some(patterns) = specialize(
            checker,
            arena,
            pattern,
            ty,
            constructor_index,
            argument_count,
        )
    {
        return patterns;
    }
    create_wildcards(argument_count)
}

fn specialize(
    checker: &Checker,
    arena: &AstArena,
    pattern: Option<PatId>,
    ty: &Type,
    constructor_index: usize,
    count: usize,
) -> Option<Vec<Option<PatId>>> {
    if is_wild(checker, arena, pattern) {
        return Some(create_wildcards(count));
    }
    let Some(pat_id) = pattern else {
        return Some(create_wildcards(count));
    };
    match &arena[pat_id] {
        Pattern::PatName { id, .. } => {
            if let BodyRef::Constructor(_, variant_index) = get_ref(checker, *id)
                && *variant_index != i32::try_from(constructor_index).unwrap_or(-1)
            {
                return None;
            }
            Some(create_wildcards(count))
        }
        Pattern::PatCtor { id, data, .. } => {
            if let BodyRef::Constructor(_, variant_index) = get_ref(checker, *id) {
                if *variant_index != i32::try_from(constructor_index).unwrap_or(-1) {
                    return None;
                }
                if data.bare || data.arguments.len() != count {
                    return Some(create_wildcards(count));
                }
                return Some(data.arguments.iter().copied().map(Some).collect());
            }
            Some(create_wildcards(count))
        }
        Pattern::PatTuple { arguments, .. } => {
            if arguments.len() == count {
                Some(arguments.iter().copied().map(Some).collect())
            } else {
                Some(create_wildcards(count))
            }
        }
        Pattern::PatArray { elements, rest, .. } => specialize_array(elements, *rest, count),
        Pattern::PatStruct { fields, .. } => {
            let mut out = create_wildcards(count);
            if let Type::TStruct(struct_index) = ty {
                let struct_fields = &checker.structs[*struct_index].fields;
                for field_pattern in fields {
                    for (index, struct_field) in struct_fields.iter().enumerate() {
                        if struct_field.name == field_pattern.name {
                            out[index] = Some(field_pattern.pattern);
                        }
                    }
                }
            }
            Some(out)
        }
        Pattern::PatLit { literal, .. } => {
            if let Expr::BoolLit { value, .. } = &arena[*literal] {
                if (constructor_index == 1) != *value {
                    return None;
                }
                return Some(Vec::new());
            }
            Some(create_wildcards(count))
        }
        _ => Some(create_wildcards(count)),
    }
}

fn has_alternative_head(arena: &AstArena, rows: &[Vec<Option<PatId>>]) -> bool {
    rows.iter().any(|row| {
        row.first()
            .copied()
            .flatten()
            .is_some_and(|pat_id| matches!(arena[pat_id], Pattern::PatOr { .. }))
    })
}

fn expand_alternative_heads(
    arena: &AstArena,
    rows: &[Vec<Option<PatId>>],
) -> Vec<Vec<Option<PatId>>> {
    let mut expanded = Vec::with_capacity(rows.len());
    for row in rows {
        if let Some(head_id) = row[0]
            && let Pattern::PatOr { alternatives, .. } = &arena[head_id]
        {
            let rest = &row[1..];
            for &alternative in alternatives {
                let mut combined = Vec::with_capacity(1 + rest.len());
                combined.push(Some(alternative));
                combined.extend_from_slice(rest);
                expanded.push(combined);
            }
        } else {
            expanded.push(row.clone());
        }
    }
    expanded
}

fn join_items<T: Clone>(first: &[T], second: &[T]) -> Vec<T> {
    let mut out = Vec::with_capacity(first.len() + second.len());
    out.extend_from_slice(first);
    out.extend_from_slice(second);
    out
}

/// Shared remaining-example and work budget for match exhaustiveness and redundancy checks
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CaseBudget {
    /// Maximum number of missing-case examples still to collect
    pub remaining: usize,
    /// Remaining work units before aborting the search
    pub work: i64,
    /// Set to `true` once `work` runs out
    pub exhausted: bool,
}

/// Counts total AST pattern nodes rooted at `pat_id`
#[must_use]
pub fn count_pattern_nodes(arena: &AstArena, pat_id: PatId) -> usize {
    let mut count = 1;
    match &arena[pat_id] {
        Pattern::PatCtor { data, .. } => {
            for &argument in &data.arguments {
                count += count_pattern_nodes(arena, argument);
            }
        }
        Pattern::PatTuple { arguments, .. } => {
            for &argument in arguments {
                count += count_pattern_nodes(arena, argument);
            }
        }
        Pattern::PatStruct { fields, .. } => {
            for field in fields {
                count += count_pattern_nodes(arena, field.pattern);
            }
        }
        Pattern::PatArray { elements, rest, .. } => {
            for &element in elements {
                count += count_pattern_nodes(arena, element);
            }
            if let Some(rest_pattern) = *rest {
                count += count_pattern_nodes(arena, rest_pattern);
            }
        }
        Pattern::PatOr { alternatives, .. } => {
            for &alternative in alternatives {
                count += count_pattern_nodes(arena, alternative);
            }
        }
        _ => {}
    }
    count
}

fn spend_work(budget: &mut CaseBudget, rows: usize, columns: usize) -> bool {
    let charge = 1_i64.saturating_add(
        i64::try_from(rows)
            .unwrap_or(i64::MAX)
            .saturating_mul(i64::try_from(columns).unwrap_or(i64::MAX)),
    );
    budget.work -= charge;
    if budget.work < 0 {
        budget.exhausted = true;
    }
    !budget.exhausted
}

fn find_missing_inside(
    checker: &Checker,
    arena: &AstArena,
    rows: &[Vec<Option<PatId>>],
    types: &[Type],
    budget: &mut CaseBudget,
) -> Vec<Vec<String>> {
    if !spend_work(budget, rows.len(), types.len()) {
        return Vec::new();
    }
    find_missing_cases(checker, arena, rows, types, budget)
}

fn is_useful_inside(
    checker: &Checker,
    arena: &AstArena,
    rows: &[Vec<Option<PatId>>],
    vector: &[Option<PatId>],
    types: &[Type],
    budget: &mut CaseBudget,
) -> bool {
    if !spend_work(budget, rows.len(), types.len()) {
        return true;
    }
    is_useful(checker, arena, rows, vector, types, budget)
}

fn is_wild_row(checker: &Checker, arena: &AstArena, row: &[Option<PatId>]) -> bool {
    row.iter().all(|&pattern| is_wild(checker, arena, pattern))
}

/// Collects uncovered pattern examples for a match matrix within `budget`
pub fn find_missing_cases(
    checker: &Checker,
    arena: &AstArena,
    rows: &[Vec<Option<PatId>>],
    types: &[Type],
    budget: &mut CaseBudget,
) -> Vec<Vec<String>> {
    if budget.remaining == 0 || budget.exhausted {
        return Vec::new();
    }
    if rows.is_empty() {
        budget.remaining -= 1;
        return vec![vec!["_".to_owned(); types.len()]];
    }
    if types.is_empty() {
        return Vec::new();
    }
    if rows.iter().any(|row| is_wild_row(checker, arena, row)) {
        return Vec::new();
    }
    if has_alternative_head(arena, rows) {
        let expanded = expand_alternative_heads(arena, rows);
        return find_missing_inside(checker, arena, &expanded, types, budget);
    }
    let ty = &types[0];
    let rest_types = &types[1..];
    let all_wild = rows.iter().all(|row| is_wild(checker, arena, row[0]));
    if !all_wild && is_length_column(ty) {
        return find_missing_lengths(checker, arena, rows, ty, rest_types, budget);
    }
    let count = count_constructors(checker, ty);

    if count < 0 || all_wild {
        let defaults: Vec<Vec<Option<PatId>>> = rows
            .iter()
            .filter(|row| is_wild(checker, arena, row[0]))
            .map(|row| row[1..].to_vec())
            .collect();
        return find_missing_inside(checker, arena, &defaults, rest_types, budget)
            .into_iter()
            .map(|example| {
                let mut combined = Vec::with_capacity(1 + example.len());
                combined.push("_".to_owned());
                combined.extend(example);
                combined
            })
            .collect();
    }

    let mut out = Vec::new();
    let count_usize = usize::try_from(count).unwrap_or(0);
    for constructor_index in 0..count_usize {
        let argument_types = list_constructor_types(checker, ty, constructor_index);
        let argument_count = argument_types.len();
        let mut specialized = Vec::new();
        for row in rows {
            if let Some(patterns) = specialize(
                checker,
                arena,
                row[0],
                ty,
                constructor_index,
                argument_count,
            ) {
                specialized.push(join_items(&patterns, &row[1..]));
            }
        }
        let sub_types = join_items(&argument_types, rest_types);
        for example in find_missing_inside(checker, arena, &specialized, &sub_types, budget) {
            let head =
                describe_constructor(checker, ty, constructor_index, &example[..argument_count]);
            let mut combined = Vec::with_capacity(1 + example.len() - argument_count);
            combined.push(head);
            combined.extend_from_slice(&example[argument_count..]);
            out.push(combined);
        }
    }
    out
}

fn find_missing_lengths(
    checker: &Checker,
    arena: &AstArena,
    rows: &[Vec<Option<PatId>>],
    ty: &Type,
    rest_types: &[Type],
    budget: &mut CaseBudget,
) -> Vec<Vec<String>> {
    let heads: Vec<Option<PatId>> = rows.iter().map(|row| row[0]).collect();
    let limit = find_length_limit(arena, &heads);
    let mut out = Vec::new();
    for constructor_index in 0..count_length_constructors(ty, limit) {
        let element_types = list_length_types(ty, constructor_index, limit);
        let columns = element_types.len();
        let mut specialized = Vec::new();
        for row in rows {
            if let Some(patterns) =
                specialize(checker, arena, row[0], ty, constructor_index, columns)
            {
                specialized.push(join_items(&patterns, &row[1..]));
            }
        }
        let sub_types = join_items(&element_types, rest_types);
        for example in find_missing_inside(checker, arena, &specialized, &sub_types, budget) {
            let head = describe_length(ty, constructor_index, limit, &example[..columns]);
            let mut combined = Vec::with_capacity(1 + example.len() - columns);
            combined.push(head);
            combined.extend_from_slice(&example[columns..]);
            out.push(combined);
        }
    }
    out
}

fn is_length_useful(
    checker: &Checker,
    arena: &AstArena,
    rows: &[Vec<Option<PatId>>],
    vector: &[Option<PatId>],
    ty: &Type,
    rest_types: &[Type],
    budget: &mut CaseBudget,
) -> bool {
    let mut heads = Vec::with_capacity(1 + rows.len());
    heads.push(vector[0]);
    for row in rows {
        heads.push(row[0]);
    }
    let limit = find_length_limit(arena, &heads);
    let rest_vector = &vector[1..];
    for constructor_index in 0..count_length_constructors(ty, limit) {
        let element_types = list_length_types(ty, constructor_index, limit);
        let columns = element_types.len();
        if let Some(head) = specialize(checker, arena, vector[0], ty, constructor_index, columns) {
            let mut specialized_rows = Vec::new();
            for row in rows {
                if let Some(patterns) =
                    specialize(checker, arena, row[0], ty, constructor_index, columns)
                {
                    specialized_rows.push(join_items(&patterns, &row[1..]));
                }
            }
            if is_useful_inside(
                checker,
                arena,
                &specialized_rows,
                &join_items(&head, rest_vector),
                &join_items(&element_types, rest_types),
                budget,
            ) {
                return true;
            }
        }
    }
    false
}

fn find_pattern_constructor(checker: &Checker, arena: &AstArena, pattern: Option<PatId>) -> i32 {
    if is_wild(checker, arena, pattern) {
        return -1;
    }
    let Some(pat_id) = pattern else {
        return -1;
    };
    match &arena[pat_id] {
        Pattern::PatName { id, .. } | Pattern::PatCtor { id, .. } => {
            if let BodyRef::Constructor(_, variant_index) = get_ref(checker, *id) {
                return *variant_index;
            }
            -1
        }
        Pattern::PatStruct { .. } | Pattern::PatTuple { .. } => 0,
        Pattern::PatLit { literal, .. } => {
            if let Expr::BoolLit { value, .. } = &arena[*literal] {
                return i32::from(*value);
            }
            -1
        }
        _ => -1,
    }
}

fn covers_every_constructor(
    checker: &Checker,
    arena: &AstArena,
    rows: &[Vec<Option<PatId>>],
    count: i32,
) -> bool {
    let count_usize = usize::try_from(count).unwrap_or(0);
    let mut seen = vec![false; count_usize];
    for row in rows {
        let index = find_pattern_constructor(checker, arena, row[0]);
        if let Ok(slot) = usize::try_from(index)
            && slot < seen.len()
        {
            seen[slot] = true;
        }
    }
    seen.into_iter().all(|found| found)
}

fn describe_literal(arena: &AstArena, literal: ExprId) -> String {
    match &arena[literal] {
        Expr::IntLit { text, .. } => format!("i{text}"),
        Expr::FloatLit { text, .. } => format!("f{text}"),
        Expr::StringLit { value, .. } => format!("s{value}"),
        Expr::CharLit { value, .. } => format!("c{value}"),
        Expr::UnaryExpr { operand, .. } => format!("-{}", describe_literal(arena, *operand)),
        _ => String::new(),
    }
}

struct FlatPattern {
    tokens: Vec<String>,
    ends: Vec<usize>,
    types: Vec<Type>,
    has_wildcard: bool,
    is_flat: bool,
}

fn push_token(flat: &mut FlatPattern, token: String, ty: Type) {
    flat.tokens.push(token);
    flat.types.push(ty);
    flat.ends.push(flat.tokens.len());
}

fn describe_key(arena: &AstArena, literal: ExprId) -> String {
    if let Expr::BoolLit { value, .. } = &arena[literal] {
        return if *value {
            "b1".to_owned()
        } else {
            "b0".to_owned()
        };
    }
    describe_literal(arena, literal)
}

fn get_field_type(checker: &Checker, ty: &Type, index: usize, count: usize) -> Type {
    if let Type::TStruct(struct_index) = ty {
        let fields = &checker.structs[*struct_index].fields;
        if fields.len() == count {
            return fields[index].ty.clone();
        }
    }
    Type::TVoid
}

fn flatten_pattern(
    checker: &Checker,
    arena: &AstArena,
    pattern: Option<PatId>,
    ty: &Type,
    flat: &mut FlatPattern,
) {
    if !flat.is_flat {
        return;
    }
    let start = flat.tokens.len();
    push_token(flat, "_".to_owned(), ty.clone());
    if is_wild(checker, arena, pattern) {
        flat.has_wildcard = true;
    } else if let Some(pat_id) = pattern {
        match &arena[pat_id] {
            Pattern::PatLit { literal, .. } => {
                let key = describe_key(arena, *literal);
                flat.is_flat = !key.is_empty();
                flat.tokens[start] = key;
            }
            Pattern::PatName { id, .. } => {
                if let BodyRef::Constructor(enum_index, variant_index) = get_ref(checker, *id)
                    && let Ok(variant_slot) = usize::try_from(*variant_index)
                {
                    flat.tokens[start] = format!("C{variant_index}");
                    flat.is_flat = checker.enums[*enum_index].variants[variant_slot]
                        .fields
                        .is_empty();
                } else {
                    flat.is_flat = false;
                }
            }
            Pattern::PatCtor { id, data, .. } => {
                if let BodyRef::Constructor(enum_index, variant_index) = get_ref(checker, *id)
                    && let Ok(variant_slot) = usize::try_from(*variant_index)
                {
                    let fields = &checker.enums[*enum_index].variants[variant_slot].fields;
                    flat.tokens[start] = format!("C{variant_index}");
                    if data.bare {
                        flat.is_flat = fields.is_empty();
                    } else if data.arguments.len() != fields.len() {
                        flat.is_flat = false;
                    } else {
                        for (index, field) in fields.iter().enumerate() {
                            flatten_pattern(
                                checker,
                                arena,
                                Some(data.arguments[index]),
                                &field.ty,
                                flat,
                            );
                        }
                    }
                } else {
                    flat.is_flat = false;
                }
            }
            Pattern::PatTuple { arguments, .. } => {
                let count = arguments.len();
                flat.tokens[start] = format!("S{count}");
                for (index, &argument) in arguments.iter().enumerate() {
                    let field_type = get_field_type(checker, ty, index, count);
                    flatten_pattern(checker, arena, Some(argument), &field_type, flat);
                }
            }
            Pattern::PatStruct { fields, .. } => {
                if let Type::TStruct(struct_index) = ty {
                    let struct_fields = &checker.structs[*struct_index].fields;
                    flat.tokens[start] = format!("S{}", struct_fields.len());
                    for struct_field in struct_fields {
                        let found = fields
                            .iter()
                            .rev()
                            .find(|field_pattern| field_pattern.name == struct_field.name)
                            .map(|field_pattern| field_pattern.pattern);
                        flatten_pattern(checker, arena, found, &struct_field.ty, flat);
                    }
                } else {
                    flat.is_flat = false;
                }
            }
            _ => {
                flat.is_flat = false;
            }
        }
    }
    flat.ends[start] = flat.tokens.len();
}

fn create_flat_pattern(
    checker: &Checker,
    arena: &AstArena,
    pat_id: PatId,
    ty: &Type,
) -> FlatPattern {
    let mut flat = FlatPattern {
        tokens: Vec::new(),
        ends: Vec::new(),
        types: Vec::new(),
        has_wildcard: false,
        is_flat: true,
    };
    flatten_pattern(checker, arena, Some(pat_id), ty, &mut flat);
    flat
}

/// Trie of earlier flattened match arms for fast redundancy detection
#[derive(Clone, Debug)]
pub struct ArmTrie {
    edges: Map<usize, usize>,
    wild_tails: Map<usize, bool>,
    token_ids: Map<String, usize>,
    token_count: usize,
    node_count: usize,
    /// Whether the trie still covers every earlier arm without exceeding size limits
    pub is_complete: bool,
}

/// Creates an empty [`ArmTrie`] seeded with wildcard and end sentinel token IDs
#[must_use]
pub fn create_arm_trie() -> ArmTrie {
    let mut token_ids = Map::default();
    token_ids.insert("_".to_owned(), WILDCARD_ID);
    token_ids.insert("$".to_owned(), END_ID);
    ArmTrie {
        edges: Map::default(),
        wild_tails: Map::default(),
        token_ids,
        token_count: 2,
        node_count: 1,
        is_complete: true,
    }
}

fn intern_token(trie: &mut ArmTrie, token: &str) -> usize {
    if let Some(&id) = trie.token_ids.get(token) {
        return id;
    }
    let id = trie.token_count;
    trie.token_count += 1;
    trie.token_ids.insert(token.to_owned(), id);
    id
}

fn add_edge(trie: &mut ArmTrie, node: usize, token_id: usize) -> usize {
    let key = node * EDGE_STRIDE + token_id;
    if let Some(&child) = trie.edges.get(&key) {
        return child;
    }
    let child = trie.node_count;
    trie.node_count += 1;
    trie.edges.insert(key, child);
    child
}

/// Inserts a flattened match arm pattern into `trie` while it remains complete
pub fn note_arm(checker: &Checker, arena: &AstArena, trie: &mut ArmTrie, pat_id: PatId, ty: &Type) {
    if !trie.is_complete {
        return;
    }
    if let Pattern::PatOr { alternatives, .. } = &arena[pat_id] {
        for &alternative in alternatives {
            note_arm(checker, arena, trie, alternative, ty);
        }
        return;
    }
    let flat = create_flat_pattern(checker, arena, pat_id, ty);
    if !flat.is_flat {
        trie.is_complete = false;
        return;
    }
    let mut tail_start = flat.tokens.len();
    while tail_start > 0 && flat.tokens[tail_start - 1] == "_" {
        tail_start -= 1;
    }
    let mut node = 0;
    for (index, token) in flat.tokens.iter().enumerate() {
        if index >= tail_start {
            trie.wild_tails.insert(node, true);
        }
        let token_id = intern_token(trie, token);
        node = add_edge(trie, node, token_id);
    }
    trie.wild_tails.insert(node, true);
    add_edge(trie, node, END_ID);
}

#[derive(Clone, Copy)]
struct TrieWalk {
    node: usize,
    resume: usize,
}

fn find_token_id(trie: &ArmTrie, token: &str) -> Option<usize> {
    trie.token_ids.get(token).copied()
}

fn find_edge(trie: &ArmTrie, node: usize, token_id: Option<usize>) -> Option<usize> {
    let token_id = token_id?;
    trie.edges.get(&(node * EDGE_STRIDE + token_id)).copied()
}

fn describe_constructor_token(checker: &Checker, ty: &Type, constructor_index: usize) -> String {
    match ty {
        Type::TEnum(_) => format!("C{constructor_index}"),
        Type::TBool => format!("b{constructor_index}"),
        Type::TStruct(struct_index) => format!("S{}", checker.structs[*struct_index].fields.len()),
        _ => String::new(),
    }
}

fn expand_wildcard(
    checker: &Checker,
    flat: &FlatPattern,
    position: usize,
    constructor_index: usize,
) -> FlatPattern {
    let ty = &flat.types[position];
    let argument_types = list_constructor_types(checker, ty, constructor_index);
    let argument_count = argument_types.len();
    let mut expanded = FlatPattern {
        tokens: Vec::new(),
        ends: Vec::new(),
        types: Vec::new(),
        has_wildcard: true,
        is_flat: true,
    };
    for index in 0..flat.tokens.len() {
        if index == position {
            push_token(
                &mut expanded,
                describe_constructor_token(checker, ty, constructor_index),
                ty.clone(),
            );
            expanded.ends[index] = position + 1 + argument_count;
            for argument_type in &argument_types {
                push_token(&mut expanded, "_".to_owned(), argument_type.clone());
            }
        } else {
            push_token(
                &mut expanded,
                flat.tokens[index].clone(),
                flat.types[index].clone(),
            );
            let last = expanded.tokens.len() - 1;
            expanded.ends[last] = if flat.ends[index] > position {
                flat.ends[index] + argument_count
            } else {
                flat.ends[index]
            };
        }
    }
    expanded
}

fn is_covered(
    checker: &Checker,
    trie: &ArmTrie,
    flat: &FlatPattern,
    start_walks: &[TrieWalk],
    start_position: usize,
    budget: &mut CaseBudget,
) -> bool {
    let mut walks = start_walks.to_vec();
    let mut position = start_position;
    let count = flat.tokens.len();
    while position < count {
        if walks.is_empty() || budget.exhausted || !spend_work(budget, walks.len(), 1) {
            return false;
        }
        let token = &flat.tokens[position];
        let token_id = find_token_id(trie, token);
        let mut constructor_ids = Vec::new();
        if token == "_" {
            let ty = &flat.types[position];
            let ctor_count = usize::try_from(count_constructors(checker, ty)).unwrap_or(0);
            for constructor_index in 0..ctor_count {
                constructor_ids.push(find_token_id(
                    trie,
                    &describe_constructor_token(checker, ty, constructor_index),
                ));
            }
        }
        let mut present = vec![false; constructor_ids.len()];
        let mut any_present = false;
        let mut next = Vec::new();
        for &walk in &walks {
            if walk.resume != position {
                next.push(walk);
                continue;
            }
            if trie.wild_tails.contains_key(&walk.node) {
                return true;
            }
            if let Some(wildcard_child) = find_edge(trie, walk.node, Some(WILDCARD_ID)) {
                next.push(TrieWalk {
                    node: wildcard_child,
                    resume: flat.ends[position],
                });
            }
            if token == "_" {
                for (constructor_index, &constructor_id) in constructor_ids.iter().enumerate() {
                    if find_edge(trie, walk.node, constructor_id).is_some() {
                        present[constructor_index] = true;
                        any_present = true;
                    }
                }
            } else if let Some(child) = find_edge(trie, walk.node, token_id) {
                next.push(TrieWalk {
                    node: child,
                    resume: position + 1,
                });
            }
        }
        if any_present {
            let mut missing_count = 0;
            for (constructor_index, &is_present) in present.iter().enumerate() {
                if !is_present {
                    missing_count += 1;
                    continue;
                }
                let argument_count =
                    list_constructor_types(checker, &flat.types[position], constructor_index).len();
                let mut expanded_walks = Vec::new();
                for &walk in &walks {
                    if walk.resume != position {
                        expanded_walks.push(TrieWalk {
                            node: walk.node,
                            resume: walk.resume + argument_count,
                        });
                        continue;
                    }
                    if let Some(wildcard_child) = find_edge(trie, walk.node, Some(WILDCARD_ID)) {
                        expanded_walks.push(TrieWalk {
                            node: wildcard_child,
                            resume: position + 1 + argument_count,
                        });
                    }
                    if let Some(child) =
                        find_edge(trie, walk.node, constructor_ids[constructor_index])
                    {
                        expanded_walks.push(TrieWalk {
                            node: child,
                            resume: position + 1,
                        });
                    }
                }
                let expanded = expand_wildcard(checker, flat, position, constructor_index);
                if !is_covered(
                    checker,
                    trie,
                    &expanded,
                    &expanded_walks,
                    position + 1,
                    budget,
                ) {
                    return false;
                }
            }
            if missing_count == 0 {
                return true;
            }
        }
        walks = next;
        position += 1;
    }
    walks
        .iter()
        .any(|walk| find_edge(trie, walk.node, Some(END_ID)).is_some())
}

/// Returns whether `pat_id` matches any value not covered by earlier arms
#[expect(
    clippy::too_many_arguments,
    reason = "matches match arm usefulness signature"
)]
pub fn is_useful_arm(
    checker: &Checker,
    arena: &AstArena,
    trie: &ArmTrie,
    rows: &[Vec<Option<PatId>>],
    extra_rows: &[Vec<Option<PatId>>],
    pat_id: PatId,
    ty: &Type,
    budget: &mut CaseBudget,
) -> bool {
    if budget.exhausted {
        return true;
    }
    if trie.is_complete {
        let flat = create_flat_pattern(checker, arena, pat_id, ty);
        if flat.is_flat {
            return !is_covered(
                checker,
                trie,
                &flat,
                &[TrieWalk { node: 0, resume: 0 }],
                0,
                budget,
            );
        }
    }
    let head = [Some(pat_id)];
    if extra_rows.is_empty() {
        is_useful(
            checker,
            arena,
            rows,
            &head,
            std::slice::from_ref(ty),
            budget,
        )
    } else {
        let combined = join_items(rows, extra_rows);
        is_useful(
            checker,
            arena,
            &combined,
            &head,
            std::slice::from_ref(ty),
            budget,
        )
    }
}

/// Runs Maranget usefulness checking for `vector` against earlier pattern `rows`
pub fn is_useful(
    checker: &Checker,
    arena: &AstArena,
    rows: &[Vec<Option<PatId>>],
    vector: &[Option<PatId>],
    types: &[Type],
    budget: &mut CaseBudget,
) -> bool {
    if budget.exhausted {
        return true;
    }
    if types.is_empty() {
        return rows.is_empty();
    }
    if let Some(head_id) = vector[0]
        && let Pattern::PatOr { alternatives, .. } = &arena[head_id]
    {
        let rest = &vector[1..];
        for &alternative in alternatives {
            let mut next_vector = Vec::with_capacity(1 + rest.len());
            next_vector.push(Some(alternative));
            next_vector.extend_from_slice(rest);
            if is_useful_inside(checker, arena, rows, &next_vector, types, budget) {
                return true;
            }
        }
        return false;
    }
    let expanded_rows = expand_alternative_heads(arena, rows);
    let ty = &types[0];
    let count = count_constructors(checker, ty);
    let rest_vector = &vector[1..];
    let rest_types = &types[1..];
    if is_length_column(ty) && !are_all_wild(checker, arena, &expanded_rows, vector[0]) {
        return is_length_useful(
            checker,
            arena,
            &expanded_rows,
            vector,
            ty,
            rest_types,
            budget,
        );
    }
    if count < 0
        && let Some(head_id) = vector[0]
        && let Pattern::PatLit { literal, .. } = &arena[head_id]
    {
        let key = describe_literal(arena, *literal);
        let mut matching = Vec::new();
        for row in &expanded_rows {
            if is_wild(checker, arena, row[0]) {
                matching.push(row[1..].to_vec());
            } else if let Some(row_id) = row[0]
                && let Pattern::PatLit {
                    literal: row_literal,
                    ..
                } = &arena[row_id]
                && !key.is_empty()
                && describe_literal(arena, *row_literal) == key
            {
                matching.push(row[1..].to_vec());
            }
        }
        return is_useful_inside(checker, arena, &matching, rest_vector, rest_types, budget);
    }
    let selected = find_pattern_constructor(checker, arena, vector[0]);
    let wild_vector = selected < 0 && is_wild(checker, arena, vector[0]);
    if count < 0
        || (selected < 0 && !wild_vector)
        || (wild_vector && !covers_every_constructor(checker, arena, &expanded_rows, count))
    {
        let defaults: Vec<Vec<Option<PatId>>> = expanded_rows
            .iter()
            .filter(|row| is_wild(checker, arena, row[0]))
            .map(|row| row[1..].to_vec())
            .collect();
        return is_useful_inside(checker, arena, &defaults, rest_vector, rest_types, budget);
    }
    let count_usize = usize::try_from(count).unwrap_or(0);
    for constructor_index in 0..count_usize {
        if selected >= 0 && selected != i32::try_from(constructor_index).unwrap_or(-1) {
            continue;
        }
        let argument_types = list_constructor_types(checker, ty, constructor_index);
        let argument_count = argument_types.len();
        let mut specialized_rows = Vec::new();
        for row in &expanded_rows {
            if let Some(patterns) = specialize(
                checker,
                arena,
                row[0],
                ty,
                constructor_index,
                argument_count,
            ) {
                specialized_rows.push(join_items(&patterns, &row[1..]));
            }
        }
        let head = find_specialized_head(
            checker,
            arena,
            vector[0],
            ty,
            selected,
            constructor_index,
            argument_count,
        );
        if is_useful_inside(
            checker,
            arena,
            &specialized_rows,
            &join_items(&head, rest_vector),
            &join_items(&argument_types, rest_types),
            budget,
        ) {
            return true;
        }
    }
    false
}

fn are_all_wild(
    checker: &Checker,
    arena: &AstArena,
    rows: &[Vec<Option<PatId>>],
    head: Option<PatId>,
) -> bool {
    is_wild(checker, arena, head) && rows.iter().all(|row| is_wild(checker, arena, row[0]))
}

fn describe_constructor(
    checker: &Checker,
    ty: &Type,
    constructor_index: usize,
    arguments: &[String],
) -> String {
    let all_wild = arguments.iter().all(|argument| argument == "_");
    match ty {
        Type::TEnum(index) => {
            let variant = &checker.enums[*index].variants[constructor_index];
            if variant.fields.is_empty() {
                variant.name.to_string()
            } else {
                format!("{}({})", variant.name, arguments.join(", "))
            }
        }
        Type::TStruct(index) => {
            if all_wild {
                return "_".to_owned();
            }
            let info = &checker.structs[*index];
            if info.tuple {
                return format!("#[{}]", arguments.join(", "));
            }
            let parts: Vec<String> = arguments
                .iter()
                .enumerate()
                .filter(|(_, argument)| argument.as_str() != "_")
                .map(|(position, argument)| format!("{}: {argument}", info.fields[position].name))
                .collect();
            format!("{{ {} }}", parts.join(", "))
        }
        Type::TBool => {
            if constructor_index == 1 {
                "true".to_owned()
            } else {
                "false".to_owned()
            }
        }
        _ => "_".to_owned(),
    }
}
