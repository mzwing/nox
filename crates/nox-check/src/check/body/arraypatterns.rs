//! Array pattern shape checks and usefulness-matrix length columns (`check/arraypatterns.nra`)

use nox_syntax::arena::{AstArena, PatId};
use nox_syntax::ast::{Pattern, Pos};

pub use crate::check::check::find_array_pattern;
use crate::check::check::{Checker, get_node_type, report_error, type_string};
use crate::types::{Type, find_fixed_length};

const NOT_FIXED: i64 = -2;

/// Checks an array pattern against `value_type` and returns the element type when valid
pub fn resolve_array_shape(
    checker: &mut Checker,
    arena: &AstArena,
    pos: Pos,
    element_count: usize,
    rest: Option<PatId>,
    value_type: &Type,
) -> Option<Type> {
    match value_type {
        Type::TArray(element) => Some((**element).clone()),
        Type::TFixedArray(pair) => {
            if let Some(rest_id) = rest
                && let Pattern::PatName { pos: rest_pos, .. } = &arena[rest_id]
            {
                let shown = type_string(checker, value_type);
                report_error(
                    checker,
                    *rest_pos,
                    "E0724",
                    &format!(
                        "the rest of a {shown} pattern cannot have a name, since its length would be N minus the elements before it; write `..._` and index the array"
                    ),
                );
                return None;
            }
            let length = find_fixed_length(value_type);
            let has_rest = rest.is_some();
            if length >= 0
                && !is_instance_body(checker)
                && !is_length_possible(length, element_count, has_rest)
            {
                report_length_mismatch(checker, pos, value_type, element_count, has_rest);
                return None;
            }
            Some(pair.0.clone())
        }
        Type::TVoid => None,
        _ => {
            let found = type_string(checker, value_type);
            report_error(
                checker,
                pos,
                "E0726",
                &format!("an array pattern needs an Array or FixedArray value, found {found}"),
            );
            None
        }
    }
}

/// Returns whether the current body is a monomorphized generic instance
#[must_use]
pub fn is_instance_body(checker: &Checker) -> bool {
    checker
        .bodies
        .get(checker.body)
        .is_some_and(|body| !body.type_arguments.is_empty())
}

fn is_length_possible(length: i64, element_count: usize, has_rest: bool) -> bool {
    let count = i64::try_from(element_count).unwrap_or(i64::MAX);
    if has_rest {
        count <= length
    } else {
        count == length
    }
}

fn describe_matched_lengths(element_count: usize, has_rest: bool) -> String {
    if has_rest {
        format!("{element_count} or more")
    } else {
        format!("exactly {element_count}")
    }
}

fn report_length_mismatch(
    checker: &mut Checker,
    pos: Pos,
    value_type: &Type,
    element_count: usize,
    has_rest: bool,
) {
    let shown = type_string(checker, value_type);
    let length = find_fixed_length(value_type);
    let matched = describe_matched_lengths(element_count, has_rest);
    report_error(
        checker,
        pos,
        "E0723",
        &format!("{shown} holds {length} elements, but this pattern matches {matched}"),
    );
}

/// Returns whether an array pattern always matches its scrutinee's length
#[must_use]
pub fn is_array_shape_irrefutable(
    checker: &Checker,
    node_id: i32,
    element_count: usize,
    has_rest: bool,
) -> bool {
    if let Some(value_type) = get_node_type(checker, node_id)
        && matches!(value_type, Type::TFixedArray(_))
    {
        let length = find_fixed_length(value_type);
        if length >= 0 {
            return is_length_possible(length, element_count, has_rest);
        }
    }
    has_rest && element_count == 0
}

/// Recursively checks nested array patterns against known `FixedArray` lengths
pub fn check_destructure_lengths(checker: &mut Checker, arena: &AstArena, pat_id: PatId) -> bool {
    let mut found = false;
    match &arena[pat_id] {
        Pattern::PatArray {
            id,
            pos,
            elements,
            rest,
        } => {
            found = check_fixed_length(checker, *id, *pos, elements.len(), rest.is_some());
            for &element in elements {
                if check_destructure_lengths(checker, arena, element) {
                    found = true;
                }
            }
        }
        Pattern::PatCtor { data, .. } => {
            for &argument in &data.arguments {
                if check_destructure_lengths(checker, arena, argument) {
                    found = true;
                }
            }
        }
        Pattern::PatTuple { arguments, .. } => {
            for &argument in arguments {
                if check_destructure_lengths(checker, arena, argument) {
                    found = true;
                }
            }
        }
        Pattern::PatStruct { fields, .. } => {
            for field in fields {
                if check_destructure_lengths(checker, arena, field.pattern) {
                    found = true;
                }
            }
        }
        _ => {}
    }
    found
}

fn check_fixed_length(
    checker: &mut Checker,
    node_id: i32,
    pos: Pos,
    element_count: usize,
    has_rest: bool,
) -> bool {
    let length = find_pattern_length(checker, node_id);
    if length == NOT_FIXED {
        return false;
    }
    if length >= 0 {
        return !is_length_possible(length, element_count, has_rest);
    }
    if has_rest && element_count == 0 {
        return false;
    }
    let shown = describe_pattern_type(checker, node_id);
    report_error(
        checker,
        pos,
        "E0723",
        &format!(
            "the length of {shown} is a constant parameter, so only `[..._]` matches every value; use match or `is` to test the length"
        ),
    );
    true
}

fn find_pattern_length(checker: &Checker, node_id: i32) -> i64 {
    if let Some(value_type) = get_node_type(checker, node_id)
        && matches!(value_type, Type::TFixedArray(_))
    {
        return find_fixed_length(value_type);
    }
    NOT_FIXED
}

fn describe_pattern_type(checker: &Checker, node_id: i32) -> String {
    get_node_type(checker, node_id).map_or_else(String::new, |ty| type_string(checker, ty))
}

/// Returns whether `ty` is an `Array` or `FixedArray` column in match usefulness checking
#[must_use]
pub fn is_length_column(ty: &Type) -> bool {
    matches!(ty, Type::TArray(_)) || find_fixed_length(ty) >= 0
}

/// Returns the largest explicit element count among array patterns in `heads`
#[must_use]
pub fn find_length_limit(arena: &AstArena, heads: &[Option<PatId>]) -> usize {
    heads
        .iter()
        .filter_map(|&head| match &arena[head?] {
            Pattern::PatArray { elements, .. } => Some(elements.len()),
            _ => None,
        })
        .max()
        .unwrap_or(0)
}

/// Returns how many length constructors must be explored for `ty` given `limit`
#[must_use]
pub fn count_length_constructors(ty: &Type, limit: usize) -> usize {
    if find_fixed_length(ty) >= 0 {
        1
    } else {
        limit + 2
    }
}

/// Returns the expanded element column types for one array-length constructor
#[must_use]
pub fn list_length_types(ty: &Type, constructor_index: usize, limit: usize) -> Vec<Type> {
    let (columns, element) = match ty {
        Type::TFixedArray(pair) => (
            usize::try_from(find_fixed_length(ty)).unwrap_or(0),
            pair.0.clone(),
        ),
        Type::TArray(array_element) => {
            let columns = if constructor_index > limit {
                limit + 1
            } else {
                constructor_index
            };
            (columns, (**array_element).clone())
        }
        _ => (constructor_index, Type::TVoid),
    };
    vec![element; columns]
}

/// Specializes an array pattern row to `columns` element slots, or `None` when incompatible
#[must_use]
pub fn specialize_array(
    elements: &[PatId],
    rest: Option<PatId>,
    columns: usize,
) -> Option<Vec<Option<PatId>>> {
    let count = elements.len();
    if count > columns || (rest.is_none() && count != columns) {
        return None;
    }
    let mut out: Vec<Option<PatId>> = elements.iter().copied().map(Some).collect();
    out.resize(columns, None);
    Some(out)
}

/// Formats an array witness pattern for exhaustiveness diagnostics
#[must_use]
pub fn describe_length(
    ty: &Type,
    constructor_index: usize,
    limit: usize,
    arguments: &[String],
) -> String {
    if matches!(ty, Type::TArray(_)) && constructor_index > limit {
        if arguments.is_empty() {
            return "[..._]".to_owned();
        }
        return format!("[{}, ..._]", arguments.join(", "));
    }
    format!("[{}]", arguments.join(", "))
}
