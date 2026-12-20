//! Integer divisors, shift counts, and value-range facts (`check/operands.nra`)

use nox_syntax::arena::{AstArena, ExprId, StmtId};
use nox_syntax::ast::{Block, Expr, NodeId, Stmt, collect_chain, find_chain_child};

use crate::check::check::{
    BodyRef, Checker, bind_name, end_narrowing, fact_key, find_local, find_relation_count,
    get_expression_pos, get_local, get_ref, is_captured_by_arrow, relation_count_key, relation_key,
    relation_partner_key, report_error,
};
use crate::check::constgenerics::{
    describe_constant_operand, find_constant_value, is_open_constant,
};
use crate::types::{Type, find_lane_size, is_integer, is_unsigned_integer};

pub(crate) const UNBOUNDED_LOW: i64 = -9_223_372_036_854_775_807;
pub(crate) const UNBOUNDED_HIGH: i64 = 9_223_372_036_854_775_807;
const MAXIMUM_CONSTANT_DEPTH: i32 = 8;

pub(crate) const RELATION_LESS: i32 = 1;
pub(crate) const RELATION_EQUAL: i32 = 2;
pub(crate) const RELATION_GREATER: i32 = 4;
pub(crate) const RELATION_ANY: i32 = 7;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Fact {
    pub low: i64,
    pub high: i64,
    pub nonzero: bool,
}

#[must_use]
pub(crate) fn split_int_literal(text: &str) -> (u32, String) {
    let mut base = 10;
    let mut digits = text;
    if let Some(rest) = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
        base = 16;
        digits = rest;
    } else if let Some(rest) = text.strip_prefix("0b").or_else(|| text.strip_prefix("0B")) {
        base = 2;
        digits = rest;
    } else if let Some(rest) = text.strip_prefix("0o").or_else(|| text.strip_prefix("0O")) {
        base = 8;
        digits = rest;
    } else if text.starts_with('0') && text.len() >= 2 {
        base = 8;
        digits = &text[1..];
    }
    (base, digits.replace('_', ""))
}

#[must_use]
pub(crate) fn parse_literal(text: &str) -> Option<i64> {
    let (base, digits) = split_int_literal(text);
    if digits.is_empty() {
        return Some(0);
    }
    if let Ok(value) = i64::from_str_radix(&digits, base) {
        return Some(value);
    }
    // A u64 literal from 2^63 up wraps into signed i64 bit pattern
    if digits.len() >= 2
        && let Ok(rest) = i64::from_str_radix(&digits[..digits.len() - 1], base)
        && let Ok(last) = i64::from_str_radix(&digits[digits.len() - 1..], base)
    {
        return Some(rest.wrapping_mul(i64::from(base)).wrapping_add(last));
    }
    None
}

fn find_constant(checker: &Checker, arena: &AstArena, expr_id: ExprId, depth: i32) -> Option<i64> {
    if depth > MAXIMUM_CONSTANT_DEPTH {
        return None;
    }
    match &arena[expr_id] {
        Expr::IntLit { text, .. } => parse_literal(text),
        Expr::UnaryExpr {
            operator, operand, ..
        } => {
            if operator == "-" {
                find_constant(checker, arena, *operand, depth + 1).map(i64::wrapping_neg)
            } else {
                None
            }
        }
        Expr::BinaryExpr {
            operator,
            left,
            right,
            ..
        } => combine_constants(checker, arena, operator, *left, *right, depth),
        Expr::Ident { id, .. } | Expr::FieldExpr { id, .. } => {
            find_named_constant(checker, *id, depth)
        }
        _ => None,
    }
}

fn find_named_constant(checker: &Checker, node_id: NodeId, depth: i32) -> Option<i64> {
    if let Some(value) = find_constant_value(checker, node_id) {
        return Some(value);
    }
    if let BodyRef::Const(index) = get_ref(checker, node_id) {
        let info = &checker.consts[*index];
        return find_constant(
            checker,
            &checker.scopes[info.scope].arena,
            info.declaration.value,
            depth + 1,
        );
    }
    None
}

fn combine_constants(
    checker: &Checker,
    arena: &AstArena,
    operator: &str,
    left: ExprId,
    right: ExprId,
    depth: i32,
) -> Option<i64> {
    let left_value = find_constant(checker, arena, left, depth + 1)?;
    let right_value = find_constant(checker, arena, right, depth + 1)?;
    match operator {
        "+" => Some(left_value.wrapping_add(right_value)),
        "-" => Some(left_value.wrapping_sub(right_value)),
        "*" => Some(left_value.wrapping_mul(right_value)),
        "<<" if (0..63).contains(&right_value) => u32::try_from(right_value)
            .ok()
            .map(|shift| left_value.wrapping_shl(shift)),
        _ => None,
    }
}

#[must_use]
pub(crate) fn wrap_constant(value: i64, ty: &Type) -> i64 {
    let width = find_bit_width(ty);
    if !(1..64).contains(&width) {
        return value;
    }
    let modulus = 1_i64 << width;
    let mut reduced = value & (modulus - 1);
    if !is_unsigned_integer(ty) && reduced >= modulus / 2 {
        reduced -= modulus;
    }
    reduced
}

#[must_use]
pub(crate) fn find_typed_constant(
    checker: &Checker,
    arena: &AstArena,
    expression: ExprId,
    ty: &Type,
) -> Option<i64> {
    find_constant(checker, arena, expression, 0).map(|value| wrap_constant(value, ty))
}

#[must_use]
pub(crate) fn find_fact_local(checker: &Checker, arena: &AstArena, expression: ExprId) -> i32 {
    if let Expr::Ident { id, .. } = &arena[expression]
        && let BodyRef::Local(index) = get_ref(checker, *id)
        && is_integer(&get_local(checker, *index).local_type)
    {
        return *index;
    }
    -1
}

fn read_fact(checker: &Checker, local: i32) -> Fact {
    let key = fact_key(local);
    if checker.local_names.get(key.as_str()).copied() == Some(1) {
        let low = checker
            .local_names
            .get(format!("{key}|low").as_str())
            .copied()
            .unwrap_or(UNBOUNDED_LOW);
        let high = checker
            .local_names
            .get(format!("{key}|high").as_str())
            .copied()
            .unwrap_or(UNBOUNDED_HIGH);
        let nonzero = checker
            .local_names
            .get(format!("{key}|nonzero").as_str())
            .copied()
            == Some(1);
        return Fact { low, high, nonzero };
    }
    create_unknown_fact()
}

fn write_fact(checker: &mut Checker, local: i32, fact: Fact) {
    let key = fact_key(local);
    let nonzero = i64::from(fact.nonzero);
    bind_name(checker, &format!("{key}|low"), fact.low);
    bind_name(checker, &format!("{key}|high"), fact.high);
    bind_name(checker, &format!("{key}|nonzero"), nonzero);
    bind_name(checker, &key, 1);
}

pub(crate) fn record_constant_local(
    checker: &mut Checker,
    local: i32,
    arena: &AstArena,
    value: ExprId,
) {
    let info = get_local(checker, local);
    if info.is_mutable || !is_integer(&info.local_type) {
        return;
    }
    let local_type = info.local_type.clone();
    if let Some(known) = find_typed_constant(checker, arena, value, &local_type) {
        if local_type == Type::TU64 && known < 0 {
            write_fact(
                checker,
                local,
                Fact {
                    low: UNBOUNDED_LOW,
                    high: UNBOUNDED_HIGH,
                    nonzero: true,
                },
            );
            return;
        }
        write_fact(
            checker,
            local,
            Fact {
                low: known,
                high: known,
                nonzero: known != 0,
            },
        );
    }
}

#[must_use]
pub(crate) fn flip_comparison(operator: &str) -> &str {
    match operator {
        "<" => ">",
        "<=" => ">=",
        ">" => "<",
        ">=" => "<=",
        _ => operator,
    }
}

#[must_use]
pub(crate) fn negate_comparison(operator: &str) -> &str {
    match operator {
        "<" => ">=",
        "<=" => ">",
        ">" => "<=",
        ">=" => "<",
        "==" => "!=",
        _ => "==",
    }
}

#[must_use]
pub(crate) fn is_comparison_operator(operator: &str) -> bool {
    matches!(operator, "<" | "<=" | ">" | ">=" | "==" | "!=")
}

pub(crate) fn narrow_by_condition(
    checker: &mut Checker,
    arena: &AstArena,
    condition: ExprId,
    holds: bool,
) {
    match &arena[condition] {
        Expr::UnaryExpr {
            operator, operand, ..
        } => {
            if operator == "!" {
                narrow_by_condition(checker, arena, *operand, !holds);
            }
        }
        Expr::BinaryExpr {
            operator,
            left,
            right,
            ..
        } => narrow_by_binary(checker, arena, operator, *left, *right, holds),
        _ => {}
    }
}

fn narrow_by_binary(
    checker: &mut Checker,
    arena: &AstArena,
    operator: &str,
    left: ExprId,
    right: ExprId,
    holds: bool,
) {
    let is_both = (operator == "&&" && holds) || (operator == "||" && !holds);
    let is_either = (operator == "||" && holds) || (operator == "&&" && !holds);
    if is_either {
        narrow_by_hull(checker, arena, operator, left, right, holds);
        return;
    }
    if is_both {
        let mut rights = Vec::new();
        let mut innermost = left;
        while let Expr::BinaryExpr {
            operator: inner_operator,
            left: inner_left,
            right: inner_right,
            ..
        } = &arena[innermost]
            && inner_operator == operator
        {
            rights.push(*inner_right);
            innermost = *inner_left;
        }
        narrow_by_condition(checker, arena, innermost, holds);
        for next in rights.into_iter().rev() {
            extend_narrowing(checker, arena, next, holds);
        }
        extend_narrowing(checker, arena, right, holds);
        return;
    }
    if !is_comparison_operator(operator) {
        return;
    }
    let left_local = find_fact_local(checker, arena, left);
    let right_local = find_fact_local(checker, arena, right);
    if left_local >= 0 && right_local >= 0 {
        let left_type = &get_local(checker, left_local).local_type;
        if left_local != right_local && *left_type == get_local(checker, right_local).local_type {
            let comparison = if holds {
                operator
            } else {
                negate_comparison(operator)
            };
            record_relation(
                checker,
                left_local,
                right_local,
                find_relation_set(comparison),
            );
        }
        return;
    }
    let (local, constant_side, mut comparison) = if left_local >= 0 {
        (left_local, right, operator)
    } else {
        (right_local, left, flip_comparison(operator))
    };
    if local < 0 {
        return;
    }
    let local_type = get_local(checker, local).local_type.clone();
    if let Some(bound) = find_typed_constant(checker, arena, constant_side, &local_type) {
        if !holds {
            comparison = negate_comparison(comparison);
        }
        refine_fact(checker, local, comparison, bound);
    }
}

pub(crate) fn extend_narrowing(
    checker: &mut Checker,
    arena: &AstArena,
    right: ExprId,
    holds: bool,
) {
    let mut assigned = Vec::new();
    collect_assigned_in_expr(arena, right, &mut assigned);
    for name in assigned {
        let local = find_local(checker, &name);
        end_narrowing(checker, local);
    }
    narrow_by_condition(checker, arena, right, holds);
}

fn narrow_by_hull(
    checker: &mut Checker,
    arena: &AstArena,
    operator: &str,
    left: ExprId,
    right: ExprId,
    holds: bool,
) {
    let mut sides = Vec::new();
    collect_chain_sides(arena, operator, left, &mut sides);
    collect_chain_sides(arena, operator, right, &mut sides);
    let mut local = -1;
    let mut hull = create_unknown_fact();
    for side in sides {
        let side_local = find_compared_local(checker, arena, side);
        if side_local < 0 || (local >= 0 && side_local != local) {
            return;
        }
        let Some(side_fact) = build_comparison_fact(checker, arena, side, side_local, holds) else {
            return;
        };
        hull = if local < 0 {
            side_fact
        } else {
            join_facts(hull, side_fact)
        };
        local = side_local;
    }
    if local >= 0 {
        narrow_fact(checker, local, hull);
    }
}

fn find_compared_local(checker: &Checker, arena: &AstArena, side: ExprId) -> i32 {
    if let Expr::BinaryExpr {
        operator,
        left,
        right,
        ..
    } = &arena[side]
        && is_comparison_operator(operator)
    {
        let local = find_fact_local(checker, arena, *left);
        if local >= 0 {
            return local;
        }
        return find_fact_local(checker, arena, *right);
    }
    -1
}

fn build_comparison_fact(
    checker: &Checker,
    arena: &AstArena,
    side: ExprId,
    local: i32,
    holds: bool,
) -> Option<Fact> {
    if let Expr::BinaryExpr {
        operator,
        left,
        right,
        ..
    } = &arena[side]
    {
        let (constant_side, mut comparison) = if find_fact_local(checker, arena, *left) == local {
            (*right, operator.as_str())
        } else {
            (*left, flip_comparison(operator))
        };
        let ty = &get_local(checker, local).local_type;
        if let Some(bound) = find_typed_constant(checker, arena, constant_side, ty) {
            if !holds {
                comparison = negate_comparison(comparison);
            }
            return Some(build_side_fact(ty, comparison, bound));
        }
    }
    None
}

fn collect_chain_sides(
    arena: &AstArena,
    operator: &str,
    expression: ExprId,
    sides: &mut Vec<ExprId>,
) {
    let mut rights = Vec::new();
    let mut innermost = expression;
    while let Expr::BinaryExpr {
        operator: inner,
        left,
        right,
        ..
    } = &arena[innermost]
        && inner == operator
    {
        rights.push(*right);
        innermost = *left;
    }
    sides.push(innermost);
    for next in rights.into_iter().rev() {
        collect_chain_sides(arena, operator, next, sides);
    }
}

#[must_use]
pub(crate) fn build_side_fact(ty: &Type, comparison: &str, bound: i64) -> Fact {
    if *ty == Type::TU64 && bound < 0 {
        return create_unknown_fact();
    }
    refine_bounds(create_unknown_fact(), comparison, bound)
}

#[must_use]
pub(crate) fn find_relation_set(comparison: &str) -> i32 {
    match comparison {
        "<" => RELATION_LESS,
        "<=" => RELATION_LESS | RELATION_EQUAL,
        ">" => RELATION_GREATER,
        ">=" => RELATION_GREATER | RELATION_EQUAL,
        "==" => RELATION_EQUAL,
        _ => RELATION_LESS | RELATION_GREATER,
    }
}

#[must_use]
pub(crate) fn is_relation_proven(known: i32, comparison: &str) -> bool {
    (known & (RELATION_ANY - find_relation_set(comparison))) == 0
}

const fn flip_relation(relation: i32) -> i32 {
    (relation & RELATION_EQUAL)
        | ((relation & RELATION_LESS) << 2)
        | ((relation & RELATION_GREATER) >> 2)
}

fn read_relation(checker: &Checker, first: i32, second: i32) -> i32 {
    if first == second {
        return RELATION_EQUAL;
    }
    let relation = checker
        .local_names
        .get(relation_key(first, second).as_str())
        .copied()
        .and_then(|stored| i32::try_from(stored).ok())
        .filter(|&stored| stored >= 0)
        .unwrap_or(RELATION_ANY);
    if first > second {
        flip_relation(relation)
    } else {
        relation
    }
}

pub(crate) fn record_relation(checker: &mut Checker, first: i32, second: i32, relation: i32) {
    if first == second {
        return;
    }
    let key = relation_key(first, second);
    let is_new = checker
        .local_names
        .get(key.as_str())
        .copied()
        .is_none_or(|stored| stored < 0);
    let mut narrowed = read_relation(checker, first, second) & relation;
    if first > second {
        narrowed = flip_relation(narrowed);
    }
    if is_new {
        add_relation_partner(checker, first, second);
        add_relation_partner(checker, second, first);
    }
    bind_name(checker, &key, i64::from(narrowed));
    pass_bounds(checker, first, second);
    pass_bounds(checker, second, first);
}

fn add_relation_partner(checker: &mut Checker, local: i32, partner: i32) {
    let count = find_relation_count(checker, local);
    bind_name(
        checker,
        &relation_partner_key(local, count),
        i64::from(partner),
    );
    bind_name(checker, &relation_count_key(local), i64::from(count + 1));
}

fn pass_bounds_to_partners(checker: &mut Checker, local: i32) {
    let count = find_relation_count(checker, local);
    for index in 0..count {
        if let Some(&partner) = checker
            .local_names
            .get(relation_partner_key(local, index).as_str())
            && let Ok(partner_id) = i32::try_from(partner)
        {
            pass_bounds(checker, local, partner_id);
        }
    }
}

fn pass_bounds(checker: &mut Checker, source: i32, target: i32) {
    let relation = read_relation(checker, source, target);
    if relation == RELATION_ANY
        || is_captured_by_arrow(checker, source)
        || is_captured_by_arrow(checker, target)
    {
        return;
    }
    let ty = get_local(checker, source).local_type.clone();
    let fact = read_fact(checker, source);
    let mut passed = create_unknown_fact();
    if (relation & RELATION_GREATER) == 0 && is_passable_end(fact.low, &ty) {
        passed.low = if (relation & RELATION_EQUAL) == 0 {
            fact.low + 1
        } else {
            fact.low
        };
    }
    if (relation & RELATION_LESS) == 0 && is_passable_end(fact.high, &ty) {
        passed.high = if (relation & RELATION_EQUAL) == 0 {
            fact.high - 1
        } else {
            fact.high
        };
    }
    if relation == RELATION_EQUAL {
        passed.nonzero = fact.nonzero;
    }
    if !is_unbounded_end(passed.low) || !is_unbounded_end(passed.high) || passed.nonzero {
        intersect_fact(checker, target, passed);
    }
}

const fn is_passable_end(value: i64, ty: &Type) -> bool {
    !(is_unbounded_end(value) || matches!(ty, Type::TU64) && value < 0)
}

#[must_use]
pub(crate) fn find_argument_relation(
    checker: &Checker,
    left_arena: &AstArena,
    left: ExprId,
    right_arena: &AstArena,
    right: ExprId,
    ty: &Type,
) -> i32 {
    if !is_integer(ty) {
        return RELATION_ANY;
    }
    if let (Some(left_value), Some(right_value)) = (
        find_typed_constant(checker, left_arena, left, ty),
        find_typed_constant(checker, right_arena, right, ty),
    ) {
        return compare_constants(left_value, right_value, ty);
    }
    let left_local = find_fact_local(checker, left_arena, left);
    let right_local = find_fact_local(checker, right_arena, right);
    if left_local >= 0 && left_local == right_local {
        return RELATION_EQUAL;
    }
    let mut relation = RELATION_ANY;
    let left_fact = find_operand_fact(checker, left_arena, left, ty);
    let right_fact = find_operand_fact(checker, right_arena, right, ty);
    if is_passable_end(left_fact.high, ty) && is_passable_end(right_fact.low, ty) {
        if left_fact.high < right_fact.low {
            relation &= RELATION_LESS;
        } else if left_fact.high == right_fact.low {
            relation &= RELATION_LESS | RELATION_EQUAL;
        }
    }
    if is_passable_end(left_fact.low, ty) && is_passable_end(right_fact.high, ty) {
        if left_fact.low > right_fact.high {
            relation &= RELATION_GREATER;
        } else if left_fact.low == right_fact.high {
            relation &= RELATION_GREATER | RELATION_EQUAL;
        }
    }
    if left_local >= 0
        && right_local >= 0
        && !is_captured_by_arrow(checker, left_local)
        && !is_captured_by_arrow(checker, right_local)
    {
        relation &= read_relation(checker, left_local, right_local);
    }
    relation
}

fn compare_constants(left_value: i64, right_value: i64, ty: &Type) -> i32 {
    if *ty == Type::TU64 && (left_value < 0) != (right_value < 0) {
        return if left_value < 0 {
            RELATION_GREATER
        } else {
            RELATION_LESS
        };
    }
    match left_value.cmp(&right_value) {
        std::cmp::Ordering::Less => RELATION_LESS,
        std::cmp::Ordering::Greater => RELATION_GREATER,
        std::cmp::Ordering::Equal => RELATION_EQUAL,
    }
}

pub(crate) fn refine_fact(checker: &mut Checker, local: i32, comparison: &str, bound: i64) {
    if get_local(checker, local).local_type == Type::TU64 && bound < 0 {
        return;
    }
    let refined = refine_bounds(read_fact(checker, local), comparison, bound);
    write_fact(checker, local, refined);
    pass_bounds_to_partners(checker, local);
}

#[must_use]
pub(crate) fn refine_bounds(fact: Fact, comparison: &str, bound: i64) -> Fact {
    let mut refined = fact;
    match comparison {
        "==" => {
            refined.low = fact.low.max(bound);
            refined.high = fact.high.min(bound);
        }
        "!=" => {
            if bound == 0 {
                refined.nonzero = true;
            }
        }
        "<" => {
            if bound > UNBOUNDED_LOW - 1 {
                refined.high = fact.high.min(bound - 1);
            }
        }
        "<=" => {
            refined.high = fact.high.min(bound);
        }
        ">" => {
            if bound < UNBOUNDED_HIGH {
                refined.low = fact.low.max(bound + 1);
            }
        }
        _ => {
            refined.low = fact.low.max(bound);
        }
    }
    refined
}

#[must_use]
pub(crate) const fn is_unbounded_end(value: i64) -> bool {
    value == UNBOUNDED_LOW || value == UNBOUNDED_HIGH
}

#[must_use]
pub(crate) const fn create_unknown_fact() -> Fact {
    Fact {
        low: UNBOUNDED_LOW,
        high: UNBOUNDED_HIGH,
        nonzero: false,
    }
}

#[must_use]
pub(crate) const fn is_nonzero_fact(fact: Fact) -> bool {
    fact.nonzero || fact.low > 0 || fact.high < 0
}

#[must_use]
pub(crate) fn join_facts(left: Fact, right: Fact) -> Fact {
    Fact {
        low: left.low.min(right.low),
        high: left.high.max(right.high),
        nonzero: is_nonzero_fact(left) && is_nonzero_fact(right),
    }
}

pub(crate) fn narrow_fact(checker: &mut Checker, local: i32, fact: Fact) {
    if intersect_fact(checker, local, fact) {
        pass_bounds_to_partners(checker, local);
    }
}

fn intersect_fact(checker: &mut Checker, local: i32, mut added: Fact) -> bool {
    let local_type = &get_local(checker, local).local_type;
    if !is_integer(local_type) {
        return false;
    }
    if *local_type == Type::TU64 {
        if added.low < 0 {
            added.low = UNBOUNDED_LOW;
        }
        if added.high < 0 {
            added.high = UNBOUNDED_HIGH;
        }
    }
    let known = read_fact(checker, local);
    write_fact(
        checker,
        local,
        Fact {
            low: known.low.max(added.low),
            high: known.high.min(added.high),
            nonzero: known.nonzero || added.nonzero,
        },
    );
    true
}

#[must_use]
pub(crate) fn find_operand_fact(
    checker: &Checker,
    arena: &AstArena,
    operand: ExprId,
    ty: &Type,
) -> Fact {
    let unknown = create_unknown_fact();
    if !is_integer(ty) {
        return unknown;
    }
    if let Some(value) = find_typed_constant(checker, arena, operand, ty) {
        if *ty == Type::TU64 && value < 0 {
            return Fact {
                low: UNBOUNDED_HIGH,
                high: UNBOUNDED_HIGH,
                nonzero: true,
            };
        }
        return Fact {
            low: value,
            high: value,
            nonzero: value != 0,
        };
    }
    if let Some(refined) = find_refined_fact(checker, arena, operand) {
        return refined;
    }
    let local = find_fact_local(checker, arena, operand);
    if local < 0 || is_captured_by_arrow(checker, local) {
        return unknown;
    }
    read_fact(checker, local)
}

#[must_use]
pub(crate) fn find_refined_fact(
    checker: &Checker,
    arena: &AstArena,
    operand: ExprId,
) -> Option<Fact> {
    if let Expr::CallExpr { id, data, .. } = &arena[operand]
        && let Expr::FieldExpr { name, .. } = &arena[data.callee]
        && name != "from"
        && name != "check"
        && let BodyRef::Distinct(distinct_index) = get_ref(checker, *id)
        && let Some(hull) = &checker.distincts[*distinct_index].hull
    {
        return Some(Fact {
            low: hull.low,
            high: hull.high,
            nonzero: hull.nonzero,
        });
    }
    None
}

#[must_use]
pub(crate) const fn is_comparison_proven(fact: Fact, comparison: &str, bound: i64) -> bool {
    let has_low = fact.low != UNBOUNDED_LOW;
    let has_high = fact.high != UNBOUNDED_HIGH;
    match comparison.as_bytes() {
        b">=" => has_low && fact.low >= bound,
        b">" => has_low && fact.low > bound,
        b"<=" => has_high && fact.high <= bound,
        b"<" => has_high && fact.high < bound,
        b"==" => has_low && has_high && fact.low == bound && fact.high == bound,
        _ => {
            (bound == 0 && is_nonzero_fact(fact))
                || (has_low && fact.low > bound)
                || (has_high && fact.high < bound)
        }
    }
}

fn find_bit_width(ty: &Type) -> i32 {
    match ty {
        Type::TI8 | Type::TU8 => 8,
        Type::TI16 | Type::TU16 => 16,
        Type::TI32 | Type::TU32 => 32,
        Type::TVector(lane, _) => find_lane_size(lane) * 8,
        _ => 64,
    }
}

fn is_proven_divisor(
    checker: &Checker,
    arena: &AstArena,
    divisor: ExprId,
    operand_type: &Type,
) -> bool {
    if let Some(value) = find_typed_constant(checker, arena, divisor, operand_type) {
        return value != 0;
    }
    if let Some(refined) = find_refined_fact(checker, arena, divisor) {
        return is_nonzero_fact(refined);
    }
    let local = find_fact_local(checker, arena, divisor);
    if local < 0 || is_captured_by_arrow(checker, local) {
        return false;
    }
    is_nonzero_fact(read_fact(checker, local))
}

fn is_proven_count(
    checker: &Checker,
    arena: &AstArena,
    count: ExprId,
    operand_type: &Type,
) -> bool {
    let width = i64::from(find_bit_width(operand_type));
    if let Some(value) = find_typed_constant(checker, arena, count, operand_type) {
        return value >= 0 && value < width;
    }
    if let Some(known) = find_refined_fact(checker, arena, count) {
        return is_fact_within(known, operand_type, width);
    }
    let local = find_fact_local(checker, arena, count);
    if local < 0 || is_captured_by_arrow(checker, local) {
        return false;
    }
    is_fact_within(read_fact(checker, local), operand_type, width)
}

const fn is_fact_within(fact: Fact, operand_type: &Type, width: i64) -> bool {
    (fact.low >= 0 || is_unsigned_integer(operand_type)) && fact.high < width
}

fn describe_operand_hint(
    checker: &Checker,
    arena: &AstArena,
    operand: ExprId,
    reason: &str,
    example: &str,
) -> String {
    if find_constant(checker, arena, operand, 0).is_some() {
        return reason.to_owned();
    }
    match &arena[operand] {
        Expr::FieldExpr { .. } | Expr::IndexExpr { .. } => {
            "copy it into a local first, then check the local".to_owned()
        }
        Expr::Ident { .. } => format!("check the name first, as in `{example}`"),
        _ => "put the value in a local and check the local first".to_owned(),
    }
}

pub(crate) fn check_divisor(
    checker: &mut Checker,
    arena: &AstArena,
    divisor: ExprId,
    operand_type: &Type,
) {
    if is_open_constant(checker, arena, divisor)
        || !is_integer(operand_type)
        || is_proven_divisor(checker, arena, divisor, operand_type)
    {
        return;
    }
    let hint = describe_operand_hint(
        checker,
        arena,
        divisor,
        "this constant is zero",
        "if (d != 0) { ... }",
    );
    let instance = describe_constant_operand(checker, arena, divisor);
    report_error(
        checker,
        get_expression_pos(arena, divisor),
        "E0979",
        &format!(
            "the divisor must be a non-zero constant or a name checked against zero first; {hint}{instance}"
        ),
    );
}

pub(crate) fn check_shift_count(
    checker: &mut Checker,
    arena: &AstArena,
    count: ExprId,
    operand_type: &Type,
) {
    if is_open_constant(checker, arena, count)
        || !is_integer(operand_type)
        || is_proven_count(checker, arena, count, operand_type)
    {
        return;
    }
    let width = find_bit_width(operand_type);
    let example = format!("if (n >= 0 && n < {width}) {{ ... }}");
    let hint = describe_operand_hint(
        checker,
        arena,
        count,
        "this constant is out of range",
        &example,
    );
    let instance = describe_constant_operand(checker, arena, count);
    report_error(
        checker,
        get_expression_pos(arena, count),
        "E0980",
        &format!(
            "the shift count must be a constant from 0 to {} or a name checked against both ends first; {hint}{instance}",
            width - 1
        ),
    );
}

#[must_use]
pub(crate) fn find_root_name(arena: &AstArena, expression: ExprId) -> &str {
    let mut current = expression;
    loop {
        match &arena[current] {
            Expr::Ident { name, .. } => return name,
            Expr::FieldExpr { target, .. } | Expr::IndexExpr { target, .. } => current = *target,
            _ => return "",
        }
    }
}

pub(crate) fn collect_assigned_in_block(arena: &AstArena, block: &Block, names: &mut Vec<String>) {
    for &statement in &block.statements {
        collect_assigned_in_statement(arena, statement, names);
    }
}

pub(crate) fn collect_assigned_in_statement(
    arena: &AstArena,
    stmt_id: StmtId,
    names: &mut Vec<String>,
) {
    match &arena[stmt_id] {
        Stmt::BlockStmt(block) => collect_assigned_in_block(arena, block, names),
        Stmt::VarStmt(data) => collect_assigned_in_expr(arena, data.value, names),
        Stmt::YieldStmt(data) => collect_assigned_in_expr(arena, data.value, names),
        Stmt::AssignStmt { target, value, .. } | Stmt::CompoundAssignStmt { target, value, .. } => {
            names.push(find_root_name(arena, *target).to_owned());
            collect_assigned_in_expr(arena, *target, names);
            collect_assigned_in_expr(arena, *value, names);
        }
        Stmt::ExprStmt { expression, .. } => collect_assigned_in_expr(arena, *expression, names),
        Stmt::ReturnStmt {
            value: Some(returned),
            ..
        } => collect_assigned_in_expr(arena, *returned, names),
        Stmt::IfStmt(data) => {
            let mut current_condition = data.condition;
            let mut current_then = &data.then;
            let mut current_else = data.or_else;
            loop {
                collect_assigned_in_expr(arena, current_condition, names);
                collect_assigned_in_block(arena, current_then, names);
                let Some(other) = current_else else {
                    break;
                };
                if let Stmt::IfStmt(next_data) = &arena[other] {
                    current_condition = next_data.condition;
                    current_then = &next_data.then;
                    current_else = next_data.or_else;
                    continue;
                }
                collect_assigned_in_statement(arena, other, names);
                break;
            }
        }
        Stmt::WhileStmt(data) => {
            collect_assigned_in_expr(arena, data.condition, names);
            collect_assigned_in_block(arena, &data.body, names);
        }
        Stmt::CForStmt(data) => {
            if let Some(declaration) = data.init {
                collect_assigned_in_statement(arena, declaration, names);
            }
            if let Some(loop_condition) = data.condition {
                collect_assigned_in_expr(arena, loop_condition, names);
            }
            if let Some(step_statement) = data.step {
                collect_assigned_in_statement(arena, step_statement, names);
            }
            collect_assigned_in_block(arena, &data.body, names);
        }
        Stmt::ForStmt(data) => {
            collect_assigned_in_expr(arena, data.iterable, names);
            collect_assigned_in_block(arena, &data.body, names);
        }
        _ => {}
    }
}

fn collect_assigned_in_exprs(arena: &AstArena, expressions: &[ExprId], names: &mut Vec<String>) {
    for &expression in expressions {
        collect_assigned_in_expr(arena, expression, names);
    }
}

fn collect_assigned_in_chain(arena: &AstArena, expression: ExprId, names: &mut Vec<String>) {
    let links = collect_chain(arena, expression);
    if let Some(&last_link) = links.last()
        && let Some(base) = find_chain_child(arena, last_link)
    {
        collect_assigned_in_expr(arena, base, names);
    }
    for link in links.into_iter().rev() {
        match &arena[link] {
            Expr::IndexExpr { index, .. } => collect_assigned_in_expr(arena, *index, names),
            Expr::BinaryExpr { right, .. } => collect_assigned_in_expr(arena, *right, names),
            Expr::CallExpr { data, .. } => {
                for argument in &data.arguments {
                    if argument.is_mutable {
                        names.push(find_root_name(arena, argument.value).to_owned());
                    }
                    collect_assigned_in_expr(arena, argument.value, names);
                }
            }
            _ => {}
        }
    }
}

pub(crate) fn collect_assigned_in_expr(arena: &AstArena, expr_id: ExprId, names: &mut Vec<String>) {
    match &arena[expr_id] {
        Expr::TemplateLit { parts, .. } => collect_assigned_in_exprs(arena, parts, names),
        Expr::FieldExpr { .. }
        | Expr::IndexExpr { .. }
        | Expr::BinaryExpr { .. }
        | Expr::CallExpr { .. } => collect_assigned_in_chain(arena, expr_id, names),
        Expr::IsExpr { subject, .. } => collect_assigned_in_expr(arena, *subject, names),
        Expr::MapLit { data, .. } => {
            collect_assigned_in_exprs(arena, &data.keys, names);
            collect_assigned_in_exprs(arena, &data.values, names);
        }
        Expr::UnaryExpr { operand, .. }
        | Expr::AwaitExpr { operand, .. }
        | Expr::AsyncExpr { body: operand, .. } => collect_assigned_in_expr(arena, *operand, names),
        Expr::StructLit { data, .. } => {
            for field in &data.fields {
                collect_assigned_in_expr(arena, field.value, names);
            }
            if let Some(source) = data.spread {
                collect_assigned_in_expr(arena, source, names);
            }
        }
        Expr::ArrayLit { elements, .. } => collect_assigned_in_exprs(arena, elements, names),
        Expr::BlockExpr { block, .. } => collect_assigned_in_block(arena, block, names),
        Expr::ArrowExpr { data, .. } => {
            if let Some(arrow_body) = data.body {
                collect_assigned_in_expr(arena, arrow_body, names);
            }
            if let Some(arrow_block) = &data.block {
                collect_assigned_in_block(arena, arrow_block, names);
            }
        }
        Expr::MatchExpr { data, .. } => {
            collect_assigned_in_expr(arena, data.subject, names);
            for arm in &data.arms {
                if let Some(guard) = arm.guard {
                    collect_assigned_in_expr(arena, guard, names);
                }
                if let Some(arm_body) = arm.body {
                    collect_assigned_in_expr(arena, arm_body, names);
                }
                if let Some(arm_block) = &arm.block {
                    collect_assigned_in_block(arena, arm_block, names);
                }
            }
        }
        _ => {}
    }
}
