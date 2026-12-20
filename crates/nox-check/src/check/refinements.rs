//! Refinement types: distinct types with `requires` lists (`check/refinements.nra`)

use std::fmt::Write as _;

use nox_project::deriveshape::{quote_string, write_refinement_items};
use nox_syntax::arena::{AstArena, ExprId, PatId};
use nox_syntax::ast::{Arg, Decl, DistinctDecl, Expr, File, NodeId, Pattern};

use crate::check::check::{Checker, get_expression_pos, report_error, type_string};
use crate::check::contracts::{
    collect_bounds, describe_pattern, find_literal_value, is_fitting_bound,
};
use crate::check::operands::{
    create_unknown_fact, find_operand_fact, find_typed_constant, is_comparison_proven,
    is_unbounded_end, join_facts, refine_bounds,
};
use crate::collections::Map;
use crate::std::stdcheckhelp::make_prelude_enum;
use crate::types::{RefinementHull, RefinementTest, Type, is_integer};

const MAXIMUM_TEXT_DEPTH: i32 = 8;

pub(crate) fn check_module_refinements(checker: &mut Checker, file: &File, made: &[Type]) {
    let arena = &file.arena;
    for (index, declaration) in file.declarations.iter().enumerate() {
        if let Decl::Distinct(distinct_decl) = declaration
            && !distinct_decl.refinement.is_empty()
            && let Type::TDistinct(distinct_index) = made[index]
        {
            check_refinement(checker, arena, distinct_decl, distinct_index);
        }
    }
}

fn check_refinement(
    checker: &mut Checker,
    arena: &AstArena,
    distinct_decl: &DistinctDecl,
    distinct_index: i32,
) {
    let base = checker.distincts[distinct_index]
        .base
        .clone()
        .unwrap_or(Type::TVoid);
    if !is_integer(&base) && base != Type::TStr {
        let base_text = type_string(checker, &base);
        report_error(
            checker,
            distinct_decl.pos,
            "E1221",
            &format!(
                "distinct type {} cannot have a requires list: its base {base_text} is not an integer type or string",
                distinct_decl.name
            ),
        );
        return;
    }
    let scope = checker.current;
    let mut bounds: Map<NodeId, i64> = Map::default();
    for &item in &distinct_decl.refinement {
        collect_bounds(checker, scope, &[], arena, item, &mut bounds);
    }
    let errors_before = checker.errors.len();
    let mut tests: Vec<Vec<RefinementTest>> = Vec::new();
    let mut described: Vec<String> = Vec::new();
    for &item in &distinct_decl.refinement {
        let mut alternatives = Vec::new();
        collect_tests(
            checker,
            &distinct_decl.name,
            arena,
            item,
            &base,
            &bounds,
            &mut alternatives,
        );
        tests.push(alternatives);
        described.push(write_refinement_items(arena, std::slice::from_ref(&item)));
    }
    if checker.errors.len() > errors_before {
        return;
    }
    if is_integer(&base) {
        checker.distincts[distinct_index].hull = find_hull(&tests);
    }
    checker.distincts[distinct_index].tests = tests;
    checker.distincts[distinct_index].described = described;
}

fn collect_tests(
    checker: &mut Checker,
    type_name: &str,
    arena: &AstArena,
    pat_id: PatId,
    base: &Type,
    bounds: &Map<NodeId, i64>,
    tests: &mut Vec<RefinementTest>,
) {
    let base_text = type_string(checker, base);
    match &arena[pat_id] {
        Pattern::PatOr { alternatives, .. } => {
            for &alternative in alternatives {
                collect_tests(checker, type_name, arena, alternative, base, bounds, tests);
            }
        }
        Pattern::PatCompare {
            id, pos, operator, ..
        } => {
            if *base == Type::TStr {
                report_error(
                    checker,
                    *pos,
                    "E1222",
                    &format!(
                        "{type_name} refines string, so its patterns are string literals; `{operator}` compares integers"
                    ),
                );
            } else if let Some(&bound) = bounds.get(id) {
                if is_fitting_bound(bound, base) {
                    tests.push(RefinementTest {
                        operator: operator.clone(),
                        bound,
                        text: String::new(),
                    });
                } else {
                    report_error(
                        checker,
                        *pos,
                        "E1222",
                        &format!(
                            "the bound of `{operator}` does not fit {type_name}'s base {base_text}"
                        ),
                    );
                }
            } else {
                report_error(
                    checker,
                    *pos,
                    "E1222",
                    &format!(
                        "the bound of `{operator}` must be an integer constant: a literal or a top-level const"
                    ),
                );
            }
        }
        Pattern::PatLit { pos, literal, .. } => {
            if *base == Type::TStr {
                if let Expr::StringLit { value, .. } = &arena[*literal] {
                    tests.push(RefinementTest {
                        operator: "==".into(),
                        bound: 0,
                        text: value.to_string(),
                    });
                    return;
                }
            } else if let Some(value) = find_literal_value(arena, *literal) {
                if is_fitting_bound(value, base) && !is_unbounded_end(value) {
                    tests.push(RefinementTest {
                        operator: "==".into(),
                        bound: value,
                        text: String::new(),
                    });
                } else {
                    report_error(
                        checker,
                        *pos,
                        "E1222",
                        &format!(
                            "the literal {} cannot be proven for {type_name}'s base {base_text}; the prover keeps integers as int and cannot prove 2^63 - 1, -(2^63 - 1) or a u64 from 2^63 up",
                            describe_pattern(arena, pat_id, bounds)
                        ),
                    );
                }
                return;
            }
            report_error(
                checker,
                *pos,
                "E1222",
                &format!(
                    "the literal {} is not a value of {type_name}'s base {base_text}",
                    describe_pattern(arena, pat_id, bounds)
                ),
            );
        }
        pattern => {
            report_error(
                checker,
                pattern.pos(),
                "E1222",
                &format!(
                    "a refinement pattern is a comparison, a literal or alternatives of them, found {}",
                    describe_pattern(arena, pat_id, bounds)
                ),
            );
        }
    }
}

fn find_hull(tests: &[Vec<RefinementTest>]) -> Option<RefinementHull> {
    let mut hull = create_unknown_fact();
    for alternatives in tests {
        let mut joined = create_unknown_fact();
        for (index, alternative) in alternatives.iter().enumerate() {
            let fact = refine_bounds(
                create_unknown_fact(),
                &alternative.operator,
                alternative.bound,
            );
            joined = if index == 0 {
                fact
            } else {
                join_facts(joined, fact)
            };
        }
        hull = crate::check::operands::Fact {
            low: hull.low.max(joined.low),
            high: hull.high.min(joined.high),
            nonzero: hull.nonzero || joined.nonzero || joined.low > 0 || joined.high < 0,
        };
    }
    let unknown = create_unknown_fact();
    if hull.low == unknown.low && hull.high == unknown.high && !hull.nonzero {
        None
    } else {
        Some(RefinementHull {
            low: hull.low,
            high: hull.high,
            nonzero: hull.nonzero,
        })
    }
}

pub(crate) fn prove_refined_from(
    checker: &mut Checker,
    distinct_index: i32,
    arena: &AstArena,
    value: ExprId,
) {
    let info = checker.distincts[distinct_index].clone();
    if info.tests.is_empty() {
        return;
    }
    let base = info.base.unwrap_or(Type::TVoid);
    let mut failed = Vec::new();
    for (index, alternatives) in info.tests.iter().enumerate() {
        if !is_item_proven(checker, arena, value, alternatives, &base) {
            failed.push(info.described[index].as_str());
        }
    }
    if failed.is_empty() {
        return;
    }
    let items = failed.join(" && ");
    let pos = get_expression_pos(arena, value);
    if let Some(written) = find_written_value(checker, arena, value, &base) {
        report_error(
            checker,
            pos,
            "E1223",
            &format!("{written} does not satisfy {} ({items})", info.name),
        );
        return;
    }
    let value_text = write_expression_text(arena, value, 0);
    report_error(
        checker,
        pos,
        "E1223",
        &format!(
            "{}.from needs {value_text} to satisfy {items}; check it first or call {}.check",
            info.name, info.name
        ),
    );
}

fn write_expression_text(arena: &AstArena, expr_id: ExprId, depth: i32) -> String {
    if depth > MAXIMUM_TEXT_DEPTH {
        return "...".to_owned();
    }
    match &arena[expr_id] {
        Expr::Ident { name, .. } => name.to_string(),
        Expr::IntLit { text, .. } => text.to_string(),
        Expr::StringLit { value, .. } => quote_string(value),
        Expr::FieldExpr { target, name, .. } => {
            format!(
                "{}.{name}",
                write_expression_text(arena, *target, depth + 1)
            )
        }
        Expr::IndexExpr { target, index, .. } => format!(
            "{}[{}]",
            write_expression_text(arena, *target, depth + 1),
            write_expression_text(arena, *index, depth + 1)
        ),
        Expr::CallExpr { data, .. } => write_call_text(arena, data.callee, &data.arguments, depth),
        Expr::UnaryExpr {
            operator, operand, ..
        } => format!(
            "{operator}{}",
            write_expression_text(arena, *operand, depth + 1)
        ),
        Expr::BinaryExpr {
            operator,
            left,
            right,
            ..
        } => format!(
            "{} {operator} {}",
            write_expression_text(arena, *left, depth + 1),
            write_expression_text(arena, *right, depth + 1)
        ),
        _ => "its argument".to_owned(),
    }
}

fn write_call_text(arena: &AstArena, callee: ExprId, arguments: &[Arg], depth: i32) -> String {
    let mut out = write_expression_text(arena, callee, depth + 1);
    out.push('(');
    for (index, argument) in arguments.iter().enumerate() {
        if index > 0 {
            out.push_str(", ");
        }
        let _ = write!(
            out,
            "{}",
            write_expression_text(arena, argument.value, depth + 1)
        );
    }
    out.push(')');
    out
}

fn is_item_proven(
    checker: &Checker,
    arena: &AstArena,
    value: ExprId,
    alternatives: &[RefinementTest],
    base: &Type,
) -> bool {
    for alternative in alternatives {
        if *base == Type::TStr {
            if let Expr::StringLit { value: written, .. } = &arena[value]
                && *written == alternative.text
            {
                return true;
            }
        } else if is_comparison_proven(
            find_operand_fact(checker, arena, value, base),
            &alternative.operator,
            alternative.bound,
        ) {
            return true;
        }
    }
    false
}

fn find_written_value(
    checker: &Checker,
    arena: &AstArena,
    value: ExprId,
    base: &Type,
) -> Option<String> {
    if let Expr::StringLit { value: written, .. } = &arena[value] {
        return Some(quote_string(written));
    }
    if is_integer(base)
        && let Some(known) = find_typed_constant(checker, arena, value, base)
    {
        return Some(known.to_string());
    }
    None
}

#[must_use]
pub(crate) fn find_check_type(checker: &mut Checker, distinct_index: i32) -> Type {
    make_prelude_enum(checker, "Option", vec![Type::TDistinct(distinct_index)])
}
