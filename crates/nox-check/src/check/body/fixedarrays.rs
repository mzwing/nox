//! Index proofs and literal checks for `FixedArray` and vectors (`check/fixedarrays.nra`)

use nox_syntax::arena::{AstArena, ExprId, StmtId};
use nox_syntax::ast::{Expr, Pos, Stmt};

use crate::check::check::{
    BodyRef, Checker, find_local, get_expression_pos, get_local, get_ref, report_error, type_string,
};
use crate::check::operands::{
    Fact, find_operand_fact, find_typed_constant, flip_comparison, is_comparison_proven,
    is_unbounded_end, narrow_fact,
};
use crate::types::{Type, find_fixed_length, find_indexed_length, type_keys};

const LARGEST_INT: i64 = i64::MAX;

/// Checks a `FixedArray` index expression against the array's compile-time length
pub fn check_fixed_index(
    checker: &mut Checker,
    arena: &AstArena,
    array_type: &Type,
    index: ExprId,
) {
    let length = find_indexed_length(array_type);
    if length < 0 {
        return;
    }
    let shown = type_string(checker, array_type);
    let pos = get_expression_pos(arena, index);
    let highest = length - 1;
    let mut known = find_typed_constant(checker, arena, index, &Type::TInt);
    if known.is_none() {
        let pinned = find_operand_fact(checker, arena, index, &Type::TInt);
        if pinned.low == pinned.high && !is_unbounded_end(pinned.low) {
            known = Some(pinned.low);
        }
    }
    if let Some(value) = known {
        if value < 0 || value > highest {
            let instance = describe_instance(checker);
            let range = describe_range(length);
            report_error(
                checker,
                pos,
                "E0994",
                &format!(
                    "index {value} is out of range for {shown}, whose indexes are {range}{instance}"
                ),
            );
        }
        return;
    }
    let fact = find_operand_fact(checker, arena, index, &Type::TInt);
    if is_comparison_proven(fact, ">=", 0) && is_comparison_proven(fact, "<", length) {
        return;
    }
    let fallback = if matches!(array_type, Type::TVector(_, _)) {
        ""
    } else {
        ", or read it with FixedArrays.get"
    };
    let hint = describe_index_hint(checker, arena, index, fact, length, fallback);
    let instance = describe_instance(checker);
    let range = describe_range(length);
    report_error(
        checker,
        pos,
        "E0994",
        &format!("the index of {shown} must be proven to be {range}; {hint}{instance}"),
    );
}

fn describe_range(length: i64) -> String {
    if length == 0 {
        "none, since it has no elements".to_owned()
    } else {
        format!("0 to {}", length - 1)
    }
}

fn describe_index_hint(
    checker: &Checker,
    arena: &AstArena,
    index: ExprId,
    fact: Fact,
    length: i64,
    fallback: &str,
) -> String {
    let example = format!("if (i >= 0 && i < {length}) {{ ... }}");
    if let Expr::Ident { id, name, .. } = &arena[index]
        && matches!(get_ref(checker, *id), BodyRef::Local(_))
    {
        let missing = if is_comparison_proven(fact, ">=", 0) {
            format!("check it against {length} first")
        } else if is_comparison_proven(fact, "<", length) {
            "check that it is not negative first".to_owned()
        } else {
            "check it against both ends first".to_owned()
        };
        return format!(
            "{missing}, as in `if ({name} >= 0 && {name} < {length}) {{ ... }}`{fallback}"
        );
    }
    format!("put the index in a local and check it first, as in `{example}`{fallback}")
}

fn describe_instance(checker: &Checker) -> String {
    let Some(body) = checker.bodies.get(checker.body) else {
        return String::new();
    };
    if body.type_arguments.is_empty() {
        return String::new();
    }
    let arguments: Vec<String> = body
        .type_arguments
        .iter()
        .map(|argument| type_string(checker, argument))
        .collect();
    let mut text = format!("; in {}<{}>", body.name, arguments.join(", "));
    let key = format!(
        "{}|{}",
        checker.function_index,
        type_keys(&body.type_arguments)
    );
    if let Some(call) = checker.instance_calls.get(&key) {
        text.push_str(", called at ");
        text.push_str(call);
    }
    text
}

/// Reports `E0995` or length mismatch for a `FixedArray` literal
pub fn report_literal_length(checker: &mut Checker, pos: Pos, array_type: &Type, count: usize) {
    let length = find_fixed_length(array_type);
    let shown = type_string(checker, array_type);
    if length < 0 {
        report_error(
            checker,
            pos,
            "E0995",
            &format!(
                "a literal cannot build {shown}: its length is a constant parameter, which the generic declaration does not know"
            ),
        );
        return;
    }
    if i64::try_from(count).ok() != Some(length) {
        report_error(
            checker,
            pos,
            "E0995",
            &format!("{shown} needs {length} elements, found {count}"),
        );
    }
}

/// Seeds integer range facts on a `for` loop variable bound by a range call
pub fn seed_range_facts(
    checker: &mut Checker,
    local: i32,
    builtin: &str,
    arena: &AstArena,
    arguments: &[ExprId],
) {
    if get_local(checker, local).local_type != Type::TInt {
        return;
    }
    let mut low = Fact {
        low: 0,
        high: 0,
        nonzero: false,
    };
    let high;
    if builtin == "Range.upTo" && arguments.len() == 1 {
        high = find_operand_fact(checker, arena, arguments[0], &Type::TInt);
    } else if builtin == "Range.between" && arguments.len() == 2 {
        low = find_operand_fact(checker, arena, arguments[0], &Type::TInt);
        high = find_operand_fact(checker, arena, arguments[1], &Type::TInt);
    } else {
        return;
    }
    let mut fact = Fact {
        low: low.low,
        high: high.high,
        nonzero: false,
    };
    if !is_unbounded_end(high.high) {
        fact.high = high.high - 1;
    }
    narrow_fact(checker, local, fact);
}

/// Seeds integer range facts on a C-style `for` loop counter when unchanged by other assignments
pub fn seed_counter_fact(
    checker: &mut Checker,
    arena: &AstArena,
    init: Option<StmtId>,
    condition: Option<ExprId>,
    step: Option<StmtId>,
    assigned: &[String],
) {
    let Some(init_id) = init else {
        return;
    };
    let Stmt::VarStmt(data) = &arena[init_id] else {
        return;
    };
    if !data.is_mutable || data.pattern.is_some() || data.name.is_empty() {
        return;
    }
    let Some(start) = find_typed_constant(checker, arena, data.value, &Type::TInt) else {
        return;
    };
    let local = find_local(checker, &data.name);
    if local < 0 || get_local(checker, local).local_type != Type::TInt {
        return;
    }
    if assigned.iter().any(|other| other == data.name.as_str()) {
        return;
    }
    let increment = find_increment(checker, arena, step, &data.name);
    if increment < 0 {
        return;
    }
    if let Some(loop_condition) = condition
        && is_bounded_below_largest(checker, arena, loop_condition, &data.name, increment)
    {
        narrow_fact(
            checker,
            local,
            Fact {
                low: start,
                high: LARGEST_INT,
                nonzero: false,
            },
        );
    }
}

fn find_increment(checker: &Checker, arena: &AstArena, step: Option<StmtId>, name: &str) -> i64 {
    if let Some(step_id) = step
        && let Stmt::CompoundAssignStmt {
            target,
            operator,
            value,
            ..
        } = &arena[step_id]
        && let Expr::Ident {
            name: step_name, ..
        } = &arena[*target]
    {
        if step_name != name {
            return -1;
        }
        if operator == "++" {
            return 1;
        }
        if operator == "+="
            && let Some(amount) = find_typed_constant(checker, arena, *value, &Type::TInt)
            && amount >= 0
        {
            return amount;
        }
    }
    -1
}

fn is_bounded_below_largest(
    checker: &Checker,
    arena: &AstArena,
    condition: ExprId,
    name: &str,
    increment: i64,
) -> bool {
    let Expr::BinaryExpr {
        operator,
        left,
        right,
        ..
    } = &arena[condition]
    else {
        return false;
    };
    if operator == "&&" {
        return is_bounded_below_largest(checker, arena, *left, name, increment)
            || is_bounded_below_largest(checker, arena, *right, name, increment);
    }
    let (comparison, bound) = if is_named(arena, *left, name) {
        (operator.as_str(), *right)
    } else if is_named(arena, *right, name) {
        (flip_comparison(operator), *left)
    } else {
        return false;
    };
    if comparison != "<" && comparison != "<=" {
        return false;
    }
    find_typed_constant(checker, arena, bound, &Type::TInt).map_or_else(
        || comparison == "<" && increment <= 1,
        |value| {
            let highest = if comparison == "<" { value - 1 } else { value };
            highest <= LARGEST_INT - increment
        },
    )
}

fn is_named(arena: &AstArena, expression: ExprId, name: &str) -> bool {
    matches!(&arena[expression], Expr::Ident { name: found, .. } if found == name)
}
