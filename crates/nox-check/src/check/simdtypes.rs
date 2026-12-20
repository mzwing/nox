//! Vector types and operators of `std/simd` (`check/simdtypes.nra`)

use std::sync::Arc;

use nox_syntax::ast::{Pos, TypeExpr};

use crate::check::check::{Checker, intern_composite, report_error, type_string};
use crate::types::{Type, find_lane_size, format_vector_name, is_unsigned_integer};

pub(crate) const SIMD_MODULE: &str = "std/simd";

const LANE_TYPES: [Type; 10] = [
    Type::TI8,
    Type::TU8,
    Type::TI16,
    Type::TU16,
    Type::TI32,
    Type::TU32,
    Type::TInt,
    Type::TU64,
    Type::TF32,
    Type::TF64,
];

/// Lane counts of the 128-bit vector types matching `LANE_TYPES`; 256-bit doubles them
const LANE_COUNTS: [i32; 10] = [16, 16, 8, 8, 4, 4, 2, 2, 4, 2];

const COMPARISON_OPERATORS: [&str; 4] = ["<", "<=", ">", ">="];
const COMPARISON_FUNCTIONS: [&str; 4] = [
    "Simd.less",
    "Simd.lessOrEqual",
    "Simd.greater",
    "Simd.greaterOrEqual",
];

#[must_use]
pub(crate) fn list_vector_types() -> Vec<Type> {
    let mut types = Vec::with_capacity(20);
    for factor in [1, 2] {
        for (lane, &count) in LANE_TYPES.iter().zip(LANE_COUNTS.iter()) {
            types.push(Type::TVector(Arc::new(lane.clone()), count * factor));
        }
    }
    types
}

#[must_use]
pub(crate) fn find_vector_type(name: &str) -> Option<Type> {
    for vector in list_vector_types() {
        if let Type::TVector(ref lane, count) = vector
            && format_vector_name(lane, count) == name
        {
            return Some(vector);
        }
    }
    None
}

#[must_use]
pub(crate) fn find_vector_for(lane: &Type, count: i32) -> Option<Type> {
    let target = Type::TVector(Arc::new(lane.clone()), count);
    list_vector_types()
        .into_iter()
        .find(|vector| *vector == target)
}

#[must_use]
pub(crate) fn is_vector_name(name: &str) -> bool {
    let bytes = name.as_bytes();
    (4..=6).contains(&bytes.len()) && matches!(bytes[0], b'F' | b'I' | b'U') && name.contains('x')
}

#[must_use]
pub(crate) fn imports_simd(checker: &Checker) -> bool {
    let scope = &checker.scopes[checker.current];
    if scope.modules.values().any(|path| path == SIMD_MODULE) {
        return true;
    }
    scope
        .imported
        .values()
        .any(|&index| checker.registry.functions[index].module == SIMD_MODULE)
}

fn mark_simd_alias_used(checker: &mut Checker) {
    let scope = checker.current;
    let aliases: Vec<_> = checker.scopes[scope]
        .modules
        .iter()
        .filter(|(_, path)| *path == SIMD_MODULE)
        .map(|(alias, _)| alias.clone())
        .collect();
    if aliases.is_empty() {
        return;
    }
    let facts = Arc::make_mut(&mut checker.scopes[scope].facts);
    for alias in aliases {
        facts.referenced.insert(alias);
    }
}

pub(crate) fn resolve_vector_type(checker: &mut Checker, type_expr: &TypeExpr) -> Option<Type> {
    if !imports_simd(checker) {
        return None;
    }
    let vector = find_vector_type(&type_expr.name)?;
    if !type_expr.arguments.is_empty() {
        report_error(
            checker,
            type_expr.pos,
            "E0117",
            &format!("type {} is not generic", type_expr.name),
        );
    }
    mark_simd_alias_used(checker);
    Some(intern_composite(checker, vector))
}

#[must_use]
pub(crate) const fn is_vector(ty: &Type) -> bool {
    matches!(ty, Type::TVector(_, _))
}

#[must_use]
pub(crate) fn is_float_vector(ty: &Type) -> bool {
    matches!(ty, Type::TVector(lane, _) if matches!(lane.as_ref(), Type::TF32 | Type::TF64))
}

#[must_use]
pub(crate) fn is_unsigned_vector(ty: &Type) -> bool {
    matches!(ty, Type::TVector(lane, _) if is_unsigned_integer(lane))
}

#[must_use]
pub(crate) fn find_unsigned_twin(vector: Type) -> Type {
    if let Type::TVector(ref lane, count) = vector {
        let unsigned = match lane.as_ref() {
            Type::TI8 => Type::TU8,
            Type::TI16 => Type::TU16,
            Type::TI32 => Type::TU32,
            Type::TInt => Type::TU64,
            other => other.clone(),
        };
        return Type::TVector(Arc::new(unsigned), count);
    }
    vector
}

#[must_use]
pub(crate) fn find_mask_type(vector: Type) -> Type {
    if let Type::TVector(ref lane, count) = vector {
        let signed = match lane.as_ref() {
            Type::TU8 => Type::TI8,
            Type::TU16 => Type::TI16,
            Type::TU32 | Type::TF32 => Type::TI32,
            Type::TU64 | Type::TF64 => Type::TInt,
            other => other.clone(),
        };
        return Type::TVector(Arc::new(signed), count);
    }
    vector
}

#[must_use]
pub(crate) fn format_vector_id(lane: &Type, count: i32) -> String {
    let kind = match lane {
        Type::TF32 | Type::TF64 => "f",
        Type::TU8 | Type::TU16 | Type::TU32 | Type::TU64 => "u",
        _ => "i",
    };
    format!("{kind}{}x{count}", find_lane_size(lane) * 8)
}

pub(crate) fn check_vector_operator(
    checker: &mut Checker,
    pos: Pos,
    operator: &str,
    left_type: &Type,
    right_type: &Type,
) -> Type {
    let left_text = type_string(checker, left_type);
    let right_text = type_string(checker, right_type);
    let comparison = find_comparison(operator);
    if left_type != right_type {
        if *left_type == Type::TVoid || *right_type == Type::TVoid {
            // Unknown side already reported where written
        } else if is_vector(left_type) && is_vector(right_type) {
            report_error(
                checker,
                pos,
                "E1251",
                &format!(
                    "{operator} needs two vectors of the same type, found {left_text} and {right_text}"
                ),
            );
        } else {
            report_error(
                checker,
                pos,
                "E1251",
                &format!(
                    "{operator} needs two vectors of the same type, found {left_text} and {right_text}; make a vector of the scalar with Simd.splat(...)"
                ),
            );
        }
        if operator == "==" || operator == "!=" || comparison.is_some() {
            return Type::TBool;
        }
        return if is_vector(left_type) {
            left_type.clone()
        } else {
            right_type.clone()
        };
    }
    if operator == "==" || operator == "!=" {
        return Type::TBool;
    }
    if let Some(index) = comparison {
        report_error(
            checker,
            pos,
            "E1250",
            &format!(
                "{operator} is not defined on {left_text}; compare the lanes with {}",
                COMPARISON_FUNCTIONS[index]
            ),
        );
        return Type::TBool;
    }
    if operator == "/" && is_float_vector(left_type) {
        return left_type.clone();
    }
    if operator == "/" || operator == "%" {
        report_error(
            checker,
            pos,
            "E1250",
            &format!(
                "{operator} is not defined on {left_text}: no SIMD instruction divides integer lanes; read the lanes with v[i] and divide them one at a time"
            ),
        );
    } else if operator == "<<" || operator == ">>" {
        let shift = if operator == ">>" {
            "Simd.shiftRight"
        } else {
            "Simd.shiftLeft"
        };
        report_error(
            checker,
            pos,
            "E1250",
            &format!("{operator} is not defined on {left_text}; shift the lanes with {shift}"),
        );
    } else if matches!(operator, "&" | "|" | "^") {
        if is_float_vector(left_type) {
            report_error(
                checker,
                pos,
                "E1250",
                &format!(
                    "{operator} is not defined on {left_text}, whose lanes are floats; it takes integer vectors"
                ),
            );
        }
    } else if !matches!(operator, "+" | "-" | "*") {
        report_error(
            checker,
            pos,
            "E0219",
            &format!("unknown operator {operator}"),
        );
    }
    left_type.clone()
}

fn find_comparison(operator: &str) -> Option<usize> {
    COMPARISON_OPERATORS
        .iter()
        .position(|&item| item == operator)
}

pub(crate) fn check_vector_unary(
    checker: &mut Checker,
    pos: Pos,
    operator: &str,
    operand_type: &Type,
) {
    let text = type_string(checker, operand_type);
    if operator == "-" && is_unsigned_vector(operand_type) {
        report_error(
            checker,
            pos,
            "E0296",
            &format!("- cannot negate {text}, which is unsigned"),
        );
    } else if operator == "~" && is_float_vector(operand_type) {
        report_error(
            checker,
            pos,
            "E1250",
            &format!(
                "~ is not defined on {text}, whose lanes are floats; it takes integer vectors"
            ),
        );
    }
}

pub(crate) fn report_lane_count(checker: &mut Checker, pos: Pos, vector: &Type, count: i32) {
    if let Type::TVector(_, lanes) = vector
        && *lanes != count
    {
        let text = type_string(checker, vector);
        report_error(
            checker,
            pos,
            "E1253",
            &format!("{text} needs {lanes} lanes, found {count}"),
        );
    }
}

pub(crate) fn report_lane_write(checker: &mut Checker, pos: Pos, vector: &Type) {
    let text = type_string(checker, vector);
    report_error(
        checker,
        pos,
        "E1252",
        &format!(
            "a lane of {text} cannot be assigned, since a vector is a value; write `v = Simd.withLane(v, i, x)`"
        ),
    );
}
