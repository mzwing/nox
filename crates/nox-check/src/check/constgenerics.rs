//! Constant type parameters: `const N: int` on functions and structs (`check/constgenerics.nra`)

use std::fmt::Write as _;

use nox_syntax::arena::{AstArena, ExprId};
use nox_syntax::ast::{Expr, NodeId, TypeExpr};
use smol_str::SmolStr;

use crate::check::check::{
    BodyRef, Checker, get_ref, is_constant_parameter, report_error, set_ref, type_string,
};
use crate::types::{Type, type_keys};

pub(crate) fn mark_constant_parameters(
    checker: &mut Checker,
    parameters: &[i32],
    constants: &[SmolStr],
) {
    for &parameter in parameters {
        let name = &checker.parameters[parameter].name;
        if constants.iter().any(|constant| constant == name) {
            checker.parameters[parameter].is_constant = true;
        }
    }
}

#[must_use]
pub(crate) fn find_constant_parameter<'a>(checker: &'a Checker, name: &str) -> Option<&'a Type> {
    checker
        .environment
        .get(name)
        .filter(|bound| is_constant_parameter(checker, bound))
}

pub(crate) fn check_constant_name(checker: &mut Checker, node_id: NodeId, name: &str) -> bool {
    let Some(parameter) = find_constant_parameter(checker, name).cloned() else {
        return false;
    };
    if let Type::TConst(value) = parameter {
        set_ref(checker, node_id, BodyRef::ConstantParameter(value, false));
    } else {
        set_ref(checker, node_id, BodyRef::ConstantParameter(0, true));
    }
    true
}

#[must_use]
pub(crate) fn find_constant_value(checker: &Checker, node_id: NodeId) -> Option<i64> {
    if let BodyRef::ConstantParameter(value, false) = get_ref(checker, node_id) {
        Some(*value)
    } else {
        None
    }
}

#[must_use]
pub(crate) fn is_open_constant(checker: &Checker, arena: &AstArena, expr_id: ExprId) -> bool {
    if let Expr::Ident { id, .. } = &arena[expr_id] {
        matches!(get_ref(checker, *id), BodyRef::ConstantParameter(_, true))
    } else {
        false
    }
}

pub(crate) fn reject_constant_type(checker: &mut Checker, type_expr: &TypeExpr) -> bool {
    if type_expr.is_constant {
        report_error(
            checker,
            type_expr.pos,
            "E0993",
            &format!(
                "{} is a constant, not a type; only a constant type parameter takes it",
                type_expr.name
            ),
        );
        return true;
    }
    if !type_expr.arguments.is_empty() || type_expr.is_func || type_expr.is_tuple {
        return false;
    }
    if !type_expr.name.is_empty() && find_constant_parameter(checker, &type_expr.name).is_some() {
        report_error(
            checker,
            type_expr.pos,
            "E0993",
            &format!(
                "{} is a constant type parameter, not a type",
                type_expr.name
            ),
        );
        return true;
    }
    false
}

pub(crate) fn resolve_constant_argument(
    checker: &mut Checker,
    argument: &TypeExpr,
    parameter: i32,
) -> Type {
    let parameter_name = checker.parameters[parameter].name.clone();
    if argument.is_constant {
        if let Some(value) = parse_constant_text(&argument.name) {
            return Type::TConst(value);
        }
        report_error(
            checker,
            argument.pos,
            "E0993",
            &format!(
                "the constant {} for {parameter_name} does not fit an int",
                argument.name
            ),
        );
        return Type::TVoid;
    }
    let is_name = argument.arguments.is_empty()
        && !argument.is_func
        && !argument.is_tuple
        && argument.typeof_name.is_empty();
    if is_name && let Some(bound) = find_constant_parameter(checker, &argument.name) {
        return bound.clone();
    }
    let found = if is_name && !argument.name.is_empty() {
        format!("`{}`", argument.name)
    } else {
        "a type".to_owned()
    };
    report_error(
        checker,
        argument.pos,
        "E0993",
        &format!(
            "constant parameter {parameter_name} takes an integer literal or a constant parameter, found {found}"
        ),
    );
    Type::TVoid
}

pub(crate) fn note_instance_call(
    checker: &mut Checker,
    func_index: i32,
    type_arguments: &[Type],
    file: &str,
    line: i32,
    column: i32,
) {
    let key = format!("{func_index}|{}", type_keys(type_arguments));
    if !checker.instance_calls.contains_key(&key) {
        checker
            .instance_calls
            .insert(key, format!("{file}:{line}:{column}"));
    }
}

#[must_use]
pub(crate) fn describe_constant_operand(
    checker: &Checker,
    arena: &AstArena,
    operand: ExprId,
) -> String {
    let Expr::Ident { id, name, .. } = &arena[operand] else {
        return String::new();
    };
    let Some(value) = find_constant_value(checker, *id) else {
        return String::new();
    };
    let body = &checker.bodies[checker.body];
    let mut text = format!("; {name} is {value} in {}<", body.name);
    for (index, argument) in body.type_arguments.iter().enumerate() {
        if index > 0 {
            text.push_str(", ");
        }
        text.push_str(&type_string(checker, argument));
    }
    text.push('>');
    let key = format!(
        "{}|{}",
        checker.function_index,
        type_keys(&body.type_arguments)
    );
    if let Some(call) = checker.instance_calls.get(&key) {
        let _ = write!(text, ", called at {call}");
    }
    text
}

#[must_use]
pub(crate) fn describe_unknown_parameter(
    checker: &Checker,
    parameter: i32,
    owner: &str,
    usage: &str,
) -> String {
    let info = &checker.parameters[parameter];
    let name = &info.name;
    if !info.is_constant {
        return format!("cannot tell type parameter {name} of {owner} here; add a type annotation");
    }
    match usage {
        "literal" => format!(
            "cannot tell constant parameter {name} of {owner} here; write it, as in {owner}<3> {{ ... }}"
        ),
        "value" => format!(
            "cannot tell constant parameter {name} of {owner} here; a function with a constant parameter cannot be a value"
        ),
        _ => format!(
            "cannot tell constant parameter {name} of {owner} here; write it, as in {owner}<3>(...)"
        ),
    }
}

fn parse_constant_text(text: &str) -> Option<i64> {
    let cleaned = text.replace('_', "");
    let (negative, mut digits) = cleaned
        .strip_prefix('-')
        .map_or((false, cleaned.as_str()), |rest| (true, rest));
    let radix = if digits.starts_with("0x") || digits.starts_with("0X") {
        digits = &digits[2..];
        16
    } else if digits.starts_with("0b") || digits.starts_with("0B") {
        digits = &digits[2..];
        2
    } else if digits.starts_with("0o") || digits.starts_with("0O") {
        digits = &digits[2..];
        8
    } else if digits.len() >= 2 && digits.starts_with('0') {
        digits = &digits[1..];
        8
    } else {
        10
    };
    if negative {
        let signed = format!("-{digits}");
        i64::from_str_radix(&signed, radix).ok()
    } else {
        i64::from_str_radix(digits, radix).ok()
    }
}
