//! Standard library functions used as first-class function values (`std/stdvalues.nra`)

use std::fmt::Write as _;
use std::sync::Arc;

use nox_syntax::ast::{NodeId, Pos};

use crate::check::check::{BodyRef, Checker, intern_composite, report_error, set_ref};
use crate::std::builtins::StdFunc;
use crate::std::stdtypes::std_type;
use crate::types::{FuncType, Type};

fn find_value_obstacle(builtin: &StdFunc) -> &'static str {
    if !builtin.check.is_empty() && builtin.check != "fixed" {
        return "its parameter and result types depend on the call";
    }
    if builtin.mutables.iter().any(|&is_mutable| is_mutable) {
        return "it has a mutable parameter";
    }
    if !builtin.callbacks.is_empty() {
        return "it takes a function that it calls";
    }
    ""
}

fn write_arrow_hint(builtin: &StdFunc, shown: &str) -> String {
    let count = builtin.parameters.len();
    let names: Vec<String> = if count == 0 {
        vec!["items".to_owned()]
    } else if count == 1 {
        vec!["value".to_owned()]
    } else {
        (0..count).map(|index| format!("value{index}")).collect()
    };
    let mut marked = Vec::with_capacity(names.len());
    let mut passed = Vec::with_capacity(names.len());
    for (index, name) in names.iter().enumerate() {
        if builtin.mutables.get(index).copied().unwrap_or(false) {
            marked.push(format!("mutable {name}"));
            passed.push(format!("mutable {name}"));
        } else {
            marked.push(name.clone());
            passed.push(name.clone());
        }
    }
    let mut out = String::new();
    let _ = write!(
        out,
        "({}) => {shown}({})",
        marked.join(", "),
        passed.join(", ")
    );
    out
}

pub(crate) fn check_prelude_function_value(
    checker: &mut Checker,
    pos: Pos,
    name: &str,
    builtin_index: i32,
) -> Type {
    let builtin = &checker.registry.functions[builtin_index];
    let hint = write_arrow_hint(builtin, name);
    report_error(
        checker,
        pos,
        "E1013",
        &format!(
            "{name} cannot be used as a value: it is a prelude function; wrap it in an arrow function, such as `{hint}`"
        ),
    );
    Type::TVoid
}

pub(crate) fn check_std_function_value(
    checker: &mut Checker,
    node_id: NodeId,
    pos: Pos,
    shown: &str,
    builtin_index: i32,
) -> Type {
    let builtin = checker.registry.functions[builtin_index].clone();
    let obstacle = find_value_obstacle(&builtin);
    if !obstacle.is_empty() {
        let hint = write_arrow_hint(&builtin, shown);
        report_error(
            checker,
            pos,
            "E1013",
            &format!(
                "{shown} cannot be used as a value: {obstacle}; wrap it in an arrow function, such as `{hint}`"
            ),
        );
        return Type::TVoid;
    }
    let parameters: Vec<Type> = builtin
        .parameters
        .iter()
        .map(|text| std_type(checker, text))
        .collect();
    let result = if builtin.result.is_empty() {
        Type::TVoid
    } else {
        std_type(checker, &builtin.result)
    };
    set_ref(checker, node_id, BodyRef::Builtin(builtin_index));
    intern_composite(
        checker,
        Type::TFunc(Arc::new(FuncType {
            parameters: parameters.into_boxed_slice(),
            result,
            effects: Box::default(),
            binder: -1,
            shared: -1,
        })),
    )
}
