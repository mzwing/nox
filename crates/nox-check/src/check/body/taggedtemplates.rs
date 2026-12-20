//! Tagged template literal checks (`check/taggedtemplates.nra`)

use std::sync::Arc;

use nox_syntax::arena::{AstArena, ExprId};
use nox_syntax::ast::{Arg, Decl, Expr, TemplatePart};

pub use crate::check::check::is_raw_parts;
use crate::check::check::{
    Checker, Walker, find_local, find_module_function, get_expression_id, get_expression_pos,
    get_local, intern_composite, report_error, type_string,
};
use crate::check::scopes::member_scope;
use crate::types::Type;

struct TagSignature {
    is_function: bool,
    parameters: Vec<Type>,
    mutables: Vec<bool>,
    text: String,
    result: Type,
}

/// Type-checks a tagged template call and returns its result type, or `None` when not a valid tag
pub fn check_tag(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    callee: ExprId,
    arguments: &[Arg],
    want: Option<&Type>,
) -> Option<Type> {
    let values = arguments[1].value;
    let mut is_failed = false;
    let mut failed_type = Type::TVoid;
    if let Some(place_type) = find_place_type(checker, arena, callee)
        && place_type == Type::TVoid
    {
        is_failed = true;
    } else if let Some(signature) = find_tag_signature(checker, arena, callee) {
        failed_type = signature.result.clone();
        if !is_tag_signature(checker, &signature) {
            report_error(
                checker,
                get_expression_pos(arena, callee),
                "E1201",
                &format!(
                    "a tag must be a function of (Array<string> or Template.Raw, Array<T>) with no mutable parameter, found {}",
                    signature.text
                ),
            );
            is_failed = true;
        }
    }
    if is_failed {
        if let Expr::ArrayLit { elements, .. } = &arena[values] {
            for &element in elements {
                walker.check_expression(checker, arena, element, None);
            }
        }
        return Some(want.cloned().unwrap_or(failed_type));
    }
    checker.tagged_values = get_expression_id(arena, values);
    None
}

fn find_tag_signature(checker: &Checker, arena: &AstArena, callee: ExprId) -> Option<TagSignature> {
    if let Some(place_type) = find_place_type(checker, arena, callee) {
        if place_type == Type::TVoid {
            return None;
        }
        return Some(describe_value_type(checker, &place_type));
    }
    match &arena[callee] {
        Expr::Ident { name, .. } => {
            if find_local(checker, name) >= 0 {
                return None;
            }
            let scope = &checker.scopes[checker.current];
            if let Some(&const_index) = scope.consts.get(name) {
                let info = &checker.consts[const_index];
                if let Some(declared) = &info.declared_type {
                    return Some(describe_value_type(checker, declared));
                }
                return info
                    .value_type
                    .as_ref()
                    .map(|value_type| describe_value_type(checker, value_type));
            }
            if let Some(&func_index) = scope.functions.get(name) {
                return Some(describe_function(checker, func_index));
            }
            None
        }
        Expr::FieldExpr { target, name, .. } => find_module_tag(checker, arena, *target, name),
        _ => None,
    }
}

fn find_place_type(checker: &Checker, arena: &AstArena, expression: ExprId) -> Option<Type> {
    if let Expr::Ident { name, .. } = &arena[expression] {
        let local = find_local(checker, name);
        if local >= 0 {
            return Some(get_local(checker, local).local_type.clone());
        }
        return None;
    }
    if let Expr::FieldExpr { target, name, .. } = &arena[expression]
        && let Some(Type::TStruct(struct_index)) = find_place_type(checker, arena, *target)
    {
        for field in &checker.structs[struct_index].fields {
            if field.name == *name {
                return Some(field.ty.clone());
            }
        }
    }
    None
}

fn find_module_tag(
    checker: &Checker,
    arena: &AstArena,
    target: ExprId,
    name: &str,
) -> Option<TagSignature> {
    let Expr::Ident { name: alias, .. } = &arena[target] else {
        return None;
    };
    if find_local(checker, alias) >= 0 {
        return None;
    }
    let path = checker.scopes[checker.current].modules.get(alias)?;
    let module_scope = member_scope(checker, path);
    if module_scope < 0 {
        return None;
    }
    let scope_info = &checker.scopes[module_scope];
    let &declaration_index = scope_info.exports.get(name)?;
    if let Decl::Func(func_decl) = &scope_info.declarations[declaration_index] {
        let func_index = find_module_function(checker, module_scope, func_decl);
        if func_index >= 0 {
            return Some(describe_function(checker, func_index));
        }
    }
    None
}

fn describe_function(checker: &Checker, func_index: i32) -> TagSignature {
    let func_info = &checker.functions[func_index];
    let mut parameters = Vec::with_capacity(func_info.declaration.parameters.len());
    let mut mutables = Vec::with_capacity(func_info.declaration.parameters.len());
    let mut texts = Vec::with_capacity(func_info.declaration.parameters.len());
    for param in &func_info.declaration.parameters {
        let param_type = &checker.param_types[param.id];
        parameters.push(param_type.clone());
        mutables.push(param.is_mutable);
        let type_text = type_string(checker, param_type);
        if param.is_mutable {
            texts.push(format!("mutable {type_text}"));
        } else {
            texts.push(type_text);
        }
    }
    let result_text = type_string(checker, &func_info.result);
    let result = if func_info.type_parameters.is_empty() {
        func_info.result.clone()
    } else {
        Type::TVoid
    };
    TagSignature {
        is_function: true,
        parameters,
        mutables,
        text: format!("({}) => {result_text}", texts.join(", ")),
        result,
    }
}

fn describe_value_type(checker: &Checker, value_type: &Type) -> TagSignature {
    let mut parameters = Vec::new();
    let mut mutables = Vec::new();
    let mut is_function = false;
    let mut result = Type::TVoid;
    if let Type::TFunc(func) = value_type {
        is_function = true;
        result = func.result.clone();
        parameters = func.parameters.to_vec();
        mutables.resize(parameters.len(), false);
    }
    TagSignature {
        is_function,
        parameters,
        mutables,
        text: type_string(checker, value_type),
        result,
    }
}

fn is_tag_signature(checker: &Checker, signature: &TagSignature) -> bool {
    if !signature.is_function || signature.parameters.len() != 2 {
        return false;
    }
    if signature.mutables.iter().any(|&is_mutable| is_mutable) {
        return false;
    }
    let parts_type = &signature.parameters[0];
    let is_string_array = matches!(parts_type, Type::TArray(element) if **element == Type::TStr);
    if !is_string_array && !is_raw_parts(checker, parts_type) {
        return false;
    }
    matches!(signature.parameters[1], Type::TArray(_))
}

/// Checks literal segments of a template expression against optional expected type `want`
pub fn check_template_parts(
    checker: &mut Checker,
    parts: &[TemplatePart],
    want: Option<&Type>,
) -> Type {
    if let Some(wanted) = want
        && is_raw_parts(checker, wanted)
    {
        return wanted.clone();
    }
    for part in parts {
        if let Err(error) = &part.decoded {
            report_error(checker, error.pos, error.code, &error.message);
            break;
        }
    }
    intern_composite(checker, Type::TArray(Arc::new(Type::TStr)))
}

/// Type-checks interpolated expressions inside a template literal
pub fn check_template_values(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    elements: &[ExprId],
    want: Option<&Type>,
) -> Type {
    checker.tagged_values = -1;
    let mut value_type = match want {
        Some(Type::TArray(element)) => Some((**element).clone()),
        _ => None,
    };
    let first = if value_type.is_none() {
        find_typed_value(arena, elements)
    } else {
        0
    };
    for step in 0..elements.len() {
        let index = if step == 0 {
            first
        } else if step <= first {
            step - 1
        } else {
            step
        };
        let element = elements[index];
        let errors_before = checker.errors.len();
        let found = walker.check_expression(checker, arena, element, value_type.as_ref());
        if found == Type::TVoid {
            if checker.errors.len() == errors_before {
                let hole = index + 1;
                report_error(
                    checker,
                    get_expression_pos(arena, element),
                    "E1202",
                    &format!(
                        "value {hole} of the tagged template is void; a value must have the tag's value type"
                    ),
                );
            }
            continue;
        }
        if let Some(expected) = &value_type {
            if found != *expected {
                let hole = index + 1;
                let found_text = type_string(checker, &found);
                let expected_text = type_string(checker, expected);
                report_error(
                    checker,
                    get_expression_pos(arena, element),
                    "E1202",
                    &format!(
                        "value {hole} of the tagged template is {found_text}, but the tag takes values of type {expected_text}; convert it inside the ${{}}"
                    ),
                );
            }
        } else {
            value_type = Some(found);
        }
    }
    if let Some(known) = value_type {
        return intern_composite(checker, Type::TArray(Arc::new(known)));
    }
    if let Some(wanted) = want {
        return wanted.clone();
    }
    intern_composite(checker, Type::TArray(Arc::new(Type::TStr)))
}

fn find_typed_value(arena: &AstArena, elements: &[ExprId]) -> usize {
    for (index, &element) in elements.iter().enumerate() {
        let needs_context = match &arena[element] {
            Expr::Ident { name, .. } => name == "None",
            Expr::ArrayLit { elements, .. } => elements.is_empty(),
            Expr::MapLit { data, .. } => data.keys.is_empty() && data.type_arguments.is_empty(),
            _ => false,
        };
        if !needs_context {
            return index;
        }
    }
    0
}
