//! Map, tuple, and spread literals and map indexing (`syntax/literals.nra`)

use std::sync::Arc;

use nox_syntax::arena::{AstArena, ExprId};
use nox_syntax::ast::{Expr, FieldInit, NodeId, Pos, TypeExpr};
use nox_syntax::parser::quote_go;
use smol_str::SmolStr;

use crate::check::body::exprs::{
    check_expression, describe_type, expect_type, find_field, is_hidden_struct,
};
use crate::check::check::{
    Checker, Walker, check_map_key, get_expression_pos, intern_composite, lookup_generic,
    report_error, type_string,
};
use crate::check::resolve::{find_tuple_type, instantiate, resolve_type};
use crate::collections::Set;
use crate::types::Type;

/// Type-checks a map literal expression and validates its key and value types
pub fn check_map_literal(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    expr_id: ExprId,
    want: Option<&Type>,
) -> Type {
    if let Expr::MapLit { pos, data, .. } = &arena[expr_id] {
        return check_map_entries(
            checker,
            walker,
            arena,
            *pos,
            &data.type_arguments,
            &data.keys,
            &data.values,
            want,
        );
    }
    Type::TVoid
}

#[expect(
    clippy::too_many_arguments,
    reason = "map literal checking takes arena, span, type args, keys, values, and expected type"
)]
fn check_map_entries(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    type_arguments: &[TypeExpr],
    keys: &[ExprId],
    values: &[ExprId],
    want: Option<&Type>,
) -> Type {
    let (mut key_type, mut value_type) = match want {
        Some(Type::TMap(wanted_pair)) => (Some(wanted_pair.0.clone()), Some(wanted_pair.1.clone())),
        _ => (None, None),
    };
    if !type_arguments.is_empty() {
        let written = TypeExpr {
            pos,
            name: SmolStr::new_static("Map"),
            arguments: type_arguments.to_vec(),
            ..TypeExpr::default()
        };
        let literal_type = resolve_type(checker, &written);
        if let Type::TMap(literal_pair) = &literal_type {
            if let Some(wanted @ Type::TMap(_)) = want
                && *wanted != literal_type
            {
                let message = format!(
                    "the type arguments make {}, but the expected type is {}",
                    type_string(checker, &literal_type),
                    type_string(checker, wanted)
                );
                report_error(checker, pos, "E0237", &message);
                return wanted.clone();
            }
            key_type = Some(literal_pair.0.clone());
            value_type = Some(literal_pair.1.clone());
        } else {
            return want.cloned().unwrap_or(Type::TVoid);
        }
    }

    for (&key, &value) in keys.iter().zip(values) {
        let found_key = check_expression(checker, walker, arena, key, key_type.as_ref());
        if key_type.is_none() {
            key_type = Some(found_key.clone());
        }
        expect_type(
            checker,
            get_expression_pos(arena, key),
            key_type.as_ref(),
            &found_key,
        );
        let found_value = check_expression(checker, walker, arena, value, value_type.as_ref());
        if value_type.is_none() {
            value_type = Some(found_value.clone());
        }
        expect_type(
            checker,
            get_expression_pos(arena, value),
            value_type.as_ref(),
            &found_value,
        );
    }
    if let (Some(final_key), Some(final_value)) = (key_type, value_type) {
        if type_arguments.is_empty() {
            check_map_key(checker, pos, final_key.clone());
        }
        return intern_composite(checker, Type::TMap(Arc::new((final_key, final_value))));
    }
    report_error(
        checker,
        pos,
        "E0901",
        "the type of Map {} is unknown; add a type annotation",
    );
    Type::TVoid
}

/// Type-checks indexing into a `Map` expression
pub fn check_map_index(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    node_id: NodeId,
    index: ExprId,
    map_key: &Type,
    map_value: &Type,
) -> Type {
    let found = check_expression(checker, walker, arena, index, Some(map_key));
    expect_type(
        checker,
        get_expression_pos(arena, index),
        Some(map_key),
        &found,
    );
    if node_id == checker.assigning_id {
        return map_value.clone();
    }
    lookup_generic(checker, "Option").map_or(Type::TVoid, |option| {
        instantiate(checker, option, vec![map_value.clone()])
    })
}

/// Type-checks a tuple literal expression and returns its tuple type
pub fn check_tuple(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    elements: &[ExprId],
    want: Option<&Type>,
) -> Type {
    if elements.len() < 2 {
        report_error(
            checker,
            pos,
            "E0719",
            &format!(
                "a tuple needs at least two elements, found {}",
                elements.len()
            ),
        );
        for &element in elements {
            check_expression(checker, walker, arena, element, None);
        }
        return Type::TVoid;
    }

    let wanted_index = if let Some(Type::TStruct(index)) = want
        && checker.structs[*index].tuple
        && checker.structs[*index].fields.len() == elements.len()
    {
        *index
    } else {
        -1
    };
    let mut element_types = Vec::with_capacity(elements.len());
    for (position, &element) in elements.iter().enumerate() {
        let element_want = if wanted_index >= 0 {
            Some(checker.structs[wanted_index].fields[position].ty.clone())
        } else {
            None
        };
        let mut found = check_expression(checker, walker, arena, element, element_want.as_ref());
        if let Some(expected) = element_want {
            expect_type(
                checker,
                get_expression_pos(arena, element),
                Some(&expected),
                &found,
            );
            found = expected;
        }
        element_types.push(found);
    }
    find_tuple_type(checker, element_types)
}

/// Type-checks a struct literal with spread syntax (`Type { ...base, field }`)
#[expect(
    clippy::too_many_arguments,
    reason = "spread literal checking takes arena, span, type name, field overrides, spread, and expected type"
)]
pub fn check_spread(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    type_name: &str,
    fields: &[FieldInit],
    spread: ExprId,
    want: Option<&Type>,
) -> Type {
    let mut named = None;
    let mut generic_index = -1;
    if !type_name.is_empty() {
        let scope = &checker.scopes[checker.current];
        if let Some(&generic) = scope.generics.get(type_name)
            && checker.generics[generic].is_struct
        {
            generic_index = generic;
        }
        if generic_index < 0 {
            if let Some(&Type::TStruct(struct_index)) = scope.types.get(type_name) {
                named = Some(Type::TStruct(struct_index));
            } else {
                report_error(
                    checker,
                    pos,
                    "E0221",
                    &format!("{} is not a struct", quote_go(type_name)),
                );
                return Type::TVoid;
            }
        }
    }
    let hint = named.as_ref().or(want);
    let spread_pos = get_expression_pos(arena, spread);
    let spread_type = check_expression(checker, walker, arena, spread, hint);
    let spread_index = if let Type::TStruct(index) = spread_type
        && !checker.structs[index].tuple
    {
        index
    } else {
        let message = format!(
            "a spread needs a struct value, found {}",
            type_string(checker, &spread_type)
        );
        report_error(checker, spread_pos, "E0716", &message);
        return Type::TVoid;
    };
    if is_hidden_struct(checker, spread_index) {
        let message = format!(
            "cannot spread {}: it is an opaque struct of module {}",
            type_string(checker, &spread_type),
            quote_go(&checker.structs[spread_index].module)
        );
        report_error(checker, spread_pos, "E0236", &message);
    }

    let target = if generic_index >= 0 {
        let struct_info = &checker.structs[spread_index];
        let generic_info = &checker.generics[generic_index];
        if struct_info.name != generic_info.name || struct_info.module != generic_info.module {
            let message = format!(
                "cannot spread {} into a {type_name} literal; the spread must have the literal's type",
                type_string(checker, &spread_type)
            );
            report_error(checker, spread_pos, "E0717", &message);
            return Type::TVoid;
        }
        None
    } else {
        hint.cloned()
    };
    if let Some(target_type @ Type::TStruct(_)) = target
        && target_type != spread_type
    {
        let message = format!(
            "cannot spread {} into a {} literal; the spread must have the literal's type",
            describe_type(checker, &spread_type, &target_type),
            describe_type(checker, &target_type, &spread_type)
        );
        report_error(checker, spread_pos, "E0717", &message);
        return target_type;
    }

    let struct_fields = checker.structs[spread_index].fields.clone();
    let struct_text = type_string(checker, &spread_type);
    let mut seen = Set::default();
    for field in fields {
        let field_index = find_field(&struct_fields, &field.name);
        let Ok(field_slot) = usize::try_from(field_index) else {
            report_error(
                checker,
                field.pos,
                "E0204",
                &format!(
                    "struct {struct_text} has no field {}",
                    quote_go(&field.name)
                ),
            );
            check_expression(checker, walker, arena, field.value, None);
            continue;
        };
        if !seen.insert(field.name.clone()) {
            report_error(
                checker,
                field.pos,
                "E0223",
                &format!("field {} is given twice", quote_go(&field.name)),
            );
        }
        let field_type = &struct_fields[field_slot].ty;
        let value_type = check_expression(checker, walker, arena, field.value, Some(field_type));
        expect_type(
            checker,
            get_expression_pos(arena, field.value),
            Some(field_type),
            &value_type,
        );
    }
    spread_type
}
