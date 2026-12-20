//! Checks for `copy(x)` and shared value tracking (`std/stdcopy.nra`)

use nox_syntax::arena::{AstArena, ExprId};
use nox_syntax::ast::{Arg, Expr, NodeId, Pos};
use nox_syntax::fixes::{Fix, create_edit, create_fix, move_column};
use nox_syntax::lexer::{TokenKind, lex};

use crate::check::check::{
    BodyRef, Checker, Walker, get_ref, report_error, report_error_fix, set_ref, type_string,
};
use crate::collections::Set;
use crate::types::{Type, type_key};

#[expect(
    clippy::too_many_arguments,
    reason = "checks copy(...) call with arena-allocated arguments"
)]
pub(crate) fn check_copy_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    node_id: NodeId,
    callee_pos: Pos,
    arguments: &[Arg],
    builtin: i32,
    want: Option<&Type>,
) -> Type {
    set_ref(checker, node_id, BodyRef::Builtin(builtin));
    if arguments.len() != 1 {
        report_error(
            checker,
            callee_pos,
            "E0975",
            &format!("copy takes one argument, found {}", arguments.len()),
        );
        for argument in arguments {
            drop(walker.check_expression(checker, arena, argument.value, None));
        }
        return Type::TVoid;
    }
    let argument = &arguments[0];
    if argument.is_mutable {
        report_error(
            checker,
            argument.pos,
            "E0975",
            "copy does not change its argument; remove `mutable`",
        );
    }
    let value_type = walker.check_expression(checker, arena, argument.value, want);
    if value_type != Type::TVoid
        && !is_checking_instance(checker)
        && (!can_share_type(checker, &value_type) || matches!(value_type, Type::TDynamic(_)))
    {
        let shown = type_string(checker, &value_type);
        let fixes = build_remove_fix(checker, arena, node_id, callee_pos, argument.value);
        report_error_fix(
            checker,
            callee_pos,
            "E0975",
            fixes,
            &format!(
                "copy of {shown} copies nothing: a value of this type is never changed in place; remove the call"
            ),
        );
    }
    value_type
}

/// Reports whether a write changes a value of `ty` in place
#[must_use]
pub(crate) fn is_copy_tracked(checker: &Checker, ty: &Type) -> bool {
    match ty {
        Type::TStruct(index) => {
            !checker.structs[*index].tuple
                || checker.structs[*index]
                    .arguments
                    .iter()
                    .any(|argument| is_copy_tracked(checker, argument))
        }
        Type::TArray(_)
        | Type::TFixedArray(_)
        | Type::TBox(_)
        | Type::TMap(_)
        | Type::TStringBuilder
        | Type::TGenerator(_)
        | Type::TAsync(_)
        | Type::TAsyncGenerator(_)
        | Type::TParam(_) => true,
        Type::TDistinct(index) => checker.distincts[*index]
            .base
            .as_ref()
            .is_some_and(|base| is_copy_tracked(checker, base)),
        _ => false,
    }
}

fn is_checking_instance(checker: &Checker) -> bool {
    checker
        .environment
        .values()
        .any(|bound| !matches!(bound, Type::TParam(_)))
}

/// Reports whether a value of `ty` can share a copy-tracked payload
#[must_use]
pub(crate) fn can_share_type(checker: &Checker, ty: &Type) -> bool {
    let mut visited = Set::default();
    can_share_visiting(checker, ty, &mut visited)
}

fn can_share_visiting(checker: &Checker, ty: &Type, visited: &mut Set<String>) -> bool {
    if is_copy_tracked(checker, ty) || matches!(ty, Type::TDynamic(_)) {
        return true;
    }
    if let Type::TEnum(index) = ty {
        let type_name = type_key(ty);
        if !visited.insert(type_name) {
            return false;
        }
        for variant in &checker.enums[*index].variants {
            for field in &variant.fields {
                if can_share_visiting(checker, &field.ty, visited) {
                    return true;
                }
            }
        }
    }
    false
}

#[must_use]
pub(crate) fn build_constant_hint(
    checker: &Checker,
    scope: i32,
    name: &str,
    text: &str,
    whole: bool,
) -> String {
    if !whole
        && let Some(ty) = find_constant_type(checker, scope, name)
        && is_copy_tracked(checker, ty)
    {
        return format!(" with `copy({text})`");
    }
    format!(", as in `let {} = {text}`", build_local_name(name))
}

fn find_constant_type<'a>(checker: &'a Checker, scope: i32, name: &str) -> Option<&'a Type> {
    for constant in &checker.consts {
        if constant.scope == scope && constant.name == name {
            return constant
                .declared_type
                .as_ref()
                .or(constant.value_type.as_ref());
        }
    }
    None
}

fn build_local_name(name: &str) -> String {
    let has_lower = name.chars().any(|ch| ch.is_ascii_lowercase());
    let local = if has_lower {
        lower_leading_capitals(name)
    } else {
        build_camel_case(name)
    };
    if local.is_empty() || local == name {
        return format!("{name}Copy");
    }
    if is_keyword_name(&local) {
        return format!("{local}Copy");
    }
    local
}

fn lower_leading_capitals(name: &str) -> String {
    let characters: Vec<char> = name.chars().collect();
    let mut end = characters
        .iter()
        .take_while(|ch| ch.is_ascii_uppercase())
        .count();
    if end > 1 && end < characters.len() {
        end -= 1;
    }
    let mut out = String::with_capacity(name.len());
    for (index, character) in characters.into_iter().enumerate() {
        if index < end && character.is_ascii_uppercase() {
            out.push(character.to_ascii_lowercase());
        } else {
            out.push(character);
        }
    }
    out
}

fn build_camel_case(name: &str) -> String {
    let mut out = String::with_capacity(name.len());
    let mut upper_next = false;
    for character in name.chars() {
        if character == '_' {
            upper_next = !out.is_empty();
        } else if character.is_ascii_uppercase() && !upper_next {
            out.push(character.to_ascii_lowercase());
        } else {
            out.push(character);
            upper_next = false;
        }
    }
    out
}

fn is_keyword_name(name: &str) -> bool {
    lex(name).is_ok_and(|tokens| {
        tokens
            .first()
            .is_some_and(|tok| tok.kind == TokenKind::TokKeyword)
    })
}

#[must_use]
pub(crate) fn is_copy_call(checker: &Checker, arena: &AstArena, expression: ExprId) -> bool {
    if let Expr::CallExpr { id, .. } = &arena[expression]
        && let BodyRef::Builtin(index) = get_ref(checker, *id)
    {
        let builtin = &checker.registry.functions[*index];
        return builtin.module.is_empty() && builtin.key == "copy";
    }
    false
}

fn build_remove_fix(
    checker: &Checker,
    arena: &AstArena,
    node_id: NodeId,
    callee_pos: Pos,
    value: ExprId,
) -> Vec<Fix> {
    let scope = &checker.scopes[checker.current];
    if !scope.is_source || scope.facts.source.is_empty() {
        return Vec::new();
    }
    let Some(&end) = scope.facts.call_ends.get(&node_id) else {
        return Vec::new();
    };
    if callee_pos.line != end.line || end.line < 1 {
        return Vec::new();
    }
    let Ok(line_index) = usize::try_from(end.line - 1) else {
        return Vec::new();
    };
    let Some(line) = scope.facts.source.split('\n').nth(line_index) else {
        return Vec::new();
    };
    let characters: Vec<char> = line.chars().collect();
    let Ok(open_index) = usize::try_from(callee_pos.column + 3) else {
        return Vec::new();
    };
    let Ok(close_index) = usize::try_from(end.column - 2) else {
        return Vec::new();
    };
    if close_index <= open_index + 1 || close_index >= characters.len() {
        return Vec::new();
    }
    let before = characters[close_index - 1];
    if characters[open_index] != '('
        || characters[close_index] != ')'
        || before == ','
        || before == ' '
    {
        return Vec::new();
    }

    let open = move_column(callee_pos, 4);
    if !is_primary(&arena[value]) {
        return vec![create_fix(
            "remove the copy call",
            vec![create_edit(callee_pos, open, "")],
        )];
    }
    vec![create_fix(
        "remove the copy call",
        vec![
            create_edit(callee_pos, move_column(open, 1), ""),
            create_edit(move_column(end, -1), end, ""),
        ],
    )]
}

const fn is_primary(expression: &Expr) -> bool {
    matches!(
        expression,
        Expr::IntLit { .. }
            | Expr::FloatLit { .. }
            | Expr::StringLit { .. }
            | Expr::CharLit { .. }
            | Expr::BoolLit { .. }
            | Expr::TemplateLit { .. }
            | Expr::Ident { .. }
            | Expr::FieldExpr { .. }
            | Expr::IndexExpr { .. }
            | Expr::CallExpr { .. }
            | Expr::ArrayLit { .. }
    )
}
