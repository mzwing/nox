//! Hover and `type-of` / `hovers` query answers (`tools/query.nra`)

use nox_check::check::analysis::effects::{self, EffectState};
use nox_check::check::check::{self, BodyRef, Checker};
use nox_check::check::typeuses;
use nox_check::types::Type;
use nox_syntax::arena::AstArena;
use nox_syntax::ast::{Decl, Expr, FuncDecl, Pos, TypeExpr};
use rustc_hash::FxHashMap;
use smol_str::SmolStr;

use crate::query::{self, ModuleView};
use crate::query_json::{self, Location};
use crate::signature;
use crate::sites::{self, Site, SiteKind};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct HoverItem {
    pub(crate) line: i32,
    pub(crate) column: i32,
    pub(crate) length: i32,
    pub(crate) text: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct HoverDiagnostic {
    pub(crate) line: i32,
    pub(crate) column: i32,
    pub(crate) length: i32,
    pub(crate) code: String,
    pub(crate) message: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct TypeAnswer {
    pub(crate) location: Location,
    pub(crate) type_text: String,
    pub(crate) effects: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum TypeAt {
    Found(TypeAnswer),
    Nothing,
}

fn find_exact_token_index(view: &ModuleView<'_>, pos: Pos) -> Option<usize> {
    let tokens = &view.module.parsed.tokens;
    let index = tokens.partition_point(|token| (token.line, token.column) < (pos.line, pos.column));
    let token = tokens.get(index)?;
    (token.line == pos.line && token.column == pos.column).then_some(index)
}

#[must_use]
pub(crate) fn find_token_length(view: &ModuleView<'_>, pos: Pos) -> i32 {
    if let Some(index) = find_exact_token_index(view, pos) {
        let token = &view.module.parsed.tokens[index];
        if token.end_line == token.line {
            return (token.end_column - token.column).max(1);
        }
    }
    1
}

fn write_function_type(
    checker: &Checker,
    arena: &AstArena,
    declaration: &FuncDecl,
    result: &Type,
) -> String {
    let shared = check::find_shared_parameter(declaration);
    let mut parts = Vec::with_capacity(declaration.parameters.len());
    for (index, parameter) in declaration.parameters.iter().enumerate() {
        let written = write_local_type(
            checker,
            &checker.param_types[parameter.id],
            parameter.ty.as_ref(),
        );
        if let Some(default) = parameter.default {
            parts.push(format!(
                "{}: {written} = {}",
                parameter.name,
                signature::write_default_value(arena, default)
            ));
        } else if i32::try_from(index).ok() == Some(shared) {
            parts.push(format!("{}: {written}", parameter.name));
        } else {
            parts.push(written);
        }
    }
    let mut result_text = write_local_type(checker, result, declaration.result.as_ref());
    if let Ok(shared_idx) = usize::try_from(shared)
        && let Some(param) = declaration.parameters.get(shared_idx)
    {
        let marker = format!(" from {}", param.name);
        if !result_text.ends_with(&marker) {
            result_text.push_str(&marker);
        }
    }
    format!("({}) => {result_text}", parts.join(", "))
}

fn find_effect_names(
    checker: &Checker,
    effects: &EffectState,
    body_ref: &BodyRef,
    declaration: &FuncDecl,
) -> Vec<SmolStr> {
    if declaration.exported && !declaration.generator {
        let mut names = declaration.effects.clone();
        names.sort();
        return names;
    }
    if !effects.function_keys.is_empty()
        && let Some(found) = effects::find_ref_effects(checker, effects, body_ref)
    {
        return found;
    }
    Vec::new()
}

fn describe_callable(
    checker: &Checker,
    effects: &EffectState,
    body_ref: &BodyRef,
) -> Option<(String, Vec<String>)> {
    let (arena, declaration, result) = match body_ref {
        BodyRef::Function(index) => {
            let info = &checker.functions[*index];
            (
                &checker.scopes[info.scope].arena,
                &info.declaration,
                &info.result,
            )
        }
        BodyRef::Implementation(block, index) => {
            let imp = &checker.implementations[*block];
            let info = &imp.functions[usize::try_from(*index).unwrap_or(0)];
            (
                &checker.scopes[imp.scope].arena,
                &info.declaration,
                &info.result,
            )
        }
        _ => return None,
    };
    let names = find_effect_names(checker, effects, body_ref, declaration);
    Some((
        format!(
            "{}{}",
            write_function_type(checker, arena, declaration, result),
            typeuses::write_type_uses(&names)
        ),
        Vec::new(),
    ))
}

fn needs_written_type(ty: &TypeExpr) -> bool {
    if !ty.effects.is_empty() || !ty.result_from.is_empty() {
        return true;
    }
    if ty.arguments.iter().any(needs_written_type) {
        return true;
    }
    ty.result.as_deref().is_some_and(needs_written_type)
}

fn write_local_type(checker: &Checker, ty: &Type, annotation: Option<&TypeExpr>) -> String {
    if let Some(written) = annotation
        && needs_written_type(written)
    {
        return signature::write_type(written);
    }
    check::type_string(checker, ty)
}

fn find_local_annotation<'a>(
    checker: &Checker,
    view: &'a ModuleView<'_>,
    body_index: i32,
    local_index: i32,
) -> Option<&'a TypeExpr> {
    let body = &checker.bodies[body_index];
    for site in view.sites.iter() {
        if site.kind != SiteKind::LocalSite || site.annotation.is_none() {
            continue;
        }
        let slot = check::find_body_slot(body, site.node_id);
        if slot >= 0 && body.declared[slot] == local_index {
            return site.annotation.as_deref();
        }
    }
    None
}

fn describe_variant(checker: &Checker, enum_index: i32, variant_index: i32) -> String {
    let variant = &checker.enums[enum_index].variants[usize::try_from(variant_index).unwrap_or(0)];
    let head = format!(
        "{}.{}",
        check::type_string(checker, &Type::TEnum(enum_index)),
        variant.name
    );
    if variant.fields.is_empty() {
        return head;
    }
    let fields: Vec<String> = variant
        .fields
        .iter()
        .map(|field| format!("{}: {}", field.name, check::type_string(checker, &field.ty)))
        .collect();
    format!("{head}({})", fields.join(", "))
}

fn describe_builtin(checker: &Checker, path: &str, name: &str) -> String {
    let builtin_index = if path.is_empty() {
        checker.registry.prelude.get(name).copied()
    } else {
        checker
            .registry
            .modules
            .get(path)
            .and_then(|module| module.functions.get(name).copied())
    };
    let Some(index) = builtin_index else {
        return String::new();
    };
    let builtin = &checker.registry.functions[index];
    if builtin.result.is_empty() {
        return String::new();
    }
    let mut used = builtin.effects.clone();
    used.sort();
    let params: Vec<&str> = builtin.parameters.iter().map(SmolStr::as_str).collect();
    format!(
        "({}) => {}{}",
        params.join(", "),
        builtin.result,
        typeuses::write_type_uses(&used)
    )
}

fn describe_member(checker: &Checker, effects: &EffectState, path: &str, name: &str) -> String {
    for (function_index, info) in checker.functions.iter().enumerate() {
        if info.module == path
            && info.name == name
            && info.self_type.is_none()
            && let Ok(index) = i32::try_from(function_index)
            && let Some((text, _)) = describe_callable(checker, effects, &BodyRef::Function(index))
        {
            return text;
        }
    }
    for (const_index, info) in checker.consts.iter().enumerate() {
        if info.module == path
            && info.name == name
            && let Ok(index) = i32::try_from(const_index)
        {
            return query::find_const_type(checker, index);
        }
    }
    for info in &checker.structs {
        if info.module == path && info.name == name && !info.tuple {
            return format!("struct {name}");
        }
    }
    for info in &checker.enums {
        if info.module == path && info.name == name {
            return format!("enum {name}");
        }
    }
    describe_builtin(checker, path, name)
}

fn find_builtin_callee(checker: &Checker, view: &ModuleView<'_>, name: &str) -> String {
    for declaration in view.module.imports.iter() {
        for imported in &declaration.names {
            if imported.local == name {
                return describe_builtin(checker, &declaration.path, &imported.name);
            }
        }
    }
    describe_builtin(checker, "", name)
}

fn find_module_alias_path<'a>(view: &'a ModuleView<'_>, name: &str) -> &'a str {
    view.module
        .imports
        .iter()
        .find(|decl| decl.alias == name)
        .map_or("", |decl| decl.path.as_str())
}

fn find_alias_use_path<'a>(
    checker: &Checker,
    view: &'a ModuleView<'_>,
    ident_id: i32,
    name: &str,
) -> &'a str {
    if let Some(body_index) = query::find_node_body(view, ident_id) {
        let body = &checker.bodies[body_index];
        let slot = check::find_body_slot(body, ident_id);
        if slot >= 0 && matches!(body.refs[slot], BodyRef::Local(_)) {
            return "";
        }
    }
    find_module_alias_path(view, name)
}

fn describe_module_use(
    checker: &Checker,
    effects: &EffectState,
    view: &ModuleView<'_>,
    site: &Site,
) -> Option<String> {
    let arena = &view.module.parsed.ast.arena;
    let expr = &arena[site.expression?];
    if let Expr::Ident { id, name, .. } = expr {
        if site.kind == SiteKind::ExpressionSite {
            let path = find_alias_use_path(checker, view, *id, name);
            if !path.is_empty() {
                return Some(format!("module {path}"));
            }
        }
        return None;
    }
    let target = match expr {
        Expr::FieldExpr { target, .. } if site.kind == SiteKind::ExpressionSite => Some(*target),
        Expr::CallExpr { data, .. } if site.kind == SiteKind::CalleeSite => {
            match &arena[data.callee] {
                Expr::FieldExpr { target, .. } => Some(*target),
                _ => None,
            }
        }
        _ => None,
    };
    if let Some(target_id) = target
        && let Expr::Ident {
            id, name: alias, ..
        } = &arena[target_id]
    {
        let path = find_alias_use_path(checker, view, *id, alias);
        if !path.is_empty() {
            let text = describe_member(checker, effects, path, &site.name);
            if !text.is_empty() {
                return Some(text);
            }
        }
    }
    None
}

fn find_struct_literal_index(checker: &Checker, view: &ModuleView<'_>, site: &Site) -> Option<i32> {
    let body_index = query::find_node_body(view, site.node_id)?;
    let body = &checker.bodies[body_index];
    let slot = check::find_body_slot(body, site.node_id);
    if slot < 0 {
        return None;
    }
    match body.types[slot] {
        Some(Type::TStruct(struct_index)) => Some(struct_index),
        _ => None,
    }
}

fn describe_struct_literal(checker: &Checker, struct_index: i32, written_name: &str) -> String {
    let declared_name = check::type_string(checker, &Type::TStruct(struct_index));
    if written_name == declared_name {
        format!("struct {declared_name}")
    } else {
        format!("struct {declared_name} as {written_name}")
    }
}

fn describe_struct_field(checker: &Checker, struct_index: i32, name: &str) -> String {
    for declared in &checker.structs[struct_index].fields {
        if declared.name == name {
            return format!("{name}: {}", check::type_string(checker, &declared.ty));
        }
    }
    String::new()
}

fn describe_declaration(
    checker: &Checker,
    effects: &EffectState,
    view: &ModuleView<'_>,
    site: &Site,
) -> Option<(String, Vec<String>)> {
    let Ok(decl_index) = usize::try_from(site.declaration) else {
        return None;
    };
    let declaration = &view.module.parsed.ast.declarations[decl_index];
    match declaration {
        Decl::Func(func_decl) => {
            let index = query::find_function_index(checker, &view.module.path, func_decl.pos)?;
            describe_callable(checker, effects, &BodyRef::Function(index))
        }
        Decl::Const(const_decl) => {
            let index = query::find_const_index(checker, &view.module.path, const_decl.pos)?;
            Some((query::find_const_type(checker, index), Vec::new()))
        }
        _ => None,
    }
}

fn to_strings(names: Vec<SmolStr>) -> Vec<String> {
    names.into_iter().map(|s| s.to_string()).collect()
}

fn expression_effect_names(
    checker: &Checker,
    effects: &EffectState,
    effects_known: bool,
    body_index: i32,
    arena: &AstArena,
    expression: Option<nox_syntax::arena::ExprId>,
) -> Vec<String> {
    if effects_known && let Some(expr_id) = expression {
        to_strings(effects::find_expression_effects(
            checker, effects, body_index, arena, expr_id,
        ))
    } else {
        Vec::new()
    }
}

fn describe_site(
    checker: &Checker,
    effects: &EffectState,
    effects_known: bool,
    view: &ModuleView<'_>,
    site: &Site,
) -> Option<(String, Vec<String>)> {
    if site.kind == SiteKind::DeclarationSite {
        return describe_declaration(checker, effects, view, site);
    }
    if let Some(module_text) = describe_module_use(checker, effects, view, site) {
        return Some((module_text, Vec::new()));
    }
    let body_index = query::find_node_body(view, site.node_id)?;
    let slot = check::find_body_slot(&checker.bodies[body_index], site.node_id);
    if slot < 0 {
        return None;
    }
    let body_ref = checker.bodies[body_index].refs[slot].clone();
    let node_type = checker.bodies[body_index].types[slot].clone();
    if let BodyRef::Constructor(enum_index, variant_index) = body_ref
        && !site.name.is_empty()
    {
        return Some((
            describe_variant(checker, enum_index, variant_index),
            Vec::new(),
        ));
    }
    let arena = &view.module.parsed.ast.arena;
    let expression = site.expression.map(|expr_id| &arena[expr_id]);
    if site.kind == SiteKind::ExpressionSite
        && let Some(Expr::StructLit { data, .. }) = expression
        && !data.type_name.is_empty()
        && let Some(struct_index) = find_struct_literal_index(checker, view, site)
    {
        return Some((
            describe_struct_literal(checker, struct_index, &data.type_name),
            Vec::new(),
        ));
    }
    match site.kind {
        SiteKind::ExpressionSite => {
            let found = node_type?;
            if !site.name.is_empty()
                && let Some(callable) = describe_callable(checker, effects, &body_ref)
            {
                return Some(callable);
            }
            let mut type_text = if let BodyRef::Local(local_index) = body_ref {
                let annotation = find_local_annotation(checker, view, body_index, local_index);
                write_local_type(checker, &found, annotation)
            } else {
                check::type_string(checker, &found)
            };
            if let Some(Expr::ArrowExpr { id, .. }) = expression
                && let Some(arrow_effects) = effects::find_arrow_effects(effects, *id)
            {
                type_text.push_str(&typeuses::write_type_uses(&arrow_effects));
            }
            let names = expression_effect_names(
                checker,
                effects,
                effects_known,
                body_index,
                arena,
                site.expression,
            );
            Some((type_text, names))
        }
        SiteKind::CalleeSite => {
            if let Some(callable) = describe_callable(checker, effects, &body_ref) {
                return Some(callable);
            }
            if matches!(body_ref, BodyRef::Value) {
                return None;
            }
            if let Some(Expr::CallExpr { data, .. }) = expression
                && matches!(&arena[data.callee], Expr::Ident { .. })
            {
                let signature = find_builtin_callee(checker, view, &site.name);
                if !signature.is_empty() {
                    return Some((signature, Vec::new()));
                }
            }
            let found = node_type?;
            let names = expression_effect_names(
                checker,
                effects,
                effects_known,
                body_index,
                arena,
                site.expression,
            );
            Some((check::type_string(checker, &found), names))
        }
        SiteKind::LocalSite => {
            let local = checker.bodies[body_index].declared[slot];
            if local < 0 {
                return None;
            }
            let local_type = &checker.bodies[body_index].locals[local].local_type;
            Some((
                write_local_type(checker, local_type, site.annotation.as_deref()),
                Vec::new(),
            ))
        }
        SiteKind::VariantPatternSite => {
            if matches!(body_ref, BodyRef::Constructor(_, _))
                && let Some(found) = node_type
            {
                Some((check::type_string(checker, &found), Vec::new()))
            } else {
                None
            }
        }
        SiteKind::DeclarationSite | SiteKind::LabelSite => None,
    }
}

fn char_len(text: &str) -> i32 {
    i32::try_from(text.chars().count()).unwrap_or(i32::MAX)
}

fn put_hover(
    hovers: &mut Vec<HoverItem>,
    slots: &mut FxHashMap<(i32, i32), usize>,
    start: Pos,
    length: i32,
    text: String,
) {
    let item = HoverItem {
        line: start.line,
        column: start.column,
        length,
        text,
    };
    let key = (item.line, item.column);
    if let Some(&slot) = slots.get(&key) {
        hovers[slot] = item;
    } else {
        slots.insert(key, hovers.len());
        hovers.push(item);
    }
}

fn collect_import_names(
    checker: &Checker,
    effects: &EffectState,
    view: &ModuleView<'_>,
    cursor: Option<Pos>,
    hovers: &mut Vec<HoverItem>,
    slots: &mut FxHashMap<(i32, i32), usize>,
) {
    for declaration in view.module.imports.iter() {
        if !declaration.alias.is_empty() {
            put_hover(
                hovers,
                slots,
                declaration.alias_pos,
                char_len(&declaration.alias),
                format!("module {}", declaration.path),
            );
        }
        for imported in &declaration.names {
            if let Some(at) = cursor
                && at.line != imported.pos.line
            {
                continue;
            }
            let text = describe_member(checker, effects, &declaration.path, &imported.name);
            put_hover(
                hovers,
                slots,
                imported.pos,
                char_len(&imported.name),
                text.clone(),
            );
            if imported.local != imported.name
                && let Some(token_index) = find_exact_token_index(view, imported.pos)
                && let Some(local_token) = view.module.parsed.tokens.get(token_index + 2)
                && local_token.text == imported.local
            {
                put_hover(
                    hovers,
                    slots,
                    Pos {
                        line: local_token.line,
                        column: local_token.column,
                    },
                    char_len(&imported.local),
                    text,
                );
            }
        }
    }
}

fn collect_import_hovers(
    checker: &Checker,
    effects: &EffectState,
    view: &ModuleView<'_>,
    hovers: &mut Vec<HoverItem>,
    slots: &mut FxHashMap<(i32, i32), usize>,
) {
    collect_import_names(checker, effects, view, None, hovers, slots);
    let arena = &view.module.parsed.ast.arena;
    for site in view.sites.iter() {
        if site.kind != SiteKind::ExpressionSite {
            continue;
        }
        if let Some(expr_id) = site.expression
            && let Expr::FieldExpr {
                pos: member_pos,
                target,
                name: member,
                ..
            } = &arena[expr_id]
            && let Expr::Ident {
                id: ident_id,
                pos: alias_pos,
                name: alias,
            } = &arena[*target]
        {
            let path = find_alias_use_path(checker, view, *ident_id, alias);
            if !path.is_empty() {
                put_hover(
                    hovers,
                    slots,
                    *alias_pos,
                    char_len(alias),
                    format!("module {path}"),
                );
                let text = describe_member(checker, effects, path, member);
                put_hover(hovers, slots, *member_pos, char_len(member), text);
            }
        }
    }
}

fn collect_struct_hovers(
    checker: &Checker,
    view: &ModuleView<'_>,
    hovers: &mut Vec<HoverItem>,
    slots: &mut FxHashMap<(i32, i32), usize>,
) {
    let arena = &view.module.parsed.ast.arena;
    for site in view.sites.iter() {
        if site.kind != SiteKind::ExpressionSite {
            continue;
        }
        if let Some(expr_id) = site.expression
            && let Expr::StructLit { pos, data, .. } = &arena[expr_id]
        {
            let Some(struct_index) = find_struct_literal_index(checker, view, site) else {
                continue;
            };
            if !data.type_name.is_empty() {
                put_hover(
                    hovers,
                    slots,
                    *pos,
                    char_len(&data.type_name),
                    describe_struct_literal(checker, struct_index, &data.type_name),
                );
            }
            for field in &data.fields {
                if !field.is_shorthand {
                    let text = describe_struct_field(checker, struct_index, &field.name);
                    put_hover(hovers, slots, field.pos, char_len(&field.name), text);
                }
            }
        }
    }
}

fn find_qualifier_hovers(
    checker: &Checker,
    view: &ModuleView<'_>,
    site: &Site,
    enum_index: i32,
) -> Vec<HoverItem> {
    let mut found = Vec::new();
    let Some(index) = find_exact_token_index(view, site.start) else {
        return found;
    };
    if index < 2 {
        return found;
    }
    let tokens = &view.module.parsed.tokens;
    let enum_token = &tokens[index - 2];
    if tokens[index - 1].text != "." || enum_token.kind != nox_syntax::lexer::TokenKind::TokIdent {
        return found;
    }
    let info = &checker.enums[enum_index];
    let declared_name = if info.generic >= 0 {
        checker.generics[info.generic].name.as_str()
    } else {
        info.name.as_str()
    };
    let enum_text = if enum_token.text == declared_name {
        format!("enum {declared_name}")
    } else {
        format!("enum {declared_name} as {}", enum_token.text)
    };
    found.push(HoverItem {
        line: enum_token.line,
        column: enum_token.column,
        length: char_len(&enum_token.text),
        text: enum_text,
    });
    if index >= 4
        && tokens[index - 3].text == "."
        && tokens[index - 4].kind == nox_syntax::lexer::TokenKind::TokIdent
    {
        let module_token = &tokens[index - 4];
        let path = find_module_alias_path(view, &module_token.text);
        if !path.is_empty() {
            found.push(HoverItem {
                line: module_token.line,
                column: module_token.column,
                length: char_len(&module_token.text),
                text: format!("module {path}"),
            });
        }
    }
    found
}

const fn is_hover_at(hover: &HoverItem, cursor: Pos) -> bool {
    hover.line == cursor.line
        && cursor.column >= hover.column
        && cursor.column < hover.column + hover.length
}

fn find_detached_hover(
    checker: &Checker,
    effects: &EffectState,
    view: &ModuleView<'_>,
    cursor: Pos,
) -> Option<HoverItem> {
    let mut imports = Vec::new();
    let mut slots = FxHashMap::default();
    collect_import_names(
        checker,
        effects,
        view,
        Some(cursor),
        &mut imports,
        &mut slots,
    );
    if let Some(hit) = imports.into_iter().find(|h| is_hover_at(h, cursor)) {
        return Some(hit);
    }
    for site in view.sites.iter() {
        if !site.name.is_empty()
            && site.start.line == cursor.line
            && sites::is_before(cursor, site.start)
            && let BodyRef::Constructor(enum_index, _) = query::find_site_ref(checker, view, site)
        {
            for qualifier in find_qualifier_hovers(checker, view, site, *enum_index) {
                if is_hover_at(&qualifier, cursor) {
                    return Some(qualifier);
                }
            }
        }
        if site.kind == SiteKind::ExpressionSite
            && let Some(expr_id) = site.expression
            && let Expr::StructLit { data, .. } = &view.module.parsed.ast.arena[expr_id]
        {
            for field in &data.fields {
                let probe = HoverItem {
                    line: field.pos.line,
                    column: field.pos.column,
                    length: char_len(&field.name),
                    text: String::new(),
                };
                if !field.is_shorthand
                    && is_hover_at(&probe, cursor)
                    && let Some(struct_index) = find_struct_literal_index(checker, view, site)
                {
                    return Some(HoverItem {
                        text: describe_struct_field(checker, struct_index, &field.name),
                        ..probe
                    });
                }
            }
        }
    }
    None
}

#[must_use]
pub(crate) fn find_type_at(
    checker: &Checker,
    effects: &EffectState,
    effects_known: bool,
    view: &ModuleView<'_>,
    cursor: Pos,
) -> TypeAt {
    if let Some(hover) = find_detached_hover(checker, effects, view, cursor) {
        return TypeAt::Found(TypeAnswer {
            location: Location {
                file: view.module.file.clone(),
                start: Pos {
                    line: hover.line,
                    column: hover.column,
                },
                end: Pos {
                    line: hover.line,
                    column: hover.column + hover.length,
                },
            },
            type_text: hover.text,
            effects: Vec::new(),
        });
    }
    for site in view.sites.iter().rev() {
        let covers = !sites::is_before(cursor, site.start) && sites::is_before(cursor, site.end);
        if covers
            && let Some((type_text, names)) =
                describe_site(checker, effects, effects_known, view, site)
        {
            return TypeAt::Found(TypeAnswer {
                location: query::site_location(view, site),
                type_text,
                effects: names,
            });
        }
    }
    TypeAt::Nothing
}

#[must_use]
pub(crate) fn collect_hovers(
    checker: &Checker,
    effects: &EffectState,
    effects_known: bool,
    view: &ModuleView<'_>,
) -> Vec<HoverItem> {
    let mut hovers = Vec::new();
    let mut slots = FxHashMap::default();
    for site in view.sites.iter() {
        if site.name.is_empty()
            || site.kind == SiteKind::LabelSite
            || site.start.line != site.end.line
        {
            continue;
        }
        let length = site.end.column - site.start.column;
        let ref_copy = query::find_site_ref(checker, view, site).clone();
        if let BodyRef::Constructor(enum_index, variant_index) = ref_copy {
            put_hover(
                &mut hovers,
                &mut slots,
                site.start,
                length,
                describe_variant(checker, enum_index, variant_index),
            );
            for qualifier in find_qualifier_hovers(checker, view, site, enum_index) {
                put_hover(
                    &mut hovers,
                    &mut slots,
                    Pos {
                        line: qualifier.line,
                        column: qualifier.column,
                    },
                    qualifier.length,
                    qualifier.text,
                );
            }
            continue;
        }
        let Some((type_text, names)) = describe_site(checker, effects, effects_known, view, site)
        else {
            continue;
        };
        let text = if names.is_empty() {
            type_text
        } else {
            format!("{type_text}\nuses {}", names.join(", "))
        };
        put_hover(&mut hovers, &mut slots, site.start, length, text);
    }
    collect_import_hovers(checker, effects, view, &mut hovers, &mut slots);
    collect_struct_hovers(checker, view, &mut hovers, &mut slots);

    let mut kept: Vec<HoverItem> = hovers
        .into_iter()
        .filter(|hover| !hover.text.is_empty())
        .collect();
    kept.sort_by_key(|hover| (hover.line, hover.column));
    kept
}

#[must_use]
pub(crate) fn write_hovers(
    json: bool,
    file: &str,
    hovers: &[HoverItem],
    diagnostics: &[HoverDiagnostic],
) -> String {
    let mut hover_parts = Vec::with_capacity(hovers.len());
    let mut diagnostic_parts = Vec::with_capacity(diagnostics.len());
    let mut lines = Vec::with_capacity(hovers.len() + diagnostics.len());
    for hover in hovers {
        let place = format!(
            "\"line\": {}, \"column\": {}, \"length\": {}",
            hover.line, hover.column, hover.length
        );
        hover_parts.push(format!(
            "{{{place}, \"text\": {}}}",
            query_json::quote_json(&hover.text)
        ));
        let flat = hover.text.replace('\n', " | ");
        lines.push(format!("{file}:{}:{} {flat}\n", hover.line, hover.column));
    }
    for diagnostic in diagnostics {
        let code = if diagnostic.code.is_empty() {
            "E0000"
        } else {
            diagnostic.code.as_str()
        };
        let place = format!(
            "\"line\": {}, \"column\": {}, \"length\": {}",
            diagnostic.line, diagnostic.column, diagnostic.length
        );
        diagnostic_parts.push(format!(
            "{{{place}, \"code\": {}, \"message\": {}}}",
            query_json::quote_json(code),
            query_json::quote_json(&diagnostic.message)
        ));
        lines.push(format!(
            "{file}:{}:{} {code} {}\n",
            diagnostic.line, diagnostic.column, diagnostic.message
        ));
    }
    if json {
        format!(
            "{{\"query\": \"hovers\", \"file\": {}, \"hovers\": [{}], \"diagnostics\": [{}]}}\n",
            query_json::quote_json(file),
            hover_parts.join(", "),
            diagnostic_parts.join(", "),
        )
    } else {
        lines.concat()
    }
}

/// Formats `narrac query type-of FILE:LINE:COL`
///
/// # Errors
/// Returns an error message when `operand` is malformed, unknown file, or no expression covers the position
pub(crate) fn query_type(
    checker: &Checker,
    effects: &EffectState,
    effects_known: bool,
    views: &[ModuleView<'_>],
    json: bool,
    operand: &str,
) -> Result<String, String> {
    let parts: Vec<&str> = operand.split(':').collect();
    if parts.len() < 3 {
        return Err(format!("expected FILE:LINE:COL, found \"{operand}\""));
    }
    let line: i32 = parts[parts.len() - 2]
        .parse()
        .map_err(|_| format!("expected FILE:LINE:COL, found \"{operand}\""))?;
    let column: i32 = parts[parts.len() - 1]
        .parse()
        .map_err(|_| format!("expected FILE:LINE:COL, found \"{operand}\""))?;
    let file = parts[..parts.len() - 2].join(":");
    let Some(view) = views.iter().find(|candidate| candidate.module.file == file) else {
        return Err(format!("no module has the file \"{file}\""));
    };
    let cursor = Pos { line, column };
    match find_type_at(checker, effects, effects_known, view, cursor) {
        TypeAt::Found(answer) => {
            if json {
                Ok(format!(
                    "{{\"query\": \"type-of\", \"location\": {}, \"type\": {}, \"effects\": {}}}\n",
                    query_json::write_location(&answer.location),
                    query_json::quote_json(&answer.type_text),
                    query_json::write_string_list(&answer.effects),
                ))
            } else if answer.effects.is_empty() {
                Ok(format!("{}\n", answer.type_text))
            } else {
                Ok(format!(
                    "{}\neffects: {}\n",
                    answer.type_text,
                    answer.effects.join(", ")
                ))
            }
        }
        TypeAt::Nothing => Err(format!("no expression at {operand}")),
    }
}

/// Formats `narrac query hovers <file>`
///
/// # Errors
/// Returns an error message when `file` matches no module
pub(crate) fn query_hovers(
    checker: &Checker,
    effects: &EffectState,
    effects_known: bool,
    views: &[ModuleView<'_>],
    json: bool,
    file: &str,
) -> Result<String, String> {
    let Some(view) = views.iter().find(|candidate| candidate.module.file == file) else {
        return Err(format!("no module has the file \"{file}\""));
    };
    let hovers = collect_hovers(checker, effects, effects_known, view);
    let diagnostics: Vec<HoverDiagnostic> = checker
        .errors
        .iter()
        .filter(|err| err.file == file)
        .map(|err| HoverDiagnostic {
            line: err.pos.line,
            column: err.pos.column,
            length: find_token_length(view, err.pos),
            code: err.code.clone(),
            message: err.message.clone(),
        })
        .collect();
    Ok(write_hovers(json, file, &hovers, &diagnostics))
}

#[must_use]
pub(crate) fn answer_lsp_hover(
    checker: &Checker,
    effects: &EffectState,
    effects_known: bool,
    view: &ModuleView<'_>,
    cursor: Pos,
) -> Option<(String, Location)> {
    let TypeAt::Found(answer) = find_type_at(checker, effects, effects_known, view, cursor) else {
        return None;
    };
    let text = if answer.effects.is_empty() {
        answer.type_text
    } else {
        format!("{}\nuses {}", answer.type_text, answer.effects.join(", "))
    };
    Some((format!("```narra\n{text}\n```"), answer.location))
}

#[cfg(test)]
mod tests {
    use nox_check::check::analysis::effects::EffectState;
    use nox_check::check::check::{CheckError, DeclaredPackage};
    use nox_db::AnalysisHost;
    use nox_syntax::ast::Pos;

    use super::{answer_lsp_hover, query_hovers, query_type};
    use crate::query;

    #[test]
    fn answers_declaration_import_and_error_hovers_cleanly() {
        let narra_src = std::env::var("NARRA_SRC").expect("NARRA_SRC");
        let pkg_dir = format!("{narra_src}/testdata/lsp/nav_hover");
        let mut host = AnalysisHost::new();
        let snap = host.snapshot();
        let package = snap.load_package(&pkg_dir).expect("ok").expect("pkg");
        let DeclaredPackage { checker, .. } =
            (*snap.declare_package(&pkg_dir).expect("ok").expect("decl")).clone();
        let mut checker = (*checker).clone();
        checker.errors.push(CheckError {
            code: "E0001".to_owned(),
            file: "src/main.nra".to_owned(),
            pos: Pos { line: 1, column: 1 },
            message: "synthetic check error".to_owned(),
            fixes: Vec::new(),
        });
        let effects = EffectState::default();
        let interrupt = || ();
        let views = query::build_views_for(Some(&checker), &package, &interrupt);

        let hovers_out = query_hovers(&checker, &effects, false, &views, true, "src/main.nra")
            .expect("hovers ok");
        assert!(
            hovers_out.contains("E0001") && hovers_out.contains("synthetic check error"),
            "includes diagnostic entries in hovers json"
        );
        assert!(
            hovers_out.contains("\"query\": \"hovers\""),
            "writes hovers json header"
        );

        let type_out = query_type(&checker, &effects, true, &views, false, "src/main.nra:1:13")
            .expect("import alias hover ok");
        assert!(type_out.starts_with("module "), "alias hover: {type_out}");

        let main_view = views
            .iter()
            .find(|v| v.module.file == "src/main.nra")
            .expect("main view");
        let lsp_hover = answer_lsp_hover(
            &checker,
            &effects,
            true,
            main_view,
            Pos {
                line: 1,
                column: 13,
            },
        )
        .expect("lsp hover");
        assert!(lsp_hover.0.starts_with("```narra\nmodule "));
    }
}
