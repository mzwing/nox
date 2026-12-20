//! Declaration signatures for `interface` queries (`tools/querysignature.nra`)

use nox_check::check::typeuses;
use nox_project::deriveshape;
use nox_syntax::arena::{AstArena, ExprId};
use nox_syntax::ast::{
    AliasDecl, Decl, DistinctDecl, EnumDecl, Expr, FieldDecl, FuncDecl, Param, StructDecl,
    TraitDecl, TypeExpr,
};
use nox_syntax::parser;
use smol_str::SmolStr;

#[must_use]
pub(crate) fn write_type(ty: &TypeExpr) -> String {
    let mut text = if ty.is_tuple {
        format!("#[{}]", write_type_list(&ty.arguments))
    } else if ty.is_func {
        let result = ty
            .result
            .as_deref()
            .map_or_else(|| "void".to_owned(), write_type);
        format!("({}) => {result}", write_parameter_types(ty))
    } else if !ty.typeof_name.is_empty() {
        format!("typeof {}", ty.typeof_name)
    } else if !ty.arguments.is_empty() {
        format!("{}<{}>", ty.name, write_type_list(&ty.arguments))
    } else {
        ty.name.to_string()
    };
    if !ty.result_from.is_empty() {
        text.push_str(" from ");
        text.push_str(&ty.result_from);
    }
    if !ty.effects.is_empty() {
        text.push_str(&typeuses::write_type_uses(&ty.effects));
    }
    text
}

fn write_parameter_types(ty: &TypeExpr) -> String {
    // Parameter names are written when the result names one with `from`
    let named = ty
        .result
        .as_deref()
        .is_some_and(|result| !result.result_from.is_empty());
    if !named {
        return write_type_list(&ty.arguments);
    }
    let parts: Vec<String> = ty
        .arguments
        .iter()
        .enumerate()
        .map(|(index, arg)| {
            let name = ty.parameter_names.get(index).map_or("", SmolStr::as_str);
            if name.is_empty() {
                write_type(arg)
            } else {
                format!("{name}: {}", write_type(arg))
            }
        })
        .collect();
    parts.join(", ")
}

fn write_type_list(types: &[TypeExpr]) -> String {
    let parts: Vec<String> = types.iter().map(write_type).collect();
    parts.join(", ")
}

fn write_trait_list(keyword: &str, traits: &[TypeExpr]) -> String {
    if traits.is_empty() {
        String::new()
    } else {
        format!(" {keyword} {}", write_type_list(traits))
    }
}

fn write_type_parameter_names<S: AsRef<str>>(names: &[S]) -> String {
    if names.is_empty() {
        String::new()
    } else {
        let parts: Vec<&str> = names.iter().map(AsRef::as_ref).collect();
        format!("<{}>", parts.join(", "))
    }
}

fn write_bounded_parameters(names: &[SmolStr], bounds: &[Vec<TypeExpr>]) -> Vec<String> {
    names
        .iter()
        .enumerate()
        .map(|(index, name)| {
            if let Some(param_bounds) = bounds.get(index)
                && !param_bounds.is_empty()
            {
                let traits: Vec<String> = param_bounds.iter().map(write_type).collect();
                format!("{name}: {}", traits.join(" & "))
            } else {
                name.to_string()
            }
        })
        .collect()
}

fn write_parameter(arena: &AstArena, parameter: &Param) -> String {
    let mut text = String::new();
    if parameter.is_mutable {
        text.push_str("mutable ");
    }
    if parameter.escaping {
        text.push_str("escaping ");
    }
    text.push_str(&parameter.name);
    if let Some(ty) = &parameter.ty {
        text.push_str(": ");
        text.push_str(&write_type(ty));
    }
    if let Some(default) = parameter.default {
        text.push_str(" = ");
        text.push_str(&write_default_value(arena, default));
    }
    text
}

#[must_use]
pub(crate) fn write_function(arena: &AstArena, func_decl: &FuncDecl) -> String {
    let mut type_parameters =
        write_bounded_parameters(&func_decl.type_parameters, &func_decl.bounds);
    for effect in &func_decl.effect_parameters {
        type_parameters.push(format!("effect {effect}"));
    }
    let parameters: Vec<String> = func_decl
        .parameters
        .iter()
        .map(|parameter| write_parameter(arena, parameter))
        .collect();
    let mut text = String::new();
    if func_decl.is_async {
        text.push_str("async ");
    }
    text.push_str(if func_decl.generator {
        "function*"
    } else {
        "function"
    });
    text.push(' ');
    text.push_str(&func_decl.name);
    text.push_str(&write_type_parameter_names(&type_parameters));
    text.push('(');
    text.push_str(&parameters.join(", "));
    text.push(')');
    if let Some(result) = &func_decl.result {
        text.push_str(": ");
        text.push_str(&write_type(result));
    }
    if !func_decl.effects.is_empty() {
        let effects: Vec<&str> = func_decl.effects.iter().map(SmolStr::as_str).collect();
        text.push_str(" uses ");
        text.push_str(&effects.join(", "));
    }
    text
}

fn write_fields(fields: &[FieldDecl]) -> String {
    let parts: Vec<String> = fields
        .iter()
        .map(|field| format!("{}: {}", field.name, write_type(&field.ty)))
        .collect();
    parts.join(", ")
}

#[must_use]
pub(crate) fn write_struct(struct_decl: &StructDecl) -> String {
    let type_parameters =
        write_bounded_parameters(&struct_decl.type_parameters, &struct_decl.bounds);
    let text = format!(
        "struct {}{}{}{}",
        struct_decl.name,
        write_type_parameter_names(&type_parameters),
        write_trait_list("implements", &struct_decl.implementations),
        write_trait_list("derives", &struct_decl.derived),
    );
    if struct_decl.opaque {
        return format!("opaque {text}");
    }
    if struct_decl.fields.is_empty() {
        format!("{text} {{}}")
    } else {
        format!("{text} {{ {} }}", write_fields(&struct_decl.fields))
    }
}

#[must_use]
pub(crate) fn write_enum(enum_decl: &EnumDecl) -> String {
    let variants: Vec<String> = enum_decl
        .variants
        .iter()
        .map(|variant| {
            if variant.fields.is_empty() {
                variant.name.to_string()
            } else {
                format!("{}({})", variant.name, write_fields(&variant.fields))
            }
        })
        .collect();
    let type_parameters = write_bounded_parameters(&enum_decl.type_parameters, &enum_decl.bounds);
    let text = format!(
        "enum {}{}{}{}",
        enum_decl.name,
        write_type_parameter_names(&type_parameters),
        write_trait_list("implements", &enum_decl.implementations),
        write_trait_list("derives", &enum_decl.derived),
    );
    if variants.is_empty() {
        format!("{text} {{}}")
    } else {
        format!("{text} {{ {} }}", variants.join(", "))
    }
}

#[must_use]
pub(crate) fn write_trait(arena: &AstArena, trait_decl: &TraitDecl) -> String {
    let functions: Vec<String> = trait_decl
        .functions
        .iter()
        .map(|func| write_function(arena, func))
        .collect();
    if functions.is_empty() {
        format!("trait {} {{}}", trait_decl.name)
    } else {
        format!("trait {} {{ {} }}", trait_decl.name, functions.join("; "))
    }
}

#[must_use]
pub(crate) fn write_alias(alias_decl: &AliasDecl) -> String {
    format!(
        "type {}{} = {}",
        alias_decl.name,
        write_type_parameter_names(&alias_decl.type_parameters),
        write_type(&alias_decl.body),
    )
}

#[must_use]
pub(crate) fn write_distinct(arena: &AstArena, distinct_decl: &DistinctDecl) -> String {
    if distinct_decl.opaque {
        return format!("opaque distinct type {}", distinct_decl.name);
    }
    let refinement = if distinct_decl.refinement.is_empty() {
        String::new()
    } else {
        format!(
            " requires {}",
            deriveshape::write_refinement_items(arena, &distinct_decl.refinement)
        )
    };
    format!(
        "distinct type {} = {}{}{}{}",
        distinct_decl.name,
        write_type(&distinct_decl.base),
        write_trait_list("implements", &distinct_decl.implementations),
        write_trait_list("derives", &distinct_decl.derived),
        refinement,
    )
}

#[must_use]
pub(crate) const fn describe_declaration_kind(declaration: &Decl) -> &'static str {
    match declaration {
        Decl::Func(_) => "function",
        Decl::Const(_) => "const",
        Decl::Struct(_) => "struct",
        Decl::Enum(_) => "enum",
        Decl::Distinct(_) => "distinct",
        Decl::Alias(_) => "alias",
        Decl::Trait(_) => "trait",
        Decl::Test(_) | Decl::Impl(_) => "",
    }
}

#[must_use]
pub(crate) fn write_declaration(arena: &AstArena, declaration: &Decl, const_type: &str) -> String {
    match declaration {
        Decl::Func(decl) if decl.exported => format!("export {}", write_function(arena, decl)),
        Decl::Const(decl) if decl.exported => {
            if !const_type.is_empty() {
                format!("export const {}: {const_type}", decl.name)
            } else if let Some(ty) = &decl.ty {
                format!("export const {}: {}", decl.name, write_type(ty))
            } else {
                format!("export const {}", decl.name)
            }
        }
        Decl::Struct(decl) if decl.exported => format!("export {}", write_struct(decl)),
        Decl::Enum(decl) if decl.exported => format!("export {}", write_enum(decl)),
        Decl::Trait(decl) if decl.exported => format!("export {}", write_trait(arena, decl)),
        Decl::Alias(decl) if decl.exported => format!("export {}", write_alias(decl)),
        Decl::Distinct(decl) if decl.exported => {
            format!("export {}", write_distinct(arena, decl))
        }
        _ => String::new(),
    }
}

#[must_use]
pub(crate) fn write_default_value(arena: &AstArena, expr_id: ExprId) -> String {
    match &arena[expr_id] {
        Expr::IntLit { text, .. } | Expr::FloatLit { text, .. } => text.to_string(),
        Expr::StringLit { value, .. } => parser::quote_go(value),
        Expr::CharLit { value, .. } => format!("'{value}'"),
        Expr::BoolLit { value, .. } => {
            if *value {
                "true".to_owned()
            } else {
                "false".to_owned()
            }
        }
        Expr::Ident { name, .. } => name.to_string(),
        Expr::FieldExpr { .. } | Expr::CallExpr { .. } => write_default_chain(arena, expr_id),
        Expr::UnaryExpr {
            operator, operand, ..
        } => {
            format!("{operator}{}", write_default_value(arena, *operand))
        }
        Expr::ArrayLit { elements, .. } => {
            let parts: Vec<String> = elements
                .iter()
                .map(|&elem| write_default_value(arena, elem))
                .collect();
            format!("[{}]", parts.join(", "))
        }
        _ => "...".to_owned(),
    }
}

fn write_default_chain(arena: &AstArena, value: ExprId) -> String {
    let mut links = Vec::new();
    let mut current = value;
    loop {
        match &arena[current] {
            Expr::FieldExpr { target, .. } => {
                links.push(current);
                current = *target;
            }
            Expr::CallExpr { data, .. } => {
                links.push(current);
                current = data.callee;
            }
            _ => break,
        }
    }
    let mut out = write_default_value(arena, current);
    for link in links.into_iter().rev() {
        match &arena[link] {
            Expr::FieldExpr { name, .. } => {
                out.push('.');
                out.push_str(name);
            }
            Expr::CallExpr { data, .. } => {
                let parts: Vec<String> = data
                    .arguments
                    .iter()
                    .map(|arg| write_default_value(arena, arg.value))
                    .collect();
                out.push('(');
                out.push_str(&parts.join(", "));
                out.push(')');
            }
            _ => {}
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use nox_syntax::ast::Decl;
    use nox_syntax::parser;

    use super::{write_declaration, write_default_value};

    #[test]
    fn formats_declarations_and_default_values() {
        let source = "\
export const LIMIT: int = 10
export struct Grid<T: Ordered> { rows: Array<Array<T>> }
export enum Shape derives Show { Circle(radius: int), Empty }
export trait Named { function name(value: Self): string uses alloc }
export distinct type Port = int requires >= 1 && <= 65535
export type Pair<A, B> = #[A, B]
export async function* stream<T, effect E>(xs: Array<T> = [1, 2], f: (x: T) => T from xs uses (E, alloc)): Generator<T> uses alloc {}
";
        let parsed = parser::parse(source, 0).expect("parse");
        let lines: Vec<String> = parsed
            .file
            .declarations
            .iter()
            .map(|decl| write_declaration(&parsed.file.arena, decl, ""))
            .collect();
        assert_eq!(
            lines,
            vec![
                "export const LIMIT: int",
                "export struct Grid<T: Ordered> { rows: Array<Array<T>> }",
                "export enum Shape derives Show { Circle(radius: int), Empty }",
                "export trait Named { function name(value: Self): string uses alloc }",
                "export distinct type Port = int requires >= 1 && <= 65535",
                "export type Pair<A, B> = #[A, B]",
                "export async function* stream<T, effect E>(xs: Array<T> = [1, 2], f: (x: T) => T from xs uses (E, alloc)): Generator<T> uses alloc",
            ]
        );
        if let Decl::Func(func) = &parsed.file.declarations[6] {
            let def = func.parameters[0].default.expect("default");
            assert_eq!(write_default_value(&parsed.file.arena, def), "[1, 2]");
        } else {
            panic!("expected func");
        }
    }
}
