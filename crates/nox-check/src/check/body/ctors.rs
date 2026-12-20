//! Enum constructor lookup, qualification diagnostics, and type inference (`check/ctors.nra`)

use nox_syntax::arena::AstArena;
use nox_syntax::ast::{Arg, Decl, Pos};
use nox_syntax::fixes::build_qualify_fix;
use nox_syntax::parser::quote_go;
use smol_str::SmolStr;

use crate::check::body::exprs::{
    check_arguments_loosely, check_expression, check_no_mutable_escape, contains_open, expect_type,
    is_enum_name,
};
use crate::check::check::{
    Checker, Walker, get_expression_id, get_expression_pos, get_node_type, note_type_bounds,
    report_error, report_error_fix,
};
use crate::check::generics::unify;
use crate::check::resolve::{build_generic, instantiate, substitute};
use crate::check::scopes::source_scope;
use crate::collections::{Map, Set};
use crate::types::{Type, Variant};

/// Resolved enum constructor type and variant indices returned by [`check_constructor`]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstructorResult {
    /// Instantiated enum type produced by the constructor
    pub constructor_type: Type,
    /// Index into `Checker.enums`
    pub enum_index: i32,
    /// Variant index within `Checker.enums[enum_index].variants`
    pub variant: i32,
}

struct EnumRef {
    name: String,
    enum_index: i32,
    generic: i32,
}

/// Checks an enum variant constructor call and returns its resolved type and variant index
#[expect(
    clippy::too_many_arguments,
    reason = "matches constructor checking signature"
)]
pub fn check_constructor(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    enum_name: &str,
    name: &str,
    arguments: &[Arg],
    want: Option<&Type>,
) -> Option<ConstructorResult> {
    if !enum_name.is_empty() {
        let named = find_enum(checker, enum_name);
        return Some(check_enum_constructor(
            checker, walker, arena, pos, &named, name, arguments, want,
        ));
    }
    if name == "Some" || name == "None" {
        let named = find_enum(checker, "Option");
        return Some(check_enum_constructor(
            checker, walker, arena, pos, &named, name, arguments, want,
        ));
    }
    if name == "Ok" || name == "Err" {
        let named = find_enum(checker, "Result");
        return Some(check_enum_constructor(
            checker, walker, arena, pos, &named, name, arguments, want,
        ));
    }

    let mut owners = Vec::new();
    let wanted = find_wanted_owner(checker, name, want);
    let owner = if wanted.is_empty() {
        owners = list_constructor_owners(checker, name);
        if owners.is_empty() {
            return None;
        }
        owners[0].clone()
    } else {
        wanted
    };
    if owners.len() > 1 {
        report_error(
            checker,
            pos,
            "E0324",
            &format!(
                "constructor {name} needs its enum; {} all have it, for example {owner}.{name}",
                owners.join(", ")
            ),
        );
    } else {
        report_error_fix(
            checker,
            pos,
            "E0323",
            vec![build_qualify_fix(pos, &owner)],
            &format!("constructor {name} needs its enum; write {owner}.{name}"),
        );
    }
    let named = find_enum(checker, &owner);
    Some(check_enum_constructor(
        checker, walker, arena, pos, &named, name, arguments, want,
    ))
}

fn find_enum(checker: &Checker, name: &str) -> EnumRef {
    let mut scope = checker.current;
    let mut type_name = name;
    if let Some(dot) = name.find('.') {
        let alias = &name[..dot];
        type_name = &name[dot + 1..];
        let module_scope = checker.scopes[scope]
            .modules
            .get(alias)
            .map_or(-1, |path| source_scope(checker, path));
        if module_scope < 0 || !exports_enum(checker, module_scope, type_name) {
            return EnumRef {
                name: name.to_owned(),
                enum_index: -1,
                generic: -1,
            };
        }
        scope = module_scope;
    }
    let scope_info = &checker.scopes[scope];
    if let Some(&Type::TEnum(index)) = scope_info.types.get(type_name) {
        return EnumRef {
            name: name.to_owned(),
            enum_index: index,
            generic: -1,
        };
    }
    if let Some(&generic) = scope_info.generics.get(type_name)
        && !checker.generics[generic].is_struct
    {
        return EnumRef {
            name: name.to_owned(),
            enum_index: -1,
            generic,
        };
    }
    EnumRef {
        name: name.to_owned(),
        enum_index: -1,
        generic: -1,
    }
}

fn exports_enum(checker: &Checker, scope: i32, name: &str) -> bool {
    checker.scopes[scope]
        .exports
        .get(name)
        .is_some_and(|&index| {
            matches!(
                checker.scopes[scope].declarations[index],
                Decl::Enum(_) | Decl::Alias(_)
            )
        })
}

fn find_wanted_owner(checker: &Checker, name: &str, want: Option<&Type>) -> String {
    if let Some(Type::TEnum(wanted)) = want
        && find_variant(&checker.enums[*wanted].variants, name) >= 0
    {
        return find_enum_name(checker, *wanted);
    }
    String::new()
}

fn find_variant(variants: &[Variant], name: &str) -> i32 {
    for variant in variants {
        if variant.name == name {
            return variant.index;
        }
    }
    -1
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches constructor checking signature"
)]
fn check_enum_constructor(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    named: &EnumRef,
    name: &str,
    arguments: &[Arg],
    want: Option<&Type>,
) -> ConstructorResult {
    for arg in arguments {
        check_no_mutable_escape(checker, arena, arg.value);
    }
    if named.enum_index >= 0 {
        let variant = find_variant(&checker.enums[named.enum_index].variants, name);
        if variant < 0 {
            return report_no_constructor(checker, walker, arena, pos, named, name, arguments);
        }
        check_constructor_arguments(
            checker,
            walker,
            arena,
            pos,
            named.enum_index,
            variant,
            arguments,
        );
        return ConstructorResult {
            constructor_type: Type::TEnum(named.enum_index),
            enum_index: named.enum_index,
            variant,
        };
    }
    if named.generic < 0 {
        return report_no_constructor(checker, walker, arena, pos, named, name, arguments);
    }
    build_generic(checker, named.generic);
    for variant in checker.generics[named.generic].variants.clone() {
        if variant.name == name {
            return check_generic_constructor(
                checker,
                walker,
                arena,
                pos,
                named.generic,
                &variant,
                arguments,
                want,
            );
        }
    }
    report_no_constructor(checker, walker, arena, pos, named, name, arguments)
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches generic constructor checking signature"
)]
fn check_generic_constructor(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    generic: i32,
    variant: &Variant,
    arguments: &[Arg],
    want: Option<&Type>,
) -> ConstructorResult {
    let failed = ConstructorResult {
        constructor_type: Type::TVoid,
        enum_index: -1,
        variant: -1,
    };
    let parameters = checker.generics[generic].parameters.clone();
    let mut bindings = Map::default();
    let mut from_expected = false;
    if let Some(Type::TEnum(wanted)) = want {
        let info = &checker.enums[*wanted];
        let generic_info = &checker.generics[generic];
        if info.name == generic_info.name && info.module == generic_info.module {
            from_expected = true;
            for (index, &param) in parameters.iter().enumerate() {
                bindings.insert(param, info.arguments[index].clone());
            }
        }
    }
    let arg_count = arguments.len();
    let field_count = variant.fields.len();
    if arg_count != field_count {
        report_error(
            checker,
            pos,
            "E0301",
            &format!(
                "{} takes {field_count} fields, found {arg_count}",
                variant.name
            ),
        );
        check_arguments_loosely(checker, walker, arena, arguments);
        return failed;
    }

    for (index, arg) in arguments.iter().enumerate() {
        let field_type = &variant.fields[index].ty;
        let substituted = substitute(checker, field_type, &bindings);
        let field_want = if contains_open(checker, &substituted, &parameters) {
            None
        } else {
            Some(substituted)
        };
        let arg_type = check_expression(checker, walker, arena, arg.value, field_want.as_ref());
        unify(checker, field_type, &arg_type, &mut bindings);
    }

    let mut type_arguments = Vec::with_capacity(parameters.len());
    for param in parameters {
        if let Some(bound) = bindings.get(&param) {
            type_arguments.push(bound.clone());
        } else {
            report_error(
                checker,
                pos,
                "E0302",
                &format!(
                    "cannot tell the type of {} here; add a type annotation",
                    variant.name
                ),
            );
            return failed;
        }
    }
    if !from_expected {
        note_type_bounds(checker, pos, generic, type_arguments.clone());
    }
    let instance = instantiate(checker, generic, type_arguments);
    let Type::TEnum(enum_index) = instance else {
        return failed;
    };
    let Ok(variant_slot) = usize::try_from(variant.index) else {
        return failed;
    };
    let fields = checker.enums[enum_index].variants[variant_slot]
        .fields
        .clone();
    for (index, arg) in arguments.iter().enumerate() {
        let value = arg.value;
        let arg_type = get_node_type(checker, get_expression_id(arena, value))
            .cloned()
            .unwrap_or(Type::TVoid);
        expect_type(
            checker,
            get_expression_pos(arena, value),
            Some(&fields[index].ty),
            &arg_type,
        );
        if arg.is_mutable {
            report_error(checker, pos, "E0303", "constructor fields are not mutable");
        }
    }
    ConstructorResult {
        constructor_type: instance,
        enum_index,
        variant: variant.index,
    }
}

fn report_no_constructor(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    named: &EnumRef,
    name: &str,
    arguments: &[Arg],
) -> ConstructorResult {
    report_error(
        checker,
        pos,
        "E0304",
        &format!("enum {} has no constructor {}", named.name, quote_go(name)),
    );
    check_arguments_loosely(checker, walker, arena, arguments);
    ConstructorResult {
        constructor_type: Type::TVoid,
        enum_index: -1,
        variant: -1,
    }
}

fn check_constructor_arguments(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    enum_index: i32,
    variant: i32,
    arguments: &[Arg],
) {
    let Ok(variant_slot) = usize::try_from(variant) else {
        return;
    };
    let info = checker.enums[enum_index].variants[variant_slot].clone();
    let arg_count = arguments.len();
    let field_count = info.fields.len();
    if arg_count != field_count {
        report_error(
            checker,
            pos,
            "E0301",
            &format!(
                "{} takes {field_count} fields, found {arg_count}",
                info.name
            ),
        );
    }
    for (index, arg) in arguments.iter().enumerate() {
        if arg.is_mutable {
            report_error(checker, pos, "E0303", "constructor fields are not mutable");
        }
        if index < field_count {
            let field_type = &info.fields[index].ty;
            let arg_type = check_expression(checker, walker, arena, arg.value, Some(field_type));
            expect_type(
                checker,
                get_expression_pos(arena, arg.value),
                Some(field_type),
                &arg_type,
            );
        } else {
            check_expression(checker, walker, arena, arg.value, None);
        }
    }
}

fn list_constructor_owners(checker: &mut Checker, name: &str) -> Vec<String> {
    let mut declared = Vec::new();
    let mut imported = Vec::new();
    let mut prelude = Vec::new();
    let scope = checker.current;
    let module_path = checker.scopes[scope].path.clone();
    for enum_name in list_visible_enums(checker) {
        let mut module = SmolStr::default();
        let mut has = false;
        if let Some(&Type::TEnum(index)) = checker.scopes[scope].types.get(enum_name.as_str()) {
            module = checker.enums[index].module.clone();
            has = find_variant(&checker.enums[index].variants, name) >= 0;
        } else if let Some(&generic) = checker.scopes[scope].generics.get(enum_name.as_str()) {
            build_generic(checker, generic);
            module = checker.generics[generic].module.clone();
            has = find_variant(&checker.generics[generic].variants, name) >= 0;
        }
        if !has {
            continue;
        }
        if module == module_path {
            declared.push(enum_name);
        } else if module.is_empty() {
            prelude.push(enum_name);
        } else {
            imported.push(enum_name);
        }
    }
    if !declared.is_empty() {
        declared
    } else if !imported.is_empty() {
        imported
    } else {
        prelude
    }
}

fn list_visible_enums(checker: &Checker) -> Vec<String> {
    let mut names = Vec::new();
    let mut seen = Set::default();
    let scope = &checker.scopes[checker.current];
    let mut candidates = Vec::new();
    if scope.is_source {
        for declaration in scope.declarations.iter() {
            if let Decl::Enum(enum_decl) = declaration {
                candidates.push(enum_decl.name.to_string());
            }
        }
        for import_decl in scope.imports.iter() {
            for import_name in &import_decl.names {
                candidates.push(import_name.local.to_string());
            }
        }
    }
    let mut rest: Vec<String> = scope
        .types
        .keys()
        .chain(scope.generics.keys())
        .map(SmolStr::to_string)
        .collect();
    rest.sort();
    candidates.extend(rest);
    for candidate in candidates {
        if is_enum_name(checker, &candidate) && seen.insert(candidate.clone()) {
            names.push(candidate);
        }
    }
    names
}

/// Returns the shortest visible written name referencing `enum_index`
#[must_use]
pub fn find_enum_name(checker: &Checker, enum_index: i32) -> String {
    for enum_name in list_visible_enums(checker) {
        if names_enum(checker, &enum_name, enum_index) {
            return enum_name;
        }
    }
    let scope = &checker.scopes[checker.current];
    let mut aliases: Vec<&SmolStr> = scope.modules.keys().collect();
    aliases.sort();
    let info = &checker.enums[enum_index];
    for alias in aliases {
        if let Some(path) = scope.modules.get(alias) {
            let qualified = format!("{alias}.{}", info.name);
            if *path == info.module && names_enum(checker, &qualified, enum_index) {
                return qualified;
            }
        }
    }
    String::new()
}

/// Returns whether `name` resolves to `enum_index` in the current scope
#[must_use]
pub fn names_enum(checker: &Checker, name: &str, enum_index: i32) -> bool {
    let info = &checker.enums[enum_index];
    if name.contains('.') {
        let named = find_enum(checker, name);
        if named.enum_index >= 0 {
            return named.enum_index == enum_index;
        }
        return named.generic >= 0
            && checker.generics[named.generic].name == info.name
            && checker.generics[named.generic].module == info.module;
    }
    let scope = &checker.scopes[checker.current];
    if let Some(ty) = scope.types.get(name) {
        return *ty == Type::TEnum(enum_index);
    }
    if let Some(&generic) = scope.generics.get(name) {
        return checker.generics[generic].name == info.name
            && checker.generics[generic].module == info.module;
    }
    false
}
