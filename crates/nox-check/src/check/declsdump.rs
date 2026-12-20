//! Declaration dump (`narrac declarations <path>`, `check/declsdump.nra`)

use std::fmt::Write as _;

use nox_project::modules::quote_dump;
use nox_syntax::ast::{Decl, FuncDecl, ImplDecl};
use smol_str::SmolStr;

use crate::check::check::{
    Checker, contains_type_parameter, format_shared_suffix, function_uses_suffix,
    generator_effect_list, join_shared_types, std_trait, type_module, type_string,
};
use crate::check::traits::type_implements;
use crate::check::typeuses::write_type_uses;
use crate::types::{Field, Type, Variant};

/// Formats declarations, module scopes, instantiated types, C order, and trait satisfaction
///
/// # Panics
///
/// Panics if `Checker.implementations` is missing or out of declaration order
#[must_use]
pub fn dump(checker: &mut Checker) -> String {
    let mut out = String::new();
    let mut next_impl = 0;
    for scope in 0..checker.scopes.len() {
        next_impl = dump_module(&mut out, checker, scope, next_impl);
        if checker.scopes[scope].is_source {
            dump_scope(&mut out, checker, scope);
        }
    }
    assert!(
        next_impl == checker.implementations.len(),
        "declsdump: an implement block was not printed"
    );
    for entry in &checker.entries {
        let target = if entry.func_index >= 0 {
            let func = &checker.functions[entry.func_index];
            format!("{}.{}", func.module, func.name)
        } else {
            "none".to_owned()
        };
        let _ = writeln!(out, "entry {} {target}", quote_dump(&entry.binary));
    }
    let mut blocks = Vec::new();
    let mut heads = Vec::new();
    for ty in &checker.instance_types {
        if !contains_type_parameter(checker, ty) {
            let mut instance_out = String::new();
            dump_type(&mut instance_out, checker, ty);
            let head = instance_out.split('\n').next().unwrap_or("").to_owned();
            blocks.push(instance_out);
            heads.push(head);
        }
    }
    for index in sorted_by_head(&heads) {
        out.push_str(&blocks[index]);
    }
    for ty in &checker.order {
        let _ = writeln!(
            out,
            "order module={} {}",
            quote_dump(type_module(checker, ty)),
            dump_type_string(checker, ty)
        );
    }
    let order = checker.order.clone();
    for ty in &order {
        dump_holds(&mut out, checker, ty);
    }
    out
}

fn sorted_by_head(heads: &[String]) -> Vec<usize> {
    let mut order: Vec<usize> = (0..heads.len()).collect();
    order.sort_by(|&left, &right| heads[left].cmp(&heads[right]));
    order
}

fn dump_module(out: &mut String, checker: &Checker, scope_index: i32, first_impl: i32) -> i32 {
    let mut next_impl = first_impl;
    let scope = &checker.scopes[scope_index];
    let module_attr = format!(" module={} ", quote_dump(&scope.path));
    for declaration in scope.declarations.iter() {
        match declaration {
            Decl::Struct(struct_decl) => {
                dump_named(out, checker, scope_index, &struct_decl.name);
                dump_listed(out, checker, &module_attr, &scope.path, &struct_decl.name);
            }
            Decl::Enum(enum_decl) => {
                dump_named(out, checker, scope_index, &enum_decl.name);
                dump_listed(out, checker, &module_attr, &scope.path, &enum_decl.name);
            }
            Decl::Trait(trait_decl) => {
                if let Some(&trait_index) = scope.traits.get(&trait_decl.name) {
                    dump_trait(out, checker, &module_attr, trait_index);
                }
            }
            Decl::Impl(impl_decl) => {
                dump_impl(
                    out,
                    checker,
                    &module_attr,
                    scope_index,
                    impl_decl,
                    next_impl,
                );
                next_impl += 1;
            }
            Decl::Distinct(distinct_decl) => {
                dump_named(out, checker, scope_index, &distinct_decl.name);
            }
            Decl::Alias(alias_decl) => {
                if let Some(&alias_index) = scope.aliases.get(&alias_decl.name) {
                    dump_alias(out, checker, &module_attr, alias_index);
                }
            }
            Decl::Func(func_decl) => {
                dump_func(out, checker, scope_index, &module_attr, func_decl);
            }
            Decl::Const(const_decl) => {
                let type_text = scope
                    .consts
                    .get(&const_decl.name)
                    .and_then(|&const_index| checker.consts[const_index].declared_type.as_ref())
                    .map_or_else(
                        || "?".to_owned(),
                        |const_type| dump_type_string(checker, const_type),
                    );
                let _ = writeln!(out, "const{module_attr}{} {type_text}", const_decl.name);
            }
            Decl::Test(_) => {}
        }
    }
    next_impl
}

fn dump_named(out: &mut String, checker: &Checker, scope: i32, name: &str) {
    if let Some(&generic) = checker.scopes[scope].generics.get(name) {
        dump_generic(out, checker, generic);
    } else if let Some(ty) = checker.scopes[scope].types.get(name) {
        dump_type(out, checker, ty);
    }
}

fn dump_alias(out: &mut String, checker: &Checker, module_attr: &str, alias_index: i32) {
    let info = &checker.aliases[alias_index];
    let _ = write!(out, "alias{module_attr}");
    if !info.type_parameters.is_empty() {
        let params: Vec<&str> = info.type_parameters.iter().map(SmolStr::as_str).collect();
        let _ = write!(out, "typeParams={} ", params.join(","));
    }
    let _ = writeln!(
        out,
        "{} {}",
        info.name,
        dump_type_string(checker, &info.r#type)
    );
}

fn dump_func(
    out: &mut String,
    checker: &Checker,
    scope: i32,
    module_attr: &str,
    func_decl: &FuncDecl,
) {
    let _ = write!(out, "func{module_attr}");
    if !func_decl.type_parameters.is_empty() {
        let params: Vec<&str> = func_decl
            .type_parameters
            .iter()
            .map(SmolStr::as_str)
            .collect();
        let _ = write!(out, "typeParams={} ", params.join(","));
    }
    let _ = writeln!(out, "{}", func_decl.name);
    for param in &func_decl.parameters {
        let flag = if param.default.is_some() {
            "default "
        } else if param.is_mutable {
            "mutable "
        } else {
            ""
        };
        let _ = writeln!(
            out,
            "  param {} {flag}{}",
            param.name,
            dump_type_string(checker, &checker.param_types[param.id])
        );
    }
    let result = checker.scopes[scope]
        .functions
        .get(&func_decl.name)
        .map_or_else(
            || "void".to_owned(),
            |&func_index| dump_type_string(checker, &checker.functions[func_index].result),
        );
    let _ = writeln!(out, "  result {result}");
    if let Some(&func_index) = checker.scopes[scope].functions.get(&func_decl.name) {
        for (i, param) in checker.functions[func_index]
            .type_parameters
            .iter()
            .enumerate()
        {
            if let Some(bounds) = checker.bounds.get(param) {
                for &trait_index in bounds {
                    let _ = writeln!(
                        out,
                        "  bound {} {}",
                        func_decl.type_parameters[i], checker.traits[trait_index].name
                    );
                }
            }
        }
    }
}

fn dump_listed(out: &mut String, checker: &Checker, module_attr: &str, path: &str, name: &str) {
    if let Some(&index) = checker.type_trait_index.get(&format!("{path}|{name}")) {
        let traits = &checker.type_traits[index];
        for type_expr in &traits.implementation_expressions {
            let _ = writeln!(out, "impl{module_attr}listed {} {name}", type_expr.name);
        }
        for type_expr in &traits.derived_expressions {
            let _ = writeln!(out, "impl{module_attr}derived {} {name}", type_expr.name);
        }
    }
}

fn dump_trait(out: &mut String, checker: &Checker, module_attr: &str, trait_index: i32) {
    let info = &checker.traits[trait_index];
    let std = if info.std { "std " } else { "" };
    let _ = writeln!(out, "trait{module_attr}{std}{}", info.name);
    for trait_func in &info.functions {
        dump_signature(
            out,
            checker,
            &trait_func.name,
            &trait_func.declaration,
            &trait_func.result,
        );
    }
}

fn dump_impl(
    out: &mut String,
    checker: &Checker,
    module_attr: &str,
    scope: i32,
    impl_decl: &ImplDecl,
    impl_index: i32,
) {
    assert!(
        impl_index < checker.implementations.len(),
        "declsdump: an implement block is missing from Checker.impls"
    );
    let block = &checker.implementations[impl_index];
    assert!(
        block.scope == scope && block.declaration.pos == impl_decl.pos,
        "declsdump: Checker.impls is out of declaration order"
    );
    let _ = writeln!(
        out,
        "impl{module_attr}block {} {}",
        checker.traits[block.trait_index].name,
        impl_type_name(checker, &block.for_type)
    );
    for impl_func in &block.functions {
        dump_signature(
            out,
            checker,
            &impl_func.name,
            &impl_func.declaration,
            &impl_func.result,
        );
    }
}

fn impl_type_name(checker: &Checker, ty: &Type) -> String {
    match ty {
        Type::TStruct(index) => checker.structs[*index].name.to_string(),
        Type::TEnum(index) => checker.enums[*index].name.to_string(),
        _ => String::new(),
    }
}

fn dump_signature(
    out: &mut String,
    checker: &Checker,
    name: &str,
    func_decl: &FuncDecl,
    result: &Type,
) {
    let _ = writeln!(out, "  function {name}");
    for param in &func_decl.parameters {
        let mut flags = if param.is_mutable { "mutable " } else { "" };
        if param.escaping {
            flags = if flags.is_empty() {
                "escaping "
            } else {
                "mutable escaping "
            };
        }
        let _ = writeln!(
            out,
            "    param {} {flags}{}",
            param.name,
            dump_type_string(checker, &checker.param_types[param.id])
        );
    }
    let _ = writeln!(out, "    result {}", dump_type_string(checker, result));
}

fn dump_holds(out: &mut String, checker: &mut Checker, ty: &Type) {
    for name in ["Equatable", "Hashable", "Ordered", "Show"] {
        let trait_index = std_trait(checker, name);
        let holds = if type_implements(checker, ty, trait_index) {
            "true"
        } else {
            "false"
        };
        let _ = writeln!(
            out,
            "impl module={} holds={holds} {name} {}",
            quote_dump(type_module(checker, ty)),
            dump_type_string(checker, ty)
        );
    }
}

fn dump_type(out: &mut String, checker: &Checker, ty: &Type) {
    match ty {
        Type::TStruct(index) => {
            let info = &checker.structs[*index];
            if info.tuple {
                let _ = writeln!(
                    out,
                    "type tuple module=\"\" {}",
                    dump_type_string(checker, ty)
                );
            } else {
                let _ = writeln!(
                    out,
                    "type struct module={} {}{}",
                    quote_dump(&info.module),
                    opaque_flag(info.opaque),
                    dump_type_string(checker, ty)
                );
            }
            dump_fields(out, checker, "  ", &info.fields);
        }
        Type::TEnum(index) => {
            let info = &checker.enums[*index];
            let _ = writeln!(
                out,
                "type enum module={} {}",
                quote_dump(&info.module),
                dump_type_string(checker, ty)
            );
            dump_variants(out, checker, &info.variants);
        }
        Type::TDistinct(index) => {
            let info = &checker.distincts[*index];
            let _ = writeln!(
                out,
                "type distinct module={} {}{}",
                quote_dump(&info.module),
                opaque_flag(info.opaque),
                info.name
            );
            let base = info.base.as_ref().map_or_else(
                || "void".to_owned(),
                |base_type| dump_type_string(checker, base_type),
            );
            let _ = writeln!(out, "  base {base}");
        }
        _ => {}
    }
}

fn dump_generic(out: &mut String, checker: &Checker, generic: i32) {
    let info = &checker.generics[generic];
    let names: Vec<&str> = info
        .parameters
        .iter()
        .map(|&param| checker.parameters[param].name.as_str())
        .collect();
    let kind = if info.is_struct { "struct" } else { "enum" };
    let _ = writeln!(
        out,
        "generic {kind} module={} params={} {}{}",
        quote_dump(&info.module),
        names.join(","),
        opaque_flag(info.opaque),
        info.name
    );
    dump_fields(out, checker, "  ", &info.fields);
    dump_variants(out, checker, &info.variants);
}

fn dump_variants(out: &mut String, checker: &Checker, variants: &[Variant]) {
    for variant in variants {
        let _ = writeln!(out, "  variant {}", variant.name);
        dump_fields(out, checker, "    ", &variant.fields);
    }
}

fn dump_fields(out: &mut String, checker: &Checker, indent: &str, fields: &[Field]) {
    for field in fields {
        let flag = if field.default.is_some() {
            "default "
        } else {
            ""
        };
        let _ = writeln!(
            out,
            "{indent}field {} {flag}{}",
            field.name,
            dump_type_string(checker, &field.ty)
        );
    }
}

const fn opaque_flag(opaque: bool) -> &'static str {
    if opaque { "opaque " } else { "" }
}

fn dump_generator_name(checker: &Checker, element: &Type, input: &Type) -> String {
    if *input == Type::TVoid {
        format!("Generator<{}>", dump_type_string(checker, element))
    } else {
        format!(
            "Coroutine<{}, {}>",
            dump_type_string(checker, input),
            dump_type_string(checker, element)
        )
    }
}

/// Formats `ty` using canonical qualified names for declaration snapshots
#[must_use]
pub fn dump_type_string(checker: &Checker, ty: &Type) -> String {
    match ty {
        Type::TStruct(index) => struct_text(checker, *index),
        Type::TEnum(index) => {
            let info = &checker.enums[*index];
            format!(
                "{}{}",
                qualified(&info.module, &info.name),
                args_text(checker, &info.arguments)
            )
        }
        Type::TDistinct(index) => {
            let info = &checker.distincts[*index];
            qualified(&info.module, &info.name)
        }
        Type::TArray(element) => format!("Array<{}>", dump_type_string(checker, element)),
        Type::TBox(element) => format!("Box<{}>", dump_type_string(checker, element)),
        Type::TPtr(element) => format!("Ptr<{}>", dump_type_string(checker, element)),
        Type::TAsync(value) => format!("Async<{}>", dump_type_string(checker, value)),
        Type::TAsyncGenerator(gen_ty) => {
            format!(
                "AsyncGenerator<{}>{}",
                dump_type_string(checker, &gen_ty.element),
                write_type_uses(&generator_effect_list(checker, ty))
            )
        }
        Type::TFixedArray(pair) => {
            format!(
                "FixedArray<{}, {}>",
                dump_type_string(checker, &pair.0),
                dump_type_string(checker, &pair.1)
            )
        }
        Type::TGenerator(gen_ty) => {
            format!(
                "{}{}",
                dump_generator_name(checker, &gen_ty.element, &gen_ty.input),
                write_type_uses(&generator_effect_list(checker, ty))
            )
        }
        Type::TMap(pair) => {
            format!(
                "Map<{}, {}>",
                dump_type_string(checker, &pair.0),
                dump_type_string(checker, &pair.1)
            )
        }
        Type::TFunc(func) => {
            format!(
                "({}) => {}{}{}",
                list_shared_types(checker, &func.parameters, func.shared),
                dump_type_string(checker, &func.result),
                format_shared_suffix(func.shared),
                function_uses_suffix(checker, &func.effects, func.binder)
            )
        }
        _ => type_string(checker, ty),
    }
}

fn struct_text(checker: &Checker, index: i32) -> String {
    let info = &checker.structs[index];
    if info.tuple {
        format!("#[{}]", list_text(checker, &info.arguments))
    } else {
        format!(
            "{}{}",
            qualified(&info.module, &info.name),
            args_text(checker, &info.arguments)
        )
    }
}

fn qualified(module: &str, name: &str) -> String {
    if module.is_empty() {
        name.to_owned()
    } else {
        format!("{module}.{name}")
    }
}

fn args_text(checker: &Checker, arguments: &[Type]) -> String {
    if arguments.is_empty() {
        String::new()
    } else {
        format!("<{}>", list_text(checker, arguments))
    }
}

fn list_text(checker: &Checker, types: &[Type]) -> String {
    let parts: Vec<String> = types
        .iter()
        .map(|ty| dump_type_string(checker, ty))
        .collect();
    parts.join(", ")
}

fn list_shared_types(checker: &Checker, types: &[Type], shared: i32) -> String {
    let texts: Vec<String> = types
        .iter()
        .map(|ty| dump_type_string(checker, ty))
        .collect();
    join_shared_types(&texts, shared)
}

fn dump_scope(out: &mut String, checker: &Checker, scope_index: i32) {
    let scope = &checker.scopes[scope_index];
    let _ = writeln!(out, "module {}", quote_dump(&scope.path));
    for import_decl in scope.imports.iter() {
        let is_package = checker
            .scope_index
            .get(&import_decl.path)
            .is_some_and(|&index| checker.scopes[index].is_source);
        let kind = if is_package { "package" } else { "std" };
        let _ = write!(out, "  import {} {kind}", quote_dump(&import_decl.path));
        if !import_decl.alias.is_empty() {
            let _ = write!(out, " alias={}", import_decl.alias);
        }
        if !import_decl.names.is_empty() {
            let parts: Vec<String> = import_decl
                .names
                .iter()
                .map(|name| {
                    if name.local == name.name {
                        name.name.to_string()
                    } else {
                        format!("{} as {}", name.name, name.local)
                    }
                })
                .collect();
            let _ = write!(out, " names={}", parts.join(","));
        }
        out.push('\n');
    }

    let prelude = &checker.scopes[0];
    let mut lines = Vec::new();
    for (name, ty) in &scope.types {
        let inherited = prelude
            .types
            .get(name)
            .is_some_and(|prelude_type| prelude_type == ty);
        if !inherited {
            lines.push(format!("type {name} {}", dump_type_string(checker, ty)));
        }
    }
    write_scope_lines(out, &lines);

    let mut lines = Vec::new();
    for (name, &generic) in &scope.generics {
        let inherited = prelude
            .generics
            .get(name)
            .is_some_and(|&prelude_generic| prelude_generic == generic);
        if !inherited {
            let info = &checker.generics[generic];
            lines.push(format!(
                "generic {name} {}",
                qualified(&info.module, &info.name)
            ));
        }
    }
    write_scope_lines(out, &lines);

    let mut lines = Vec::new();
    for (name, &index) in &scope.functions {
        let info = &checker.functions[index];
        lines.push(format!(
            "func {name} {}",
            qualified(&info.module, &info.name)
        ));
    }
    write_scope_lines(out, &lines);

    let mut lines = Vec::new();
    for (name, &index) in &scope.consts {
        let info = &checker.consts[index];
        lines.push(format!(
            "const {name} {}",
            qualified(&info.module, &info.name)
        ));
    }
    write_scope_lines(out, &lines);

    let mut lines = Vec::new();
    for (name, &index) in &scope.traits {
        let info = &checker.traits[index];
        lines.push(format!(
            "trait {name} {}",
            qualified(&info.module, &info.name)
        ));
    }
    write_scope_lines(out, &lines);

    let mut lines = Vec::new();
    for (name, &index) in &scope.imported {
        lines.push(format!(
            "builtin {name} {}",
            checker.registry.functions[index].name
        ));
    }
    write_scope_lines(out, &lines);

    let mut lines = Vec::new();
    for (alias, path) in &scope.modules {
        lines.push(format!("alias {alias} {}", quote_dump(path)));
    }
    write_scope_lines(out, &lines);
}

fn write_scope_lines(out: &mut String, lines: &[String]) {
    for index in sorted_by_head(lines) {
        let _ = writeln!(out, "  scope {}", lines[index]);
    }
}
