//! Module scopes, imports, exports, and entry-function checks (`check/scopes.nra`)

use std::sync::Arc;

use nox_project::exports::is_std_path_exposed;
use nox_project::modules::{Package, entry_module, extension_path};
use nox_syntax::ast::{Decl, File, ImportDecl, ImportName, Pos};
use nox_syntax::fixes::{Fix, create_edit, create_fix, move_column};
use nox_syntax::parser::quote_go;
use smol_str::SmolStr;

use crate::check::check::{
    Checker, EntryInfo, EntryTarget, enter, lookup_generic, lookup_trait, lookup_type,
    report_error, report_error_fix,
};
use crate::check::threadcheck::is_thread_module;
use crate::collections::{Map, Set};
use crate::std::builtins::{StdModule, module_list};
use crate::types::Type;

/// Returns the declared identifier name of `declaration`
#[must_use]
pub fn get_declaration_name(declaration: &Decl) -> &str {
    match declaration {
        Decl::Func(decl) => &decl.name,
        Decl::Const(decl) => &decl.name,
        Decl::Struct(decl) => &decl.name,
        Decl::Enum(decl) => &decl.name,
        Decl::Distinct(decl) => &decl.name,
        Decl::Alias(decl) => &decl.name,
        Decl::Trait(decl) => &decl.name,
        Decl::Test(_) | Decl::Impl(_) => "",
    }
}

fn is_exported(declaration: &Decl) -> bool {
    match declaration {
        Decl::Func(decl) => decl.exported,
        Decl::Const(decl) => decl.exported,
        Decl::Struct(decl) => decl.exported,
        Decl::Enum(decl) => decl.exported,
        Decl::Distinct(decl) => decl.exported,
        Decl::Alias(decl) => decl.exported,
        Decl::Trait(decl) => decl.exported,
        Decl::Test(_) | Decl::Impl(_) => false,
    }
}

/// Maps each exported declaration's name to its index in `declarations`
#[must_use]
pub fn collect_exports(declarations: &[Decl]) -> Map<SmolStr, usize> {
    let mut out = Map::default();
    for (index, declaration) in declarations.iter().enumerate() {
        if is_exported(declaration) {
            out.insert(SmolStr::new(get_declaration_name(declaration)), index);
        }
    }
    out
}

/// Reports an error if `name` is already bound as a type, generic, or alias in scope
pub fn check_type_name(checker: &mut Checker, pos: Pos, name: &str) {
    if lookup_type(checker, name).is_some()
        || lookup_generic(checker, name).is_some()
        || checker.scopes[checker.current].aliases.contains_key(name)
    {
        report_error(
            checker,
            pos,
            "E0104",
            &format!("type {} is declared twice", quote_go(name)),
        );
    }
}

/// Validates `name` is unused and registers `ty` in the current scope's type map
pub fn declare_type(checker: &mut Checker, pos: Pos, name: &str, ty: Type) {
    check_type_name(checker, pos, name);
    let scope = checker.current;
    checker.scopes[scope].types.insert(SmolStr::new(name), ty);
}

/// Resolves imports for the current scope, checking visibility and duplicate aliases
pub fn import_modules(checker: &mut Checker, _file: &File) {
    let mut aliases: Set<SmolStr> = Set::default();
    let imports = Arc::clone(&checker.scopes[checker.current].imports);
    for import_decl in imports.iter() {
        if !is_std_path_exposed(&import_decl.path)
            && !checker.scopes[checker.current].path.starts_with("std/")
        {
            let exposed = module_list(&checker.registry);
            report_error(
                checker,
                import_decl.pos,
                "E0474",
                &format!(
                    "{} is internal to the standard library; std exposes {exposed}",
                    import_decl.path
                ),
            );
            continue;
        }
        if import_package_module(checker, import_decl, &mut aliases) {
            continue;
        }
        if let Some(std_module) = checker.registry.modules.get(import_decl.path.as_str()) {
            let module_functions = std_module.functions.clone();
            use_module(checker, &import_decl.path);
            let scope = checker.current;
            if import_decl.path == "std/string" {
                checker.scopes[scope]
                    .types
                    .insert(SmolStr::new_static("StringBuilder"), Type::TStringBuilder);
            }
            if import_decl.path == "std/internal/asyncio" {
                checker.scopes[scope]
                    .types
                    .insert(SmolStr::new_static("Handle"), Type::THandle);
            }
            if import_decl.path == "std/internal/thread" {
                checker.scopes[scope]
                    .types
                    .insert(SmolStr::new_static("Sync"), Type::TSync);
            }
            bind_alias(checker, import_decl, &mut aliases);
            for name in &import_decl.names {
                if let Some(&index) = module_functions.get(&name.name) {
                    if let Some(&previous) = checker.scopes[scope].imported.get(&name.local)
                        && previous != index
                    {
                        report_error(
                            checker,
                            import_decl.pos,
                            "E0424",
                            &format!(
                                "imported name {} is already imported from another module; rename one with `as`",
                                quote_go(&name.local)
                            ),
                        );
                        continue;
                    }
                    checker.scopes[scope]
                        .imported
                        .insert(name.local.clone(), index);
                } else if !import_extension(checker, import_decl, name) {
                    report_error(
                        checker,
                        import_decl.pos,
                        "E0101",
                        &format!(
                            "module {} has no export {}",
                            quote_go(&import_decl.path),
                            quote_go(&name.name)
                        ),
                    );
                }
            }
        } else {
            let list = module_list(&checker.registry);
            report_error(
                checker,
                import_decl.pos,
                "E0100",
                &format!(
                    "unknown module {} (this compiler supports {list})",
                    quote_go(&import_decl.path)
                ),
            );
        }
    }
}

fn import_extension(checker: &mut Checker, import_decl: &ImportDecl, name: &ImportName) -> bool {
    let extension = extension_scope(checker, &import_decl.path);
    if extension < 0 {
        return false;
    }
    let Some(&index) = checker.scopes[extension].exports.get(&name.name) else {
        return false;
    };
    let declaration = checker.scopes[extension].declarations[index].clone();
    import_declaration(
        checker,
        import_decl.pos,
        extension,
        &name.name,
        &name.local,
        &declaration,
    );
    true
}

fn use_module(checker: &mut Checker, path: &str) {
    if checker.used.iter().any(|used| used == path) {
        return;
    }
    checker.used.push(SmolStr::new(path));
    if is_thread_module(path) {
        checker.threads = true;
    }
}

/// Returns the scope index of source module `path`, or `-1` if absent or non-source
#[must_use]
pub fn source_scope(checker: &Checker, path: &str) -> i32 {
    if let Some(&scope) = checker.scope_index.get(path)
        && checker.scopes[scope].is_source
    {
        return scope;
    }
    -1
}

/// Returns the scope index of the `std/ext/*` backing module for `path`, or `-1`
#[must_use]
pub fn extension_scope(checker: &Checker, path: &str) -> i32 {
    let extension = extension_path(path);
    if extension.is_empty() {
        -1
    } else {
        source_scope(checker, &extension)
    }
}

/// Returns the scope index supplying members for `path` (source scope, then extension scope), or `-1`
#[must_use]
pub fn member_scope(checker: &Checker, path: &str) -> i32 {
    let scope = source_scope(checker, path);
    if scope >= 0 {
        scope
    } else {
        extension_scope(checker, path)
    }
}

fn bind_alias(checker: &mut Checker, import_decl: &ImportDecl, aliases: &mut Set<SmolStr>) {
    if import_decl.alias.is_empty() {
        return;
    }
    let current = checker.current;
    if let Some(previous) = checker.scopes[current].modules.get(&import_decl.alias)
        && (*previous != import_decl.path || aliases.contains(&import_decl.alias))
    {
        report_error(
            checker,
            import_decl.pos,
            "E0422",
            &format!(
                "two imports use the alias {}; give one of them another alias",
                import_decl.alias
            ),
        );
    }
    aliases.insert(import_decl.alias.clone());
    checker.scopes[current]
        .modules
        .insert(import_decl.alias.clone(), import_decl.path.clone());
}

fn import_package_module(
    checker: &mut Checker,
    import_decl: &ImportDecl,
    aliases: &mut Set<SmolStr>,
) -> bool {
    let scope = source_scope(checker, &import_decl.path);
    if scope < 0 {
        let prefix = format!("{}/", checker.package_name);
        if !checker.single && import_decl.path.starts_with(&prefix) {
            let rest = &import_decl.path[prefix.len()..];
            let message = format!(
                "unknown module {}; package {} has no file src/{rest}.nra",
                quote_go(&import_decl.path),
                checker.package_name
            );
            report_error(checker, import_decl.pos, "E0401", &message);
            return true;
        }
        return false;
    }
    bind_alias(checker, import_decl, aliases);
    for name in &import_decl.names {
        if checker.checking_bodies {
            let owner = find_constructor_owner(checker, scope, &name.name);
            if !owner.is_empty() {
                let fixes = if name.pos.line > 0 && !imports_name(import_decl, &owner) {
                    vec![create_fix(
                        format!("import the enum {owner}"),
                        vec![create_edit(name.pos, name.end, owner.as_str())],
                    )]
                } else {
                    Vec::new()
                };
                report_error_fix(
                    checker,
                    name.pos,
                    "E0425",
                    fixes,
                    &format!(
                        "{} is a constructor of {owner}; import the enum and write {owner}.{}",
                        quote_go(&name.name),
                        name.name
                    ),
                );
                continue;
            }
        }
        if let Some(declaration) = find_export_as_written(
            checker,
            import_decl.pos,
            scope,
            &name.name,
            &import_decl.written_path,
        ) {
            import_declaration(
                checker,
                import_decl.pos,
                scope,
                &name.name,
                &name.local,
                &declaration,
            );
        }
    }
    true
}

fn import_declaration(
    checker: &mut Checker,
    pos: Pos,
    scope: i32,
    name: &str,
    local: &str,
    declaration: &Decl,
) {
    let current = checker.current;
    match declaration {
        Decl::Func(_) => {
            if checker.scopes[current].functions.contains_key(local) {
                report_error(
                    checker,
                    pos,
                    "E0102",
                    &format!("function {} is declared twice", quote_go(local)),
                );
            }
            if let Some(&index) = checker.scopes[scope].functions.get(name) {
                checker.scopes[current]
                    .functions
                    .insert(SmolStr::new(local), index);
            }
        }
        Decl::Const(_) => {
            if let Some(&index) = checker.scopes[scope].consts.get(name) {
                import_const(checker, pos, local, index);
            }
        }
        Decl::Trait(_) => {
            if let Some(&trait_index) = checker.scopes[scope].traits.get(name)
                && checker.traits[trait_index].module == checker.scopes[scope].path
            {
                import_trait(checker, pos, local, trait_index);
            }
        }
        Decl::Distinct(_) => import_type(checker, pos, scope, name, local),
        Decl::Alias(_) => import_alias(checker, pos, scope, name, local),
        Decl::Struct(_) | Decl::Enum(_) => import_named_type(checker, pos, scope, name, local),
        _ => {}
    }
}

fn import_type(checker: &mut Checker, pos: Pos, scope: i32, name: &str, local: &str) {
    if let Some(ty) = checker.scopes[scope].types.get(name).cloned() {
        declare_type(checker, pos, local, ty);
    } else {
        check_type_name(checker, pos, local);
    }
}

fn import_alias(checker: &mut Checker, pos: Pos, scope: i32, name: &str, local: &str) {
    if let Some(&alias) = checker.scopes[scope].aliases.get(name)
        && !checker.aliases[alias].type_parameters.is_empty()
    {
        check_type_name(checker, pos, local);
        let current = checker.current;
        checker.scopes[current]
            .aliases
            .insert(SmolStr::new(local), alias);
        return;
    }
    import_type(checker, pos, scope, name, local);
}

fn import_named_type(checker: &mut Checker, pos: Pos, scope: i32, name: &str, local: &str) {
    if let Some(&generic) = checker.scopes[scope].generics.get(name)
        && !checker.scopes[scope].types.contains_key(name)
    {
        if lookup_type(checker, local).is_some() || lookup_generic(checker, local).is_some() {
            report_error(
                checker,
                pos,
                "E0104",
                &format!("type {} is declared twice", quote_go(local)),
            );
        }
        let current = checker.current;
        checker.scopes[current]
            .generics
            .insert(SmolStr::new(local), generic);
        return;
    }
    import_type(checker, pos, scope, name, local);
}

/// Looks up an exported declaration named `name` in `scope`, reporting an error when missing
pub fn exported(checker: &mut Checker, pos: Pos, scope: i32, name: &str) -> Option<Decl> {
    let path = checker.scopes[scope].path.clone();
    find_export_as_written(checker, pos, scope, name, &path)
}

fn find_export_as_written(
    checker: &mut Checker,
    pos: Pos,
    scope: i32,
    name: &str,
    written_path: &str,
) -> Option<Decl> {
    if let Some(&index) = checker.scopes[scope].exports.get(name) {
        return Some(checker.scopes[scope].declarations[index].clone());
    }
    let path = checker.scopes[scope].path.as_str();
    let note = if written_path == path {
        String::new()
    } else {
        format!(" ({} is the module {path})", quote_go(written_path))
    };
    if checker.scopes[scope]
        .declarations
        .iter()
        .any(|declaration| get_declaration_name(declaration) == name)
    {
        report_error(
            checker,
            pos,
            "E0402",
            &format!(
                "{} is not exported by module {}; add `export` to its declaration{note}",
                quote_go(name),
                quote_go(written_path)
            ),
        );
        return None;
    }
    if path == "std/coroutine" && name == "resume" {
        report_error(
            checker,
            pos,
            "E0197",
            "resume is not an export you can import by name; write `import * as Co from \"std/coroutine\"` and call Co.resume",
        );
        return None;
    }
    report_error(
        checker,
        pos,
        "E0101",
        &format!(
            "module {} has no export {}{note}",
            quote_go(written_path),
            quote_go(name)
        ),
    );
    None
}

fn import_trait(checker: &mut Checker, pos: Pos, name: &str, trait_index: i32) {
    if lookup_trait(checker, name) >= 0
        || lookup_type(checker, name).is_some()
        || lookup_generic(checker, name).is_some()
    {
        report_error(
            checker,
            pos,
            "E0500",
            &format!("{} is declared twice", quote_go(name)),
        );
        return;
    }
    let current = checker.current;
    checker.scopes[current]
        .traits
        .insert(SmolStr::new(name), trait_index);
}

fn import_const(checker: &mut Checker, pos: Pos, name: &str, index: i32) {
    let current = checker.current;
    if checker.scopes[current].consts.contains_key(name) || type_named(checker, name) {
        report_error(
            checker,
            pos,
            "E0190",
            &format!("constant {} is declared twice", quote_go(name)),
        );
        return;
    }
    checker.scopes[current]
        .consts
        .insert(SmolStr::new(name), index);
}

/// Returns whether `name` names a type, generic, alias, or trait in the current scope
#[must_use]
pub fn type_named(checker: &Checker, name: &str) -> bool {
    lookup_type(checker, name).is_some()
        || lookup_generic(checker, name).is_some()
        || checker.scopes[checker.current].aliases.contains_key(name)
        || lookup_trait(checker, name) >= 0
}

/// Validates imported constants in the current scope
pub fn check_imported_consts(checker: &mut Checker, _file: &File) {
    let current = checker.current;
    let path = checker.scopes[current].path.clone();
    let imports = Arc::clone(&checker.scopes[current].imports);
    for import_decl in imports.iter() {
        for name in &import_decl.names {
            if let Some(&index) = checker.scopes[current].consts.get(&name.local)
                && checker.consts[index].module != path
                && type_named(checker, &name.local)
            {
                report_error(
                    checker,
                    import_decl.pos,
                    "E0190",
                    &format!("constant {} is declared twice", quote_go(&name.local)),
                );
            }
        }
    }
}

/// Resolves and records each binary's target module and entry function name
pub fn record_entry_targets(checker: &mut Checker, package: &Package) {
    for binary in &package.binaries {
        let (module_path, function_name) = entry_module(package, &binary.entry);
        checker.entry_targets.push(EntryTarget {
            module: SmolStr::new(module_path),
            name: SmolStr::new(function_name),
        });
    }
}

/// Validates entry function signatures for every binary in `package`
pub fn check_entries(checker: &mut Checker, package: &Package) {
    for binary in &package.binaries {
        let index = entry_func(checker, package, &binary.entry);
        if index >= 0 {
            let scope = checker.functions[index].scope;
            let saved = enter(checker, scope);
            check_entry(checker, index);
            enter(checker, saved);
        }
        checker.entries.push(EntryInfo {
            binary: SmolStr::new(&binary.name),
            func_index: index,
        });
    }
}

fn entry_func(checker: &Checker, package: &Package, entry: &str) -> i32 {
    let (module_path, function_name) = entry_module(package, entry);
    let scope = source_scope(checker, &module_path);
    if scope < 0 {
        return -1;
    }
    if let Some(&index) = checker.scopes[scope].exports.get(function_name.as_str())
        && let Decl::Func(func_decl) = &checker.scopes[scope].declarations[index]
        && let Some(&func_index) = checker.scopes[scope].functions.get(function_name.as_str())
        && checker.functions[func_index].declaration.pos == func_decl.pos
        && checker.functions[func_index].scope == scope
    {
        return func_index;
    }
    -1
}

fn check_entry(checker: &mut Checker, index: i32) {
    let func_decl = Arc::clone(&checker.functions[index].declaration);
    let result = match &checker.functions[index].result {
        Type::TAsync(value) => value.as_ref().clone(),
        other => other.clone(),
    };
    let mut valid = func_decl.parameters.len() == 1 && result == Type::TInt;
    if valid {
        let param = &func_decl.parameters[0];
        valid = checker.param_types[param.id] == Type::TArray(Arc::new(Type::TStr))
            && !param.is_mutable;
    }
    if !valid {
        report_error(
            checker,
            func_decl.pos,
            "E0400",
            &format!(
                "the entry function must be `export function {}(args: Array<string>): int`",
                func_decl.name
            ),
        );
    }
}

fn imports_name(import_decl: &ImportDecl, name: &str) -> bool {
    import_decl
        .names
        .iter()
        .any(|imported| imported.name == name || imported.local == name)
}

fn find_constructor_owner(checker: &Checker, module_scope: i32, name: &str) -> String {
    if checker.scopes[module_scope].exports.contains_key(name) {
        return String::new();
    }
    let mut owner = String::new();
    for declaration in checker.scopes[module_scope].declarations.iter() {
        if let Decl::Enum(enum_decl) = declaration
            && enum_decl.exported
            && (owner.is_empty() || enum_decl.name.as_str() < owner.as_str())
            && enum_decl
                .variants
                .iter()
                .any(|variant| variant.name == name)
        {
            owner = enum_decl.name.to_string();
        }
    }
    owner
}

/// Std module paired with its prelude namespace type and plural import alias
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Namespace {
    /// Prelude type name (such as `"Array"`)
    pub name: &'static str,
    /// Canonical std module path (such as `"std/array"`)
    pub path: &'static str,
    /// Suggested plural import alias (such as `"Arrays"`)
    pub plural: &'static str,
}

const NAMESPACES: &[Namespace] = &[
    Namespace {
        name: "Array",
        path: "std/array",
        plural: "Arrays",
    },
    Namespace {
        name: "Box",
        path: "std/box",
        plural: "Boxes",
    },
    Namespace {
        name: "Map",
        path: "std/map",
        plural: "Maps",
    },
    Namespace {
        name: "Option",
        path: "std/option",
        plural: "Options",
    },
    Namespace {
        name: "Range",
        path: "std/range",
        plural: "Ranges",
    },
    Namespace {
        name: "Result",
        path: "std/result",
        plural: "Results",
    },
];

/// Returns whether `name` is a prelude namespace type name
#[must_use]
pub fn is_namespace_name(name: &str) -> bool {
    NAMESPACES.iter().any(|namespace| namespace.name == name)
}

/// Returns the [`Namespace`] entry for prelude type `name`, if any
#[must_use]
pub fn find_namespace(name: &str) -> Option<Namespace> {
    NAMESPACES
        .iter()
        .copied()
        .find(|namespace| namespace.name == name)
}

fn alias_taken(checker: &Checker, name: &str) -> bool {
    type_named(checker, name) || is_namespace_name(name)
}

fn suggest_alias(alias: &str, path: &str) -> String {
    let mut suggestion = "";
    for namespace in NAMESPACES {
        if namespace.name == alias {
            suggestion = namespace.plural;
        }
    }
    for namespace in NAMESPACES {
        if namespace.path == path {
            suggestion = namespace.plural;
        }
    }
    if suggestion.is_empty() {
        format!("{alias}s")
    } else {
        suggestion.to_owned()
    }
}

fn build_rename_alias_fix(
    checker: &Checker,
    file: &File,
    import_decl: &ImportDecl,
    suggestion: &str,
) -> Vec<Fix> {
    let scope = checker.current;
    let alias = &import_decl.alias;
    let is_enum = is_declared_enum(checker, alias);
    let std_module: Option<&StdModule> = checker.registry.modules.get(import_decl.path.as_str());
    if alias_taken(checker, suggestion)
        || checker.scopes[scope].modules.contains_key(suggestion)
        || file.facts.in_template.contains(alias)
        || (is_enum && std_module.is_none())
    {
        return Vec::new();
    }
    let length = i32::try_from(alias.chars().count()).unwrap_or(i32::MAX);
    let mut edits = vec![create_edit(
        import_decl.alias_pos,
        move_column(import_decl.alias_pos, length),
        suggestion,
    )];
    if let Some(dot_uses) = file.facts.dot_uses.get(alias) {
        for dot_use in dot_uses {
            let is_constructor = is_enum
                && std_module.is_none_or(|module| !module.functions.contains_key(&dot_use.member));
            if is_constructor {
                continue;
            }
            edits.push(create_edit(
                dot_use.pos,
                move_column(dot_use.pos, length),
                suggestion,
            ));
        }
    }
    vec![create_fix(
        format!("rename the alias to {suggestion}"),
        edits,
    )]
}

fn is_declared_enum(checker: &Checker, name: &str) -> bool {
    let scope = checker.current;
    if let Some(Type::TEnum(_)) = checker.scopes[scope].types.get(name) {
        return true;
    }
    checker.scopes[scope]
        .generics
        .get(name)
        .is_some_and(|&generic| !checker.generics[generic].is_struct)
}

/// Reports `E0421` when an import alias collides with a visible type or namespace name
pub fn check_import_names(checker: &mut Checker, file: &File) {
    let scope = checker.current;
    let imports = Arc::clone(&checker.scopes[scope].imports);
    for import_decl in imports.iter() {
        if import_decl.alias.is_empty() || !alias_taken(checker, &import_decl.alias) {
            continue;
        }
        let suggestion = suggest_alias(&import_decl.alias, &import_decl.path);
        let rename_fixes = build_rename_alias_fix(checker, file, import_decl, &suggestion);
        report_error_fix(
            checker,
            import_decl.pos,
            "E0421",
            rename_fixes,
            &format!(
                "the import alias {} is also a type name; rename it, for example `import * as {suggestion} from {}`",
                import_decl.alias,
                quote_go(&import_decl.written_path)
            ),
        );
    }

    let mut declared: Set<&str> = Set::default();
    for declaration in file.declarations.iter() {
        if let Decl::Func(func_decl) = declaration {
            declared.insert(func_decl.name.as_str());
        }
    }
    for import_decl in imports.iter() {
        let package_scope = source_scope(checker, &import_decl.path);
        let extension = extension_scope(checker, &import_decl.path);
        for name in &import_decl.names {
            let module_scope =
                if extension >= 0 && checker.scopes[extension].exports.contains_key(&name.name) {
                    extension
                } else {
                    package_scope
                };
            let is_alias = checker.scopes[scope].modules.contains_key(&name.local);
            if module_scope >= 0 {
                if !is_exported_func(checker, module_scope, &name.name) {
                    continue;
                }
                if is_alias || alias_taken(checker, &name.local) {
                    report_error(
                        checker,
                        import_decl.pos,
                        "E0423",
                        &format!(
                            "imported name {} is already declared in this module; rename the import with `as`",
                            quote_go(&name.local)
                        ),
                    );
                }
                continue;
            }
            let is_const = checker.scopes[scope].consts.contains_key(&name.local);
            if declared.contains(name.local.as_str())
                || is_const
                || is_alias
                || alias_taken(checker, &name.local)
            {
                report_error(
                    checker,
                    import_decl.pos,
                    "E0423",
                    &format!(
                        "imported name {} is already declared in this module; rename the import with `as`",
                        quote_go(&name.local)
                    ),
                );
            }
        }
    }
}

fn is_exported_func(checker: &Checker, module_scope: i32, name: &str) -> bool {
    checker.scopes[module_scope]
        .exports
        .get(name)
        .is_some_and(|&index| {
            matches!(
                checker.scopes[module_scope].declarations[index],
                Decl::Func(_)
            )
        })
}
