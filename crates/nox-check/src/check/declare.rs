//! Declaration passes across package modules (`check/declare.nra`)

use std::sync::{Arc, OnceLock};

use nox_project::modules::{Package, SourceModule};
use nox_syntax::ast::{Decl, DistinctDecl, FieldDecl, File, FuncDecl, Pos, VariantDecl};
use nox_syntax::parser::{Diagnostic, Parsed, parse_arc, quote_go, shift_parsed_ids};
use smol_str::SmolStr;

use crate::check::buildconditions::{apply_build_target, resolve_function_target};
use crate::check::check::{
    Checker, ConstInfo, DeclaredPackage, FuncInfo, ProgramFunc, enter, finish,
    module_interface_hash, new_checker, new_scope, report_error, report_error_in,
    set_parameter_type,
};
use crate::check::constgenerics::mark_constant_parameters;
use crate::check::dynamic::flush_dynamic_traits;
use crate::check::generics::{make_env, make_parameters};
use crate::check::refinements::check_module_refinements;
use crate::check::resolve::{
    build_generic, resolve_alias, resolve_fields, resolve_signature, resolve_type, resolve_variants,
};
use crate::check::scopes::{
    check_entries, check_import_names, check_imported_consts, check_type_name, collect_exports,
    declare_type, import_modules, type_named,
};
use crate::check::traits::{declare_traits, flush_map_keys, func_bounds, resolve_traits};
use crate::check::typebounds::{declare_module_bounds, flush_type_bounds};
use crate::collections::{Map, Set};
use crate::driver::buildtarget::BuildTarget;
use crate::types::{
    AliasInfo, DistinctInfo, EnumInfo, GenericInfo, GenericState, StructInfo, Type,
};

const PRELUDE: &str = "
trait Equatable {
  function equals(a: Self, b: Self): bool
}

trait Hashable {
  function hash(value: Self): int
}

trait Ordered {
  function compare(a: Self, b: Self): Ordering
}

trait Show {
  function show(value: Self): string
}

trait Sendable {}

enum Ordering derives Show, Ordered {
  Less
  Equal
  Greater
}

enum Option<T> derives Show, Ordered {
  Some(value: T)
  None
}

enum Result<T, E> derives Show, Ordered {
  Ok(value: T)
  Err(error: E)
}
";

static PRELUDE_PARSED: OnceLock<Result<Parsed, Diagnostic>> = OnceLock::new();

/// Creates a checker initialized with the package prelude scope and ID counter
#[must_use]
pub fn new_package_checker(package: &Package) -> Checker {
    let mut parsed = match PRELUDE_PARSED.get_or_init(|| parse_arc(Arc::from(PRELUDE), 0)) {
        Ok(cached) => cached.clone(),
        Err(diagnostic) => {
            let mut checker = new_checker(package.next_id);
            report_error_in(
                &mut checker,
                "prelude",
                diagnostic.pos,
                diagnostic.code,
                &diagnostic.message,
            );
            return checker;
        }
    };
    shift_parsed_ids(&mut parsed, package.next_id);
    let mut checker = new_checker(parsed.next_id);
    checker.package_name = SmolStr::new(&package.name);
    checker.single = package.single;
    for dependency_name in &package.dependency_names {
        checker
            .dependency_names
            .insert(SmolStr::new(dependency_name));
    }
    let scope = new_scope(
        &mut checker,
        "",
        "prelude",
        false,
        Arc::clone(&parsed.file.arena),
        Arc::from([]),
        Arc::clone(&parsed.file.declarations),
    );
    enter(&mut checker, scope);
    declare_module(&mut checker, &parsed.file);
    checker
}

/// Creates a scope for `module`, collects its exports, and registers its declarations
pub fn declare_source_module(checker: &mut Checker, module: &SourceModule) {
    let scope = new_scope(
        checker,
        &module.path,
        &module.file,
        true,
        Arc::clone(&module.parsed.ast.arena),
        Arc::clone(&module.imports),
        Arc::clone(&module.parsed.ast.declarations),
    );
    checker.scopes[scope].exports = collect_exports(&module.parsed.ast.declarations);
    enter(checker, scope);
    declare_module(checker, &module.parsed.ast);
}

/// Populates imports and top-level type, trait, constant, and function declarations for `file`
pub fn declare_module(checker: &mut Checker, file: &File) {
    checker.scopes[checker.current].facts = Arc::new(file.facts.clone());
    import_modules(checker, file);
    let mut made = Vec::with_capacity(file.declarations.len());
    let mut own = Vec::new();
    for declaration in file.declarations.iter() {
        let mut ty = Type::TVoid;
        match declaration {
            Decl::Struct(struct_decl) => {
                if struct_decl.type_parameters.is_empty() {
                    let struct_index = checker.structs.push(StructInfo {
                        name: struct_decl.name.clone(),
                        module: mod_path(checker),
                        scope: checker.current,
                        pos: decl_pos(checker, struct_decl.pos),
                        opaque: struct_decl.opaque,
                        tuple: false,
                        arguments: Vec::new(),
                        generic: -1,
                        fields: Vec::new(),
                    });
                    ty = Type::TStruct(struct_index);
                    declare_type(checker, struct_decl.pos, &struct_decl.name, ty.clone());
                    checker.concrete.push(ty.clone());
                } else {
                    own.push(declare_generic(
                        checker,
                        GenericSpec {
                            pos: struct_decl.pos,
                            name: struct_decl.name.clone(),
                            type_parameters: &struct_decl.type_parameters,
                            constants: &struct_decl.constant_parameters,
                            is_struct: true,
                            opaque: struct_decl.opaque,
                            fields: &struct_decl.fields,
                            variants: &[],
                        },
                    ));
                }
            }
            Decl::Distinct(distinct_decl) => {
                let distinct_index = checker.distincts.push(DistinctInfo {
                    name: distinct_decl.name.clone(),
                    module: mod_path(checker),
                    opaque: distinct_decl.opaque,
                    base: None,
                    refined: !distinct_decl.refinement.is_empty(),
                    tests: Vec::new(),
                    described: Vec::new(),
                    hull: None,
                });
                ty = Type::TDistinct(distinct_index);
                declare_type(checker, distinct_decl.pos, &distinct_decl.name, ty.clone());
            }
            Decl::Alias(alias_decl) => {
                check_type_name(checker, alias_decl.pos, &alias_decl.name);
                let alias_scope = checker.current;
                let alias = checker.aliases.push(AliasInfo {
                    name: alias_decl.name.clone(),
                    module: mod_path(checker),
                    scope: alias_scope,
                    pos: alias_decl.pos,
                    type_parameters: alias_decl.type_parameters.clone(),
                    body: alias_decl.body.clone(),
                    state: 0,
                    r#type: Type::TVoid,
                });
                checker.scopes[alias_scope]
                    .aliases
                    .insert(alias_decl.name.clone(), alias);
            }
            Decl::Enum(enum_decl) => {
                check_constructor_names(checker, &enum_decl.name, &enum_decl.variants);
                if enum_decl.type_parameters.is_empty() {
                    let enum_index = checker.enums.push(EnumInfo {
                        name: enum_decl.name.clone(),
                        module: mod_path(checker),
                        scope: checker.current,
                        pos: decl_pos(checker, enum_decl.pos),
                        arguments: Vec::new(),
                        generic: -1,
                        variants: Vec::new(),
                    });
                    ty = Type::TEnum(enum_index);
                    declare_type(checker, enum_decl.pos, &enum_decl.name, ty.clone());
                    checker.concrete.push(ty.clone());
                } else {
                    own.push(declare_generic(
                        checker,
                        GenericSpec {
                            pos: enum_decl.pos,
                            name: enum_decl.name.clone(),
                            type_parameters: &enum_decl.type_parameters,
                            constants: &[],
                            is_struct: false,
                            opaque: false,
                            fields: &[],
                            variants: &enum_decl.variants,
                        },
                    ));
                }
            }
            _ => {}
        }
        made.push(ty);
    }
    declare_traits(checker, file);
    declare_module_bounds(checker, file);
    check_import_names(checker, file);
    for (index, declaration) in file.declarations.iter().enumerate() {
        let ty = &made[index];
        match declaration {
            Decl::Struct(struct_decl) => {
                if let Type::TStruct(struct_index) = *ty {
                    let fields = resolve_fields(checker, &struct_decl.fields);
                    checker.structs[struct_index].fields = fields;
                }
            }
            Decl::Enum(enum_decl) => {
                if let Type::TEnum(enum_index) = *ty {
                    let variants = resolve_variants(checker, &enum_decl.variants);
                    checker.enums[enum_index].variants = variants;
                }
            }
            Decl::Distinct(distinct_decl) => resolve_distinct(checker, distinct_decl, ty),
            Decl::Alias(alias_decl) => {
                if let Some(&alias) = checker.scopes[checker.current]
                    .aliases
                    .get(&alias_decl.name)
                {
                    resolve_alias(checker, alias, alias_decl.pos);
                }
            }
            Decl::Func(func_decl) => declare_func(checker, func_decl),
            _ => {}
        }
    }
    declare_consts(checker, file);
    check_module_refinements(checker, file, &made);
    for generic in own {
        build_generic(checker, generic);
    }
    resolve_traits(checker, file);
}

fn check_constructor_names(checker: &mut Checker, enum_name: &str, variants: &[VariantDecl]) {
    let mut seen: Set<SmolStr> = Set::default();
    for variant in variants {
        if !seen.insert(variant.name.clone()) {
            report_error(
                checker,
                variant.pos,
                "E0194",
                &format!(
                    "enum {enum_name} declares the constructor {} twice",
                    quote_go(&variant.name)
                ),
            );
        }
    }
}

fn mod_path(checker: &Checker) -> SmolStr {
    checker.scopes[checker.current].path.clone()
}

fn decl_pos(checker: &Checker, pos: Pos) -> Pos {
    if checker.scopes[checker.current].path.is_empty() {
        Pos { line: 0, column: 0 }
    } else {
        pos
    }
}

struct GenericSpec<'a> {
    pos: Pos,
    name: SmolStr,
    type_parameters: &'a [SmolStr],
    constants: &'a [SmolStr],
    is_struct: bool,
    opaque: bool,
    fields: &'a [FieldDecl],
    variants: &'a [VariantDecl],
}

fn declare_generic(checker: &mut Checker, spec: GenericSpec<'_>) -> i32 {
    let parameters = make_parameters(checker, spec.type_parameters);
    mark_constant_parameters(checker, &parameters, spec.constants);
    check_type_name(checker, spec.pos, &spec.name);
    let generic = checker.generics.push(GenericInfo {
        name: spec.name.clone(),
        module: mod_path(checker),
        scope: checker.current,
        pos: spec.pos,
        parameters,
        is_struct: spec.is_struct,
        opaque: spec.opaque,
        field_declarations: Arc::from(spec.fields),
        variant_declarations: Arc::from(spec.variants),
        state: GenericState::Unbuilt,
        pending: Vec::new(),
        fields: Vec::new(),
        variants: Vec::new(),
    });
    let scope = checker.current;
    checker.scopes[scope].generics.insert(spec.name, generic);
    generic
}

fn resolve_distinct(checker: &mut Checker, distinct_decl: &DistinctDecl, ty: &Type) {
    let mut base = resolve_type(checker, &distinct_decl.base);
    if let Type::TDistinct(base_index) = base
        && checker.distincts[base_index].base.is_none()
    {
        report_error(
            checker,
            distinct_decl.pos,
            "E0120",
            &format!(
                "distinct type {} cannot be defined in terms of itself",
                distinct_decl.name
            ),
        );
        base = Type::TInt;
    }
    if let Type::TDistinct(index) = *ty {
        checker.distincts[index].base = Some(base);
    }
}

fn declare_func(checker: &mut Checker, func_decl: &Arc<FuncDecl>) {
    let scope = checker.current;
    if checker.scopes[scope]
        .functions
        .contains_key(&func_decl.name)
    {
        report_error(
            checker,
            func_decl.pos,
            "E0102",
            &format!("function {} is declared twice", quote_go(&func_decl.name)),
        );
    }
    checker.environment.clear();
    let mut type_parameters = Vec::new();
    if !func_decl.type_parameters.is_empty() {
        type_parameters = make_parameters(checker, &func_decl.type_parameters);
        mark_constant_parameters(checker, &type_parameters, &func_decl.constant_parameters);
        func_bounds(checker, func_decl, &type_parameters);
        checker.environment = make_env(checker, &type_parameters);
    }
    let index = checker.functions.push(FuncInfo {
        name: func_decl.name.clone(),
        module: mod_path(checker),
        scope,
        declaration: Arc::clone(func_decl),
        type_parameters: type_parameters.clone(),
        result: Type::TVoid,
        self_type: None,
    });
    let signature = resolve_signature(checker, func_decl, index, true);
    for (param, param_type) in func_decl.parameters.iter().zip(signature.parameters) {
        set_parameter_type(checker, param.id, param_type);
    }
    checker.functions[index].result = signature.result;
    resolve_function_target(checker, index, func_decl);
    checker.environment.clear();
    checker.scopes[scope]
        .functions
        .insert(func_decl.name.clone(), index);
    if type_parameters.is_empty() {
        checker
            .program_functions
            .push(ProgramFunc::PlainFunc(index));
    }
}

fn declare_consts(checker: &mut Checker, file: &File) {
    check_imported_consts(checker, file);
    let scope = checker.current;
    for declaration in file.declarations.iter() {
        if let Decl::Const(const_decl) = declaration {
            let is_function = checker.scopes[scope]
                .functions
                .contains_key(&const_decl.name);
            let is_const = checker.scopes[scope].consts.contains_key(&const_decl.name);
            if is_const || is_function || type_named(checker, &const_decl.name) {
                report_error(
                    checker,
                    const_decl.pos,
                    "E0190",
                    &format!("constant {} is declared twice", quote_go(&const_decl.name)),
                );
                continue;
            }
            let index = checker.consts.push(ConstInfo {
                name: const_decl.name.clone(),
                module: mod_path(checker),
                scope,
                declaration: Arc::clone(const_decl),
                declared_type: None,
                state: 0,
                value_type: None,
            });
            checker.scopes[scope]
                .consts
                .insert(const_decl.name.clone(), index);
        }
    }
}

/// Resolves explicit type annotations on top-level `const` declarations across all modules
pub fn declare_const_types(checker: &mut Checker) {
    for scope in 1..checker.scopes.len() {
        enter(checker, scope);
        let declarations = Arc::clone(&checker.scopes[scope].declarations);
        for declaration in declarations.iter() {
            if let Decl::Const(const_decl) = declaration
                && let Some(type_expr) = &const_decl.ty
            {
                let ty = resolve_type(checker, type_expr);
                if let Some(&index) = checker.scopes[scope].consts.get(&const_decl.name)
                    && checker.consts[index].declaration.pos == const_decl.pos
                {
                    checker.consts[index].declared_type = Some(ty);
                }
            }
        }
    }
}

/// Declares the prelude and all modules of `package`, then flushes map keys and type bounds
#[must_use]
pub fn declare_package(package: &Package) -> Checker {
    let mut checker = new_package_checker(package);
    if !checker.errors.is_empty() && checker.scopes.is_empty() {
        return checker;
    }
    for module in &package.modules {
        declare_source_module(&mut checker, module);
    }
    declare_const_types(&mut checker);
    flush_map_keys(&mut checker);
    flush_type_bounds(&mut checker);
    flush_dynamic_traits(&mut checker);
    check_entries(&mut checker, package);
    let concrete = checker.concrete.clone();
    finish(&mut checker, concrete);
    checker
}

/// Runs the declaration pass with cancellation checks and records per-module interface hashes
#[must_use]
pub fn declare_package_with(
    package: &Package,
    target: &BuildTarget,
    interrupt: &dyn Fn(),
) -> DeclaredPackage {
    let mut checker = new_package_checker(package);
    checker.build_target = target.clone();
    let mut interface_hashes = Map::default();
    if !checker.errors.is_empty() && checker.scopes.is_empty() {
        return DeclaredPackage {
            checker: Arc::new(checker),
            interface_hashes,
        };
    }
    for source_module in &package.modules {
        interrupt();
        let module = apply_build_target(source_module, target);
        interface_hashes.insert(SmolStr::new(&module.path), module_interface_hash(&module));
        declare_source_module(&mut checker, &module);
    }
    declare_const_types(&mut checker);
    flush_map_keys(&mut checker);
    flush_type_bounds(&mut checker);
    flush_dynamic_traits(&mut checker);
    check_entries(&mut checker, package);
    let concrete = checker.concrete.clone();
    finish(&mut checker, concrete);
    DeclaredPackage {
        checker: Arc::new(checker),
        interface_hashes,
    }
}
