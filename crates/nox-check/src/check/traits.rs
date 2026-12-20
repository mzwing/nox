//! Traits, trait implementations, derives, and map-key rules (`check/traits.nra`)

use std::fmt::Write as _;
use std::sync::Arc;

use nox_project::deriveshape::{HIDDEN_SHAPE, is_shape_derive};
use nox_syntax::ast::{Decl, EnumDecl, File, FuncDecl, ImplDecl, Pos, TraitDecl, TypeExpr};
use nox_syntax::parser::quote_go;
use smol_str::SmolStr;

use crate::check::check::{
    Checker, ProgramFunc, check_mutable_type, contains_type_parameter, find_shared_parameter,
    is_contents_type, lookup_generic, lookup_trait, lookup_type, report_error, report_error_in,
    set_parameter_type, std_trait, type_string,
};
use crate::check::genericimpl::{
    check_implement_head, create_implement_environment, register_implement_member,
};
use crate::check::generics::make_env;
use crate::check::resolve::{report_unknown_type, resolve_opt, resolve_type, substitute};
use crate::check::threadcheck::{
    describe_compare, describe_handle, is_sendable, is_sendable_trait, is_thread_handle,
    report_sendable_written,
};
use crate::check::unsafecode::flush_pointer_elements;
use crate::collections::{Map, Set};
use crate::types::{
    Field, ImplFunc, ImplInfo, ImplRef, ParamInfo, TraitFunc, TraitInfo, Type, TypeTraits, type_key,
};

fn is_derivable(name: &str) -> bool {
    matches!(name, "Equatable" | "Hashable" | "Ordered" | "Show")
}

fn mod_path(checker: &Checker) -> SmolStr {
    checker.scopes[checker.current].path.clone()
}

const fn type_name_pos() -> Pos {
    Pos { line: 0, column: 0 }
}

fn owns_type(checker: &Checker, info: &TypeTraits) -> bool {
    info.module == checker.scopes[checker.current].path
}

fn trait_named(checker: &mut Checker, type_expr: &TypeExpr) -> i32 {
    let trait_index = lookup_trait(checker, &type_expr.name);
    if trait_index < 0 {
        report_error(
            checker,
            type_expr.pos,
            "E0505",
            &format!("unknown trait {}", quote_go(&type_expr.name)),
        );
    }
    trait_index
}

#[must_use]
pub(crate) fn find_trait_func(checker: &Checker, trait_index: i32, name: &str) -> i32 {
    let mut found = -1;
    for (index, func) in checker.traits[trait_index].functions.iter().enumerate() {
        if func.name == name {
            found = i32::try_from(index).unwrap_or(-1);
        }
    }
    found
}

fn type_traits_key(checker: &Checker, ty: &Type) -> String {
    match ty {
        Type::TStruct(index) => {
            format!(
                "{}|{}",
                checker.structs[*index].module, checker.structs[*index].name
            )
        }
        Type::TEnum(index) => {
            format!(
                "{}|{}",
                checker.enums[*index].module, checker.enums[*index].name
            )
        }
        Type::TDistinct(index) => {
            format!(
                "{}|{}",
                checker.distincts[*index].module, checker.distincts[*index].name
            )
        }
        _ => String::new(),
    }
}

pub(crate) fn find_type_traits(checker: &mut Checker, ty: &Type) -> i32 {
    let key = type_traits_key(checker, ty);
    if key.is_empty() {
        return -1;
    }
    if let Some(&index) = checker.type_trait_index.get(&key) {
        return index;
    }
    if let Type::TStruct(struct_index) = ty
        && checker.structs[*struct_index].tuple
    {
        let mut derived: Set<i32> = Set::default();
        let ordered = std_trait(checker, "Ordered");
        let show = std_trait(checker, "Show");
        if ordered >= 0 {
            derived.insert(ordered);
        }
        if show >= 0 {
            derived.insert(show);
        }
        let info = TypeTraits {
            name: SmolStr::new_static("Tuple"),
            module: SmolStr::default(),
            pos: type_name_pos(),
            generic: true,
            implementation_expressions: Vec::new(),
            derived_expressions: Vec::new(),
            listed: Set::default(),
            derived,
            blocks: Map::default(),
        };
        return add_type_traits_entry(checker, key, info);
    }
    -1
}

fn type_traits_at(checker: &Checker, key: &str) -> i32 {
    checker.type_trait_index.get(key).copied().unwrap_or(-1)
}

fn add_type_traits_entry(checker: &mut Checker, key: String, info: TypeTraits) -> i32 {
    if let Some(&index) = checker.type_trait_index.get(&key) {
        checker.type_traits[index] = info;
        return index;
    }
    let new_index = checker.type_traits.push(info);
    checker.type_trait_index.insert(key, new_index);
    new_index
}

pub(crate) fn declare_traits(checker: &mut Checker, file: &File) {
    let module_path = mod_path(checker);
    for declaration in file.declarations.iter() {
        match declaration {
            Decl::Trait(trait_decl) => declare_trait(checker, trait_decl, &module_path),
            Decl::Struct(struct_decl) => {
                let info = TypeTraits {
                    name: struct_decl.name.clone(),
                    module: module_path.clone(),
                    pos: struct_decl.pos,
                    generic: !struct_decl.type_parameters.is_empty(),
                    implementation_expressions: struct_decl.implementations.clone(),
                    derived_expressions: struct_decl.derived.clone(),
                    listed: Set::default(),
                    derived: Set::default(),
                    blocks: Map::default(),
                };
                add_type_traits_entry(checker, format!("{module_path}|{}", struct_decl.name), info);
            }
            Decl::Enum(enum_decl) => {
                let info = TypeTraits {
                    name: enum_decl.name.clone(),
                    module: module_path.clone(),
                    pos: enum_decl.pos,
                    generic: !enum_decl.type_parameters.is_empty(),
                    implementation_expressions: enum_decl.implementations.clone(),
                    derived_expressions: enum_decl.derived.clone(),
                    listed: Set::default(),
                    derived: Set::default(),
                    blocks: Map::default(),
                };
                add_type_traits_entry(checker, format!("{module_path}|{}", enum_decl.name), info);
            }
            Decl::Distinct(distinct_decl) => {
                let info = TypeTraits {
                    name: distinct_decl.name.clone(),
                    module: module_path.clone(),
                    pos: distinct_decl.pos,
                    generic: false,
                    implementation_expressions: distinct_decl.implementations.clone(),
                    derived_expressions: distinct_decl.derived.clone(),
                    listed: Set::default(),
                    derived: Set::default(),
                    blocks: Map::default(),
                };
                add_type_traits_entry(
                    checker,
                    format!("{module_path}|{}", distinct_decl.name),
                    info,
                );
            }
            _ => {}
        }
    }
    for declaration in file.declarations.iter() {
        match declaration {
            Decl::Distinct(decl) => {
                declare_listed(checker, &format!("{module_path}|{}", decl.name));
            }
            Decl::Struct(decl) => declare_listed(checker, &format!("{module_path}|{}", decl.name)),
            Decl::Enum(decl) => declare_listed(checker, &format!("{module_path}|{}", decl.name)),
            _ => {}
        }
    }
}

fn declare_trait(checker: &mut Checker, trait_decl: &Arc<TraitDecl>, module_path: &SmolStr) {
    let is_type = lookup_type(checker, &trait_decl.name).is_some();
    let is_generic = lookup_generic(checker, &trait_decl.name).is_some();
    if lookup_trait(checker, &trait_decl.name) >= 0 || is_type || is_generic {
        report_error(
            checker,
            trait_decl.pos,
            "E0500",
            &format!("{} is declared twice", quote_go(&trait_decl.name)),
        );
        return;
    }
    let self_parameter = checker.parameters.push(ParamInfo {
        name: SmolStr::new_static("Self"),
        is_constant: false,
    });
    let info = TraitInfo {
        name: trait_decl.name.clone(),
        module: module_path.clone(),
        std: module_path.is_empty() && is_derivable(&trait_decl.name),
        declaration: Arc::clone(trait_decl),
        self_parameter,
        functions: Vec::new(),
    };
    let index = checker.traits.push(info);
    let scope = checker.current;
    checker.scopes[scope]
        .traits
        .insert(trait_decl.name.clone(), index);
}

fn declare_listed(checker: &mut Checker, key: &str) {
    let entry_index = type_traits_at(checker, key);
    if entry_index < 0 {
        return;
    }
    checker.type_traits[entry_index].listed.clear();
    checker.type_traits[entry_index].derived.clear();
    checker.type_traits[entry_index].blocks.clear();
    let type_name = checker.type_traits[entry_index].name.clone();
    let impl_exprs = checker.type_traits[entry_index]
        .implementation_expressions
        .clone();
    let derived_exprs = checker.type_traits[entry_index].derived_expressions.clone();
    for type_expr in &impl_exprs {
        let trait_index = trait_named(checker, type_expr);
        if trait_index < 0 {
            continue;
        }
        if is_sendable_trait(checker, trait_index) {
            report_sendable_written(checker, type_expr.pos, "implements");
            continue;
        }
        if checker.type_traits[entry_index]
            .listed
            .contains(&trait_index)
        {
            let message = format!(
                "{} is listed twice in `implements`",
                checker.traits[trait_index].name
            );
            report_error(checker, type_expr.pos, "E0501", &message);
        }
        checker.type_traits[entry_index].listed.insert(trait_index);
    }
    for type_expr in &derived_exprs {
        let mut trait_index = derived_trait(checker, type_expr);
        if trait_index < 0 {
            trait_index = trait_named(checker, type_expr);
        }
        if trait_index < 0 {
            continue;
        }
        if is_sendable_trait(checker, trait_index) {
            report_sendable_written(checker, type_expr.pos, "derives");
            continue;
        }
        if !checker.traits[trait_index].std && !is_shape_trait(checker, trait_index) {
            let trait_name = &checker.traits[trait_index].name;
            let message = format!(
                "{trait_name} cannot be derived; only Equatable, Hashable, Ordered, Show and Shape can. List it in `implements` and write `implement {trait_name} for {type_name}`"
            );
            report_error(checker, type_expr.pos, "E0503", &message);
            continue;
        }
        if checker.type_traits[entry_index]
            .derived
            .contains(&trait_index)
        {
            let message = format!(
                "{} is listed twice in `derives`",
                checker.traits[trait_index].name
            );
            report_error(checker, type_expr.pos, "E0504", &message);
        }
        checker.type_traits[entry_index].derived.insert(trait_index);
    }
}

fn derived_trait(checker: &Checker, type_expr: &TypeExpr) -> i32 {
    let trait_index = lookup_trait(checker, &type_expr.name);
    if trait_index < 0 && is_shape_derive(type_expr) {
        return lookup_trait(checker, HIDDEN_SHAPE);
    }
    trait_index
}

pub(crate) fn func_bounds(checker: &mut Checker, func_decl: &FuncDecl, type_parameters: &[i32]) {
    for (i, param_bounds) in func_decl.bounds.iter().enumerate() {
        let Some(&type_param) = type_parameters.get(i) else {
            continue;
        };
        let mut seen: Set<i32> = Set::default();
        for type_expr in param_bounds {
            let trait_index = trait_named(checker, type_expr);
            if trait_index < 0 {
                continue;
            }
            if !seen.insert(trait_index) {
                let message = format!(
                    "{} is listed twice in the constraint of {}",
                    checker.traits[trait_index].name, func_decl.type_parameters[i]
                );
                report_error(checker, type_expr.pos, "E0506", &message);
                continue;
            }
            checker
                .bounds
                .entry(type_param)
                .or_default()
                .push(trait_index);
        }
    }
}

pub(crate) fn resolve_traits(checker: &mut Checker, file: &File) {
    let module_path = mod_path(checker);
    for declaration in file.declarations.iter() {
        if let Decl::Trait(trait_decl) = declaration
            && let Some(&trait_index) = checker.scopes[checker.current].traits.get(&trait_decl.name)
            && checker.traits[trait_index].module == module_path
            && checker.traits[trait_index].declaration.pos == trait_decl.pos
        {
            resolve_trait_decl(checker, trait_index);
        }
    }
    for declaration in file.declarations.iter() {
        if let Decl::Impl(impl_decl) = declaration {
            resolve_impl(checker, impl_decl);
        }
    }
    if module_path.is_empty() {
        return;
    }
    for declaration in file.declarations.iter() {
        match declaration {
            Decl::Struct(struct_decl) => {
                let ty = if struct_decl.type_parameters.is_empty() {
                    lookup_type(checker, &struct_decl.name)
                        .cloned()
                        .unwrap_or(Type::TVoid)
                } else {
                    Type::TVoid
                };
                check_listed(checker, &module_path, &struct_decl.name, &ty);
            }
            Decl::Enum(enum_decl) => {
                let ty = if enum_decl.type_parameters.is_empty() {
                    lookup_type(checker, &enum_decl.name)
                        .cloned()
                        .unwrap_or(Type::TVoid)
                } else {
                    Type::TVoid
                };
                check_listed(checker, &module_path, &enum_decl.name, &ty);
                check_shape_tags(checker, enum_decl);
            }
            Decl::Distinct(distinct_decl) => {
                let ty = lookup_type(checker, &distinct_decl.name)
                    .cloned()
                    .unwrap_or(Type::TVoid);
                check_listed(checker, &module_path, &distinct_decl.name, &ty);
            }
            _ => {}
        }
    }
}

fn check_listed(checker: &mut Checker, module_path: &str, name: &str, ty: &Type) {
    let entry_index = type_traits_at(checker, &format!("{module_path}|{name}"));
    if entry_index < 0 {
        return;
    }
    let info_name = checker.type_traits[entry_index].name.clone();
    let impl_exprs = checker.type_traits[entry_index]
        .implementation_expressions
        .clone();
    let derived_exprs = checker.type_traits[entry_index].derived_expressions.clone();

    for type_expr in &impl_exprs {
        let trait_index = lookup_trait(checker, &type_expr.name);
        if trait_index >= 0
            && !is_sendable_trait(checker, trait_index)
            && !checker.type_traits[entry_index]
                .blocks
                .contains_key(&trait_index)
            && !checker.type_traits[entry_index]
                .derived
                .contains(&trait_index)
        {
            let trait_name = &checker.traits[trait_index].name;
            let mut message = format!(
                "{info_name} implements {trait_name} but has no `implement {trait_name} for {info_name}` block"
            );
            if checker.traits[trait_index].std || is_shape_trait(checker, trait_index) {
                let _ = write!(message, " or `derives {trait_name}`");
            }
            report_error(checker, type_expr.pos, "E0507", &message);
        }
    }

    for type_expr in &derived_exprs {
        let trait_index = derived_trait(checker, type_expr);
        if trait_index < 0
            || !checker.type_traits[entry_index]
                .derived
                .contains(&trait_index)
        {
            continue;
        }
        if checker.type_traits[entry_index]
            .blocks
            .contains_key(&trait_index)
        {
            let message = format!(
                "{info_name} both derives and implements {}; keep one",
                checker.traits[trait_index].name
            );
            report_error(checker, type_expr.pos, "E0508", &message);
            continue;
        }
        if let Type::TDistinct(distinct_index) = ty {
            if let Some(base) = checker.distincts[*distinct_index].base.clone()
                && !type_implements(checker, &base, trait_index)
            {
                let trait_name = &checker.traits[trait_index].name;
                let base_text = type_string(checker, &base);
                report_error(
                    checker,
                    type_expr.pos,
                    "E1012",
                    &format!(
                        "cannot derive {trait_name} for {info_name}: its base type {base_text} does not implement {trait_name}"
                    ),
                );
            }
            continue;
        }
        if is_shape_trait(checker, trait_index) {
            for field in shape_checked_fields(checker, name, ty) {
                let reason = shape_problem(checker, &field.ty, trait_index);
                if !reason.is_empty() {
                    let message = format!(
                        "cannot derive Shape for {info_name}: field {} has type {}, which does not implement Shape: {reason}",
                        quote_go(&field.name),
                        type_string(checker, &field.ty)
                    );
                    report_error(checker, type_expr.pos, "E0531", &message);
                }
            }
            continue;
        }
        if *ty == Type::TVoid {
            continue;
        }
        for field in list_fields(checker, ty) {
            if !type_implements(checker, &field.ty, trait_index) {
                let trait_name = &checker.traits[trait_index].name;
                let message = format!(
                    "cannot derive {trait_name} for {info_name}: field {} has type {}, which does not implement {trait_name}",
                    quote_go(&field.name),
                    type_string(checker, &field.ty)
                );
                report_error(checker, type_expr.pos, "E0509", &message);
            }
        }
    }
}

fn shape_checked_fields(checker: &Checker, name: &str, ty: &Type) -> Vec<Field> {
    if *ty != Type::TVoid {
        return list_fields(checker, ty);
    }
    let mut out = Vec::new();
    if let Some(generic) = lookup_generic(checker, name) {
        let info = &checker.generics[generic];
        let mut fields = info.fields.clone();
        for variant in &info.variants {
            fields.extend(variant.fields.iter().cloned());
        }
        for field in fields {
            if !contains_type_parameter(checker, &field.ty) {
                out.push(field);
            }
        }
    }
    out
}

fn shape_derived_index(checker: &Checker, name: &str) -> i32 {
    let entry_index = type_traits_at(checker, &format!("{}|{name}", mod_path(checker)));
    let shape = lookup_trait(checker, HIDDEN_SHAPE);
    if entry_index < 0 || shape < 0 {
        return -1;
    }
    if !checker.type_traits[entry_index].derived.contains(&shape) {
        return -1;
    }
    shape
}

fn check_shape_tags(checker: &mut Checker, enum_decl: &EnumDecl) {
    if shape_derived_index(checker, &enum_decl.name) < 0 {
        return;
    }
    for variant in &enum_decl.variants {
        for field in &variant.fields {
            if field.name == "type" {
                report_error(
                    checker,
                    field.pos,
                    "E0532",
                    &format!(
                        "{} derives Shape, so {}.{} cannot have a field named \"type\": the encoding writes the constructor name there",
                        enum_decl.name, enum_decl.name, variant.name
                    ),
                );
            }
        }
    }
}

pub(crate) fn shape_derive_holds(checker: &mut Checker, type_name: &str) -> bool {
    let shape = shape_derived_index(checker, type_name);
    if shape < 0 {
        return false;
    }
    let ty = lookup_type(checker, type_name)
        .cloned()
        .unwrap_or(Type::TVoid);
    if let Type::TDistinct(distinct_index) = ty {
        return checker.distincts[distinct_index]
            .base
            .clone()
            .is_some_and(|base| type_implements(checker, &base, shape));
    }
    for field in shape_checked_fields(checker, type_name, &ty) {
        if !type_implements(checker, &field.ty, shape) {
            return false;
        }
    }
    let variants = match ty {
        Type::TEnum(enum_index) => checker.enums[enum_index].variants.clone(),
        _ => lookup_generic(checker, type_name).map_or_else(Vec::new, |generic| {
            checker.generics[generic].variants.clone()
        }),
    };
    !variants
        .iter()
        .flat_map(|v| v.fields.iter())
        .any(|f| f.name == "type")
}

fn contains_param(checker: &Checker, ty: &Type, param: i32) -> bool {
    match ty {
        Type::TParam(found) => *found == param,
        Type::TArray(element) | Type::TBox(element) | Type::TPtr(element) => {
            contains_param(checker, element, param)
        }
        Type::TFixedArray(pair) => contains_param(checker, &pair.0, param),
        Type::TMap(pair) => {
            contains_param(checker, &pair.0, param) || contains_param(checker, &pair.1, param)
        }
        Type::TFunc(func) => {
            any_param(checker, &func.parameters, param)
                || contains_param(checker, &func.result, param)
        }
        Type::TStruct(index) => any_param(checker, &checker.structs[*index].arguments, param),
        Type::TEnum(index) => any_param(checker, &checker.enums[*index].arguments, param),
        _ => false,
    }
}

fn any_param(checker: &Checker, types: &[Type], param: i32) -> bool {
    types.iter().any(|ty| contains_param(checker, ty, param))
}

fn resolve_trait_decl(checker: &mut Checker, trait_index: i32) {
    let trait_decl = Arc::clone(&checker.traits[trait_index].declaration);
    let name = checker.traits[trait_index].name.clone();
    let self_parameter = checker.traits[trait_index].self_parameter;
    let mut env = Map::default();
    env.insert(SmolStr::new_static("Self"), Type::TParam(self_parameter));
    checker.environment = env;
    let mut seen: Set<SmolStr> = Set::default();
    for func_decl in &trait_decl.functions {
        if !func_decl.type_parameters.is_empty() {
            report_error(
                checker,
                func_decl.pos,
                "E0510",
                "trait functions cannot have type parameters in this compiler yet",
            );
        }
        if !seen.insert(func_decl.name.clone()) {
            report_error(
                checker,
                func_decl.pos,
                "E0511",
                &format!(
                    "{name} declares function {} twice",
                    quote_go(&func_decl.name)
                ),
            );
        }
        let mut parameters = Vec::with_capacity(func_decl.parameters.len());
        let mut mentions_self = false;
        for param in &func_decl.parameters {
            let param_type = resolve_opt(checker, param.ty.as_ref());
            set_parameter_type(checker, param.id, param_type.clone());
            if param.is_mutable {
                check_mutable_type(checker, param.pos, &param_type, self_parameter);
            }
            if contains_param(checker, &param_type, self_parameter) {
                mentions_self = true;
            }
            parameters.push(param_type);
        }
        let result = resolve_opt(checker, func_decl.result.as_ref());
        if contains_param(checker, &result, self_parameter) {
            mentions_self = true;
        }
        if !mentions_self {
            report_error(
                checker,
                func_decl.pos,
                "E0512",
                &format!(
                    "{name}.{} must use Self in a parameter or its result, so a call can tell which implementation to run",
                    func_decl.name
                ),
            );
        }
        checker.traits[trait_index].functions.push(TraitFunc {
            name: func_decl.name.clone(),
            declaration: Arc::clone(func_decl),
            parameters,
            result,
        });
    }
    checker.environment.clear();
}

#[must_use]
pub(crate) fn type_expr_string(type_expr: &TypeExpr) -> String {
    if type_expr.is_func {
        return "a function type".to_owned();
    }
    if type_expr.arguments.is_empty() && !type_expr.is_tuple {
        return type_expr.name.to_string();
    }
    let parts: Vec<String> = type_expr.arguments.iter().map(type_expr_string).collect();
    if type_expr.is_tuple {
        format!("#[{}]", parts.join(", "))
    } else {
        format!("{}<{}>", type_expr.name, parts.join(", "))
    }
}

fn resolve_impl(checker: &mut Checker, impl_decl: &Arc<ImplDecl>) {
    let trait_index = trait_named(checker, &impl_decl.trait_type);
    if trait_index < 0 {
        return;
    }
    if is_sendable_trait(checker, trait_index) {
        report_sendable_written(checker, impl_decl.pos, "implement");
        return;
    }
    let trait_name = checker.traits[trait_index].name.clone();
    let type_expr = &impl_decl.ty;
    let mut entry_index = -1;
    if !type_expr.is_func {
        if let Some(named) = lookup_type(checker, &type_expr.name) {
            let key = type_traits_key(checker, named);
            if !key.is_empty() {
                entry_index = type_traits_at(checker, &key);
            }
        } else if let Some(generic) = lookup_generic(checker, &type_expr.name) {
            let key = format!(
                "{}|{}",
                checker.generics[generic].module, checker.generics[generic].name
            );
            entry_index = type_traits_at(checker, &key);
        } else if type_expr.name != "Array" {
            report_unknown_type(checker, type_expr);
            return;
        }
    }
    if entry_index < 0 || !owns_type(checker, &checker.type_traits[entry_index]) {
        report_error(
            checker,
            impl_decl.pos,
            "E0513",
            &format!(
                "cannot implement {trait_name} for {}: the type is declared in another module; wrap it in a struct",
                type_expr_string(type_expr)
            ),
        );
        return;
    }
    let info_name = checker.type_traits[entry_index].name.clone();
    let info_generic = checker.type_traits[entry_index].generic;
    let mut ty = Type::TVoid;
    let mut parameters = Vec::new();
    if info_generic {
        if let Some(generic) = lookup_generic(checker, &type_expr.name) {
            let written_type = type_expr_string(type_expr);
            if !check_implement_head(checker, impl_decl, &trait_name, &written_type, generic) {
                mark_rejected_block(checker, entry_index, trait_index);
                return;
            }
            parameters = checker.generics[generic].parameters.clone();
            checker.environment = make_env(checker, &parameters);
            ty = resolve_type(checker, type_expr);
            checker.environment.clear();
        }
    } else if !type_expr.arguments.is_empty() {
        report_error(
            checker,
            type_expr.pos,
            "E0117",
            &format!("type {} is not generic", type_expr.name),
        );
        mark_rejected_block(checker, entry_index, trait_index);
        return;
    } else if let Some(named_type) = lookup_type(checker, &type_expr.name) {
        ty = named_type.clone();
    }
    if matches!(ty, Type::TDistinct(_))
        && checker.traits[trait_index].std
        && (trait_name == "Equatable" || trait_name == "Hashable")
    {
        let use_text = if trait_name == "Equatable" {
            "`==`"
        } else {
            "a map key"
        };
        report_error(
            checker,
            impl_decl.pos,
            "E1014",
            &format!(
                "cannot implement {trait_name} for {info_name}: {use_text} on a distinct type compares the base value"
            ),
        );
        mark_rejected_block(checker, entry_index, trait_index);
        return;
    }
    if !checker.type_traits[entry_index]
        .listed
        .contains(&trait_index)
    {
        report_error(
            checker,
            impl_decl.pos,
            "E0515",
            &format!(
                "{info_name} does not list {trait_name} in `implements`; add `implements {trait_name}` to its declaration"
            ),
        );
        return;
    }
    if checker.type_traits[entry_index]
        .blocks
        .contains_key(&trait_index)
    {
        report_error(
            checker,
            impl_decl.pos,
            "E0516",
            &format!("{trait_name} is implemented twice for {info_name}"),
        );
        return;
    }
    let impl_scope = checker.current;
    let block_index = checker.implementations.push(ImplInfo {
        declaration: Arc::clone(impl_decl),
        scope: impl_scope,
        trait_index,
        for_type: ty.clone(),
        functions: Vec::new(),
    });
    checker.type_traits[entry_index]
        .blocks
        .insert(trait_index, block_index);
    let mut self_map = Map::default();
    self_map.insert(checker.traits[trait_index].self_parameter, ty.clone());
    checker.environment = create_implement_environment(checker, &parameters, ty.clone());
    check_mutable_self(checker, impl_decl.pos, trait_index, &ty, &info_name);
    let mut got: Set<SmolStr> = Set::default();
    for func_decl in &impl_decl.functions {
        if !func_decl.type_parameters.is_empty() {
            report_error(
                checker,
                func_decl.pos,
                "E0517",
                "functions in an implement block cannot have type parameters in this compiler yet",
            );
        }
        for param in &func_decl.parameters {
            let param_type = resolve_opt(checker, param.ty.as_ref());
            set_parameter_type(checker, param.id, param_type);
        }
        let result = resolve_opt(checker, func_decl.result.as_ref());
        let func_index = find_trait_func(checker, trait_index, &func_decl.name);
        if func_index < 0 {
            report_error(
                checker,
                func_decl.pos,
                "E0518",
                &format!(
                    "trait {trait_name} has no function {}",
                    quote_go(&func_decl.name)
                ),
            );
            continue;
        }
        if !got.insert(func_decl.name.clone()) {
            report_error(
                checker,
                func_decl.pos,
                "E0519",
                &format!(
                    "function {} is implemented twice",
                    quote_go(&func_decl.name)
                ),
            );
            continue;
        }
        if !same_signature(
            checker,
            func_decl,
            &result,
            trait_index,
            func_index,
            &self_map,
        ) {
            let text = signature_text(checker, trait_index, func_index, &self_map);
            report_error(
                checker,
                func_decl.pos,
                "E0520",
                &format!(
                    "{trait_name}.{} for {info_name} must be `{text}`",
                    func_decl.name
                ),
            );
        }
        let impl_index =
            i32::try_from(checker.implementations[block_index].functions.len()).unwrap_or(0);
        checker.implementations[block_index]
            .functions
            .push(ImplFunc {
                name: func_decl.name.clone(),
                declaration: Arc::clone(func_decl),
                result: result.clone(),
            });
        if info_generic {
            register_implement_member(
                checker,
                block_index,
                func_decl,
                &parameters,
                result,
                ty.clone(),
            );
            continue;
        }
        checker.impl_functions.insert(
            format!("{}|{trait_name}.{}", type_key(&ty), func_decl.name),
            ImplRef {
                block: block_index,
                index: impl_index,
            },
        );
        checker
            .program_functions
            .push(ProgramFunc::ImplFunc(block_index, impl_index));
    }
    checker.environment.clear();
    let trait_funcs: Vec<SmolStr> = checker.traits[trait_index]
        .functions
        .iter()
        .map(|f| f.name.clone())
        .collect();
    for trait_func_name in trait_funcs {
        if !got.contains(&trait_func_name) {
            report_error(
                checker,
                impl_decl.pos,
                "E0521",
                &format!(
                    "implement {trait_name} for {info_name} is missing function {trait_func_name}"
                ),
            );
        }
    }
}

fn mark_rejected_block(checker: &mut Checker, entry_index: i32, trait_index: i32) {
    checker.type_traits[entry_index]
        .blocks
        .entry(trait_index)
        .or_insert(-1);
}

fn check_mutable_self(
    checker: &mut Checker,
    pos: Pos,
    trait_index: i32,
    ty: &Type,
    type_name: &str,
) {
    if is_contents_type(checker, ty) {
        return;
    }
    let self_type = Type::TParam(checker.traits[trait_index].self_parameter);
    for trait_func in &checker.traits[trait_index].functions {
        for (i, param_type) in trait_func.parameters.iter().enumerate() {
            if trait_func.declaration.parameters[i].is_mutable && *param_type == self_type {
                let trait_name = &checker.traits[trait_index].name;
                report_error(
                    checker,
                    pos,
                    "E0952",
                    &format!(
                        "{trait_name}.{} takes `mutable Self`, so {trait_name} can only be implemented for a type whose contents change in place (a struct, Array, Map, Box, StringBuilder or Generator), not {type_name}",
                        trait_func.name
                    ),
                );
                return;
            }
        }
    }
}

fn same_signature(
    checker: &mut Checker,
    func_decl: &FuncDecl,
    result: &Type,
    trait_index: i32,
    func_index: i32,
    self_map: &Map<i32, Type>,
) -> bool {
    let idx = usize::try_from(func_index).unwrap_or(0);
    let trait_func = checker.traits[trait_index].functions[idx].clone();
    let want = &trait_func.declaration;
    if func_decl.parameters.len() != want.parameters.len() {
        return false;
    }
    let want_result = substitute(checker, &trait_func.result, self_map);
    if *result != want_result {
        return false;
    }
    let shared = find_shared_parameter(func_decl);
    if shared >= 0 && shared != find_shared_parameter(want) {
        return false;
    }
    for (i, param) in func_decl.parameters.iter().enumerate() {
        if param.is_mutable != want.parameters[i].is_mutable
            || param.escaping != want.parameters[i].escaping
        {
            return false;
        }
        let want_type = substitute(checker, &trait_func.parameters[i], self_map);
        if checker.param_types[param.id] != want_type {
            return false;
        }
    }
    true
}

fn signature_text(
    checker: &mut Checker,
    trait_index: i32,
    func_index: i32,
    self_map: &Map<i32, Type>,
) -> String {
    let idx = usize::try_from(func_index).unwrap_or(0);
    let trait_func = checker.traits[trait_index].functions[idx].clone();
    let mut parts = Vec::with_capacity(trait_func.declaration.parameters.len());
    for (i, param) in trait_func.declaration.parameters.iter().enumerate() {
        let flags = if param.escaping {
            "escaping "
        } else if param.is_mutable {
            "mutable "
        } else {
            ""
        };
        let param_type = substitute(checker, &trait_func.parameters[i], self_map);
        parts.push(format!(
            "{flags}{}: {}",
            param.name,
            type_string(checker, &param_type)
        ));
    }
    let mut text = format!("function {}({})", trait_func.name, parts.join(", "));
    let result = substitute(checker, &trait_func.result, self_map);
    if result != Type::TVoid {
        let _ = write!(text, ": {}", type_string(checker, &result));
        if let Some(written) = &trait_func.declaration.result
            && !written.result_from.is_empty()
        {
            let _ = write!(text, " from {}", written.result_from);
        }
    }
    text
}

#[must_use]
pub(crate) fn list_fields(checker: &Checker, ty: &Type) -> Vec<Field> {
    match ty {
        Type::TStruct(index) => checker.structs[*index].fields.clone(),
        Type::TEnum(index) => checker.enums[*index]
            .variants
            .iter()
            .flat_map(|variant| variant.fields.iter().cloned())
            .collect(),
        _ => Vec::new(),
    }
}

pub(crate) fn type_implements(checker: &mut Checker, ty: &Type, trait_index: i32) -> bool {
    if trait_index < 0 {
        return false;
    }
    let key = format!("{trait_index}|{}", type_key(ty));
    if checker.busy.contains_key(&key) {
        return true;
    }
    checker.busy.insert(key.clone(), true);
    let result = compute_implements(checker, ty, trait_index);
    checker.busy.shift_remove(&key);
    result
}

fn compute_implements(checker: &mut Checker, ty: &Type, trait_index: i32) -> bool {
    if is_shape_trait(checker, trait_index) && !matches!(ty, Type::TParam(_)) {
        return shape_implements(checker, ty, trait_index);
    }
    let std = checker.traits[trait_index].std;
    let name = checker.traits[trait_index].name.clone();
    if is_sendable_trait(checker, trait_index) {
        return is_sendable(checker, ty);
    }
    match ty {
        Type::TParam(param) => checker
            .bounds
            .get(param)
            .is_some_and(|bounds| bounds.contains(&trait_index)),
        Type::TVoid
        | Type::TStringBuilder
        | Type::THandle
        | Type::TSync
        | Type::TFunc(_)
        | Type::TMap(_)
        | Type::TRange
        | Type::TGenerator(_)
        | Type::TAsync(_)
        | Type::TAsyncGenerator(_)
        | Type::TPtr(_)
        | Type::TModule(_)
        | Type::TDynamic(_) => false,
        Type::TArray(element) | Type::TBox(element) => {
            std && type_implements(checker, element, trait_index)
        }
        Type::TFixedArray(pair) => std && type_implements(checker, &pair.0, trait_index),
        Type::TDistinct(_) => distinct_implements(checker, ty, trait_index),
        Type::TVector(lane, _) => {
            if !std || name == "Ordered" {
                return false;
            }
            name != "Hashable" || !matches!(lane.as_ref(), Type::TF64 | Type::TF32)
        }
        Type::TStruct(_) | Type::TEnum(_) => nominal_implements(checker, ty, trait_index),
        _ => {
            if !std {
                return false;
            }
            name != "Hashable" || !matches!(ty, Type::TF64 | Type::TF32)
        }
    }
}

#[must_use]
pub(crate) fn is_shape_trait(checker: &Checker, trait_index: i32) -> bool {
    let info = &checker.traits[trait_index];
    info.name == "Shape" && info.module == "std/shape"
}

fn shape_implements(checker: &mut Checker, ty: &Type, trait_index: i32) -> bool {
    match ty {
        Type::TBool | Type::TInt | Type::TF64 | Type::TChar | Type::TStr => true,
        Type::TArray(element) => type_implements(checker, element, trait_index),
        Type::TMap(pair) => pair.0 == Type::TStr && type_implements(checker, &pair.1, trait_index),
        Type::TDistinct(_) => distinct_implements(checker, ty, trait_index),
        Type::TEnum(index) => {
            if checker.enums[*index].module.is_empty() && checker.enums[*index].name == "Option" {
                let element = checker.enums[*index].arguments[0].clone();
                return type_implements(checker, &element, trait_index);
            }
            nominal_implements(checker, ty, trait_index)
        }
        Type::TStruct(index) => {
            if checker.structs[*index].tuple {
                let arguments = checker.structs[*index].arguments.clone();
                if !(2..=4).contains(&arguments.len()) {
                    return false;
                }
                return arguments
                    .iter()
                    .all(|argument| type_implements(checker, argument, trait_index));
            }
            nominal_implements(checker, ty, trait_index)
        }
        _ => false,
    }
}

fn shape_problem(checker: &mut Checker, ty: &Type, trait_index: i32) -> String {
    if type_implements(checker, ty, trait_index) {
        return String::new();
    }
    let text = type_string(checker, ty);
    match ty {
        Type::TArray(element) => shape_problem(checker, element, trait_index),
        Type::TMap(pair) => {
            if pair.0 != Type::TStr {
                return format!(
                    "{text} has keys of type {}; a Map needs string keys",
                    type_string(checker, &pair.0)
                );
            }
            shape_problem(checker, &pair.1, trait_index)
        }
        Type::TFunc(_) => format!("{text} is a function, which has no Value form"),
        Type::TEnum(index) => {
            if checker.enums[*index].module.is_empty() && checker.enums[*index].name == "Option" {
                let element = checker.enums[*index].arguments[0].clone();
                return shape_problem(checker, &element, trait_index);
            }
            nominal_shape_problem(checker, ty, trait_index)
        }
        Type::TStruct(index) => {
            if checker.structs[*index].tuple {
                let arguments = checker.structs[*index].arguments.clone();
                if !(2..=4).contains(&arguments.len()) {
                    return format!(
                        "a tuple of {} items is not supported; use two to four",
                        arguments.len()
                    );
                }
                for argument in &arguments {
                    let problem = shape_problem(checker, argument, trait_index);
                    if !problem.is_empty() {
                        return problem;
                    }
                }
                return String::new();
            }
            nominal_shape_problem(checker, ty, trait_index)
        }
        _ => format!("{text} has no Value form"),
    }
}

fn nominal_shape_problem(checker: &mut Checker, ty: &Type, trait_index: i32) -> String {
    let text = type_string(checker, ty);
    let entry_index = find_type_traits(checker, ty);
    if entry_index >= 0
        && checker.type_traits[entry_index]
            .derived
            .contains(&trait_index)
    {
        let key = format!("problem|{trait_index}|{}", type_key(ty));
        if checker.busy.contains_key(&key) {
            return String::new();
        }
        checker.busy.insert(key.clone(), true);
        let mut reason = String::new();
        for field in list_fields(checker, ty) {
            let problem = shape_problem(checker, &field.ty, trait_index);
            if !problem.is_empty() {
                reason = format!(
                    "{text} derives Shape, but its field {} does not implement it: {problem}",
                    quote_go(&field.name)
                );
                break;
            }
        }
        checker.busy.shift_remove(&key);
        if !reason.is_empty() {
            return reason;
        }
    }
    format!("{text} has no `implement Shape for {text}` block")
}

pub(crate) fn report_shape_problem(checker: &mut Checker, pos: Pos, ty: &Type, trait_index: i32) {
    let reason = shape_problem(checker, ty, trait_index);
    let message = format!(
        "{} does not implement Shape: {reason}",
        type_string(checker, ty)
    );
    report_error(checker, pos, "E0530", &message);
}

#[must_use]
pub(crate) fn is_cell_type(checker: &Checker, ty: &Type) -> bool {
    if let Type::TStruct(index) = ty {
        checker.structs[*index].module == "std/cell" && checker.structs[*index].name == "Cell"
    } else {
        false
    }
}

fn distinct_implements(checker: &mut Checker, ty: &Type, trait_index: i32) -> bool {
    let entry_index = find_type_traits(checker, ty);
    if entry_index >= 0
        && checker.type_traits[entry_index]
            .blocks
            .contains_key(&trait_index)
    {
        return true;
    }
    let name = &checker.traits[trait_index].name;
    let auto = checker.traits[trait_index].std && (name == "Equatable" || name == "Hashable");
    let derived = entry_index >= 0
        && checker.type_traits[entry_index]
            .derived
            .contains(&trait_index);
    if !auto && !derived {
        return false;
    }
    if let Type::TDistinct(index) = ty
        && let Some(base) = checker.distincts[*index].base.clone()
    {
        return type_implements(checker, &base, trait_index);
    }
    false
}

fn nominal_implements(checker: &mut Checker, ty: &Type, trait_index: i32) -> bool {
    if is_cell_type(checker, ty) || is_thread_handle(checker, ty) {
        return false;
    }
    let entry_index = find_type_traits(checker, ty);
    if entry_index < 0 {
        return false;
    }
    if checker.type_traits[entry_index]
        .blocks
        .contains_key(&trait_index)
    {
        return true;
    }
    let name = &checker.traits[trait_index].name;
    let auto = checker.traits[trait_index].std && (name == "Equatable" || name == "Hashable");
    if !auto
        && !checker.type_traits[entry_index]
            .derived
            .contains(&trait_index)
    {
        return false;
    }
    for field in list_fields(checker, ty) {
        if !type_implements(checker, &field.ty, trait_index) {
            return false;
        }
    }
    true
}

#[must_use]
pub(crate) fn impl_func(
    checker: &Checker,
    ty: &Type,
    trait_index: i32,
    name: &str,
) -> Option<ImplRef> {
    let key = format!(
        "{}|{}.{name}",
        type_key(ty),
        checker.traits[trait_index].name
    );
    checker.impl_functions.get(&key).copied()
}

pub(crate) fn check_bounds(
    checker: &mut Checker,
    pos: Pos,
    func_decl: &FuncDecl,
    type_parameters: &[i32],
    type_arguments: &[Type],
) -> bool {
    let mut ok = true;
    for (i, &param) in type_parameters.iter().enumerate() {
        let Some(bounds) = checker.bounds.get(&param).cloned() else {
            continue;
        };
        for trait_index in bounds {
            if !type_implements(checker, &type_arguments[i], trait_index) {
                if is_shape_trait(checker, trait_index) {
                    report_shape_problem(checker, pos, &type_arguments[i], trait_index);
                    ok = false;
                    continue;
                }
                let message = format!(
                    "{} does not implement {}, which {} needs for type parameter {}",
                    type_string(checker, &type_arguments[i]),
                    checker.traits[trait_index].name,
                    func_decl.name,
                    checker.parameters[param].name
                );
                report_error(checker, pos, "E0525", &message);
                ok = false;
            } else if is_shape_trait(checker, trait_index) {
                check_shape_visible(checker, pos, &type_arguments[i], trait_index);
            }
        }
    }
    ok
}

pub(crate) fn check_shape_visible(checker: &mut Checker, pos: Pos, ty: &Type, trait_index: i32) {
    if let Ok(body_idx) = usize::try_from(checker.body)
        && body_idx < usize::try_from(checker.bodies.len()).unwrap_or(0)
        && !checker.bodies[checker.body].type_arguments.is_empty()
    {
        return;
    }
    let name = find_opaque_shape(checker, ty, trait_index);
    if !name.is_empty() {
        report_error(
            checker,
            pos,
            "E0533",
            &format!(
                "{name} is an opaque struct that derives Shape; its Shape is usable only in its own module"
            ),
        );
    }
}

fn find_opaque_shape(checker: &mut Checker, ty: &Type, trait_index: i32) -> String {
    let parts = match ty {
        Type::TArray(element) => vec![Type::clone(element)],
        Type::TMap(pair) => vec![pair.1.clone()],
        Type::TStruct(index) => {
            if checker.structs[*index].opaque
                && checker.structs[*index].module != checker.scopes[checker.current].path
            {
                let entry_index = find_type_traits(checker, ty);
                if entry_index >= 0
                    && checker.type_traits[entry_index]
                        .derived
                        .contains(&trait_index)
                {
                    return type_string(checker, ty);
                }
            }
            checker.structs[*index].arguments.clone()
        }
        Type::TEnum(index) => checker.enums[*index].arguments.clone(),
        _ => Vec::new(),
    };
    for part in parts {
        let name = find_opaque_shape(checker, &part, trait_index);
        if !name.is_empty() {
            return name;
        }
    }
    String::new()
}

pub(crate) fn check_equatable(checker: &mut Checker, pos: Pos, ty: &Type) {
    let equatable = std_trait(checker, "Equatable");
    if *ty == Type::TVoid || type_implements(checker, ty, equatable) {
        return;
    }
    let mut seen: Set<String> = Set::default();
    let text = type_string(checker, ty);
    match ty {
        Type::TAsync(_) => report_error(
            checker,
            pos,
            "E1106",
            &format!(
                "cannot use == on {text}: a task handle is shared by identity; await the handles and compare the values"
            ),
        ),
        Type::TAsyncGenerator(_) => report_error(
            checker,
            pos,
            "E1106",
            &format!(
                "cannot use == on {text}: a stream is shared by identity; read the values and compare them"
            ),
        ),
        _ if is_thread_handle(checker, ty) => {
            let handle = describe_handle(checker, ty);
            let instead = describe_compare(checker, ty);
            report_error(
                checker,
                pos,
                "E1195",
                &format!("cannot use == on {text}: {handle} is shared by identity; {instead}"),
            );
        }
        _ if is_cell_type(checker, ty) => report_error(
            checker,
            pos,
            "E0965",
            &format!(
                "cannot use == on {text}: a Cell is shared by identity; compare the values with Cells.get"
            ),
        ),
        _ if contains_func(checker, ty, &mut seen) => report_error(
            checker,
            pos,
            "E0526",
            &format!("cannot use == on {text}: it contains a function"),
        ),
        _ if contains_type_parameter(checker, ty) => report_error(
            checker,
            pos,
            "E0527",
            &format!("== on {text} needs Equatable; declare the type parameter as <T: Equatable>"),
        ),
        _ => report_error(
            checker,
            pos,
            "E0528",
            &format!("{text} does not implement Equatable"),
        ),
    }
}

pub(crate) fn contains_func(checker: &Checker, ty: &Type, seen: &mut Set<String>) -> bool {
    if !seen.insert(type_key(ty)) {
        return false;
    }
    match ty {
        Type::TFunc(_) => true,
        Type::TArray(element) | Type::TBox(element) => contains_func(checker, element, seen),
        Type::TFixedArray(pair) => contains_func(checker, &pair.0, seen),
        Type::TDistinct(index) => checker.distincts[*index]
            .base
            .as_ref()
            .is_some_and(|base| contains_func(checker, base, seen)),
        Type::TStruct(_) | Type::TEnum(_) => any_func(checker, ty, seen),
        _ => false,
    }
}

fn any_func(checker: &Checker, ty: &Type, seen: &mut Set<String>) -> bool {
    list_fields(checker, ty)
        .iter()
        .any(|field| contains_func(checker, &field.ty, seen))
}

pub(crate) fn map_key_problem(checker: &mut Checker, ty: &Type, seen: &mut Set<String>) -> String {
    if !seen.insert(type_key(ty)) {
        return String::new();
    }
    match ty {
        Type::TF64 | Type::TF32 => "float keys are not allowed".to_owned(),
        Type::TVoid => "void has no value".to_owned(),
        Type::TArray(element) | Type::TBox(element) | Type::TVector(element, _) => {
            map_key_problem(checker, element, seen)
        }
        Type::TFixedArray(pair) => map_key_problem(checker, &pair.0, seen),
        Type::TDistinct(index) => checker.distincts[*index]
            .base
            .clone()
            .map_or_else(String::new, |base| map_key_problem(checker, &base, seen)),
        Type::TFunc(_) => "a function is not hashable".to_owned(),
        Type::TMap(_) => "a map is not hashable".to_owned(),
        Type::TRange => "a Range is not hashable".to_owned(),
        Type::TGenerator(_) => "a Generator is not hashable".to_owned(),
        Type::TAsync(_) => "an Async handle is shared by identity, not hashable".to_owned(),
        Type::TAsyncGenerator(_) => {
            "an AsyncGenerator is shared by identity, not hashable".to_owned()
        }
        Type::TPtr(_) => "a pointer is not hashable".to_owned(),
        Type::TDynamic(_) => "a Dynamic is not hashable".to_owned(),
        Type::TStruct(_) | Type::TEnum(_) => nominal_key_problem(checker, ty, seen),
        _ => String::new(),
    }
}

fn nominal_key_problem(checker: &mut Checker, ty: &Type, seen: &mut Set<String>) -> String {
    if is_cell_type(checker, ty) {
        return "a Cell is shared by identity, not hashable".to_owned();
    }
    if is_thread_handle(checker, ty) {
        return format!(
            "{} is shared by identity, not hashable",
            describe_handle(checker, ty)
        );
    }
    for field in list_fields(checker, ty) {
        let problem = map_key_problem(checker, &field.ty, seen);
        if !problem.is_empty() {
            return problem;
        }
    }
    let entry_index = find_type_traits(checker, ty);
    if entry_index >= 0 {
        let equatable = std_trait(checker, "Equatable");
        let hash = std_trait(checker, "Hashable");
        let has_equatable = checker.type_traits[entry_index]
            .blocks
            .contains_key(&equatable);
        let has_hash = checker.type_traits[entry_index].blocks.contains_key(&hash);
        if has_equatable != has_hash {
            return "it implements one of Equatable and Hashable but not the other".to_owned();
        }
    }
    String::new()
}

pub(crate) fn flush_map_keys(checker: &mut Checker) {
    flush_pointer_elements(checker);
    let keys = std::mem::take(&mut checker.map_keys);
    for check in keys {
        let mut seen = Set::default();
        let problem = map_key_problem(checker, &check.key, &mut seen);
        if !problem.is_empty() {
            let message = format!(
                "{} cannot be a map key: {problem}",
                type_string(checker, &check.key)
            );
            let code = if matches!(check.key, Type::TAsync(_) | Type::TAsyncGenerator(_)) {
                "E1106"
            } else if is_thread_handle(checker, &check.key) {
                "E1195"
            } else {
                "E0900"
            };
            report_error_in(checker, &check.file, check.pos, code, &message);
        }
    }
}
