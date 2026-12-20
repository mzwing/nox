//! Extern C blocks: parameter/result C-ABI checks (E1002) and C name collision checks (E1001)
//! (`check/externs.nra` + `type_id`/`function_name` adapted from `emit/cnames.nra`)

use std::sync::Arc;

use nox_project::hash::hex8_xxh32;
use nox_syntax::ast::{ExternBlock, FuncDecl};

use crate::check::check::{
    Checker, ProgramFunc, contains_type_parameter, enter, report_error, type_string,
};
use crate::check::simdtypes::format_vector_id;
use crate::types::Type;

const RUNTIME_PREFIXES: [&str; 2] = ["narra_", "lstr_"];

#[must_use]
pub(crate) fn find_extern_block(
    checker: &Checker,
    program: ProgramFunc,
) -> Option<Arc<ExternBlock>> {
    if let ProgramFunc::PlainFunc(func_index) = program {
        return checker.functions[func_index]
            .declaration
            .extern_block
            .clone();
    }
    None
}

#[must_use]
pub(crate) fn find_extern_name(declaration: &FuncDecl) -> String {
    // `@extern("name")` gives the C name; otherwise it is the Narra name
    for attribute in &declaration.attributes {
        if attribute.name == "extern" {
            for argument in &attribute.arguments {
                if let Some(written) = &argument.text {
                    return written.as_str().to_owned();
                }
            }
        }
    }
    declaration.name.as_str().to_owned()
}

pub(crate) fn check_extern_functions(checker: &mut Checker) {
    let mut generated_names: Option<Vec<String>> = None;
    for index in 0..checker.functions.len() {
        let info = &checker.functions[index];
        if info.declaration.extern_block.is_none() {
            continue;
        }
        let scope = info.scope;
        let declaration = Arc::clone(&info.declaration);
        let result = info.result.clone();

        let saved = enter(checker, scope);
        check_extern_types(checker, &declaration, &result);
        // The table of generated names is built once, for the first block member
        let names = generated_names.get_or_insert_with(|| collect_generated_names(checker));
        check_extern_name(checker, &declaration, names);
        enter(checker, saved);
    }
}

fn check_extern_types(checker: &mut Checker, declaration: &FuncDecl, result: &Type) {
    for param in &declaration.parameters {
        let param_type = checker.param_types[param.id].clone();
        if param.is_mutable || !is_c_type(&param_type) {
            let type_text = describe_parameter(checker, &param_type, param.is_mutable);
            report_error(
                checker,
                param.pos,
                "E1002",
                &format!(
                    "{} of C function {} has type {type_text}; a C function takes numbers, bool and Ptr<T>",
                    param.name, declaration.name
                ),
            );
        }
    }
    if *result != Type::TVoid && !is_c_type(result) {
        let result_text = type_string(checker, result);
        report_error(
            checker,
            declaration.pos,
            "E1002",
            &format!(
                "C function {} returns {result_text}; a C function returns numbers, bool, Ptr<T> or nothing",
                declaration.name
            ),
        );
    }
}

fn describe_parameter(checker: &Checker, ty: &Type, is_mutable: bool) -> String {
    if is_mutable {
        format!("mutable {}", type_string(checker, ty))
    } else {
        type_string(checker, ty)
    }
}

const fn is_c_type(ty: &Type) -> bool {
    matches!(
        ty,
        Type::TInt
            | Type::TI8
            | Type::TI16
            | Type::TI32
            | Type::TU8
            | Type::TU16
            | Type::TU32
            | Type::TU64
            | Type::TF64
            | Type::TF32
            | Type::TBool
            | Type::TPtr(_)
    )
}

fn collect_generated_names(checker: &Checker) -> Vec<String> {
    // The C names of every function and type of the program; helpers add a suffix to a type's name
    let mut names = Vec::new();
    for &program in &checker.program_functions {
        if find_extern_block(checker, program).is_none() {
            names.push(function_name(checker, program));
        }
    }
    for ty in &checker.order {
        names.push(type_id(checker, ty));
    }
    for ty in checker.composites.values() {
        if !contains_type_parameter(checker, ty) {
            names.push(type_id(checker, ty));
        }
    }
    names
}

fn check_extern_name(checker: &mut Checker, declaration: &FuncDecl, generated_names: &[String]) {
    let name = find_extern_name(declaration);
    let mut pos = declaration.pos;
    for attribute in &declaration.attributes {
        if attribute.name == "extern" {
            pos = attribute.pos;
        }
    }
    if !is_c_identifier(&name) {
        report_error(
            checker,
            pos,
            "E1001",
            &format!(
                "\"{name}\" is not a C name; a C name is letters, digits and _, not starting with a digit"
            ),
        );
        return;
    }
    let clash = find_name_clash(&name, generated_names);
    if !clash.is_empty() {
        report_error(
            checker,
            pos,
            "E1001",
            &format!(
                "the C name {name} clashes with {clash} that the compiler writes; give the function another name with @extern"
            ),
        );
    }
}

fn find_name_clash(name: &str, generated_names: &[String]) -> String {
    if name == "main" {
        return "the program's main function".to_owned();
    }
    for prefix in RUNTIME_PREFIXES {
        if name.starts_with(prefix) {
            return format!("the runtime's {prefix} names");
        }
    }
    if is_literal_name(name) {
        return "the name of a string literal".to_owned();
    }
    if has_module_hash(name) {
        return "the name of a declaration".to_owned();
    }
    // Helpers put an operation before a type's name (release_E_Option_e088c655) or a suffix after
    for generated in generated_names {
        if name == generated
            || (name.starts_with(generated.as_str())
                && name.as_bytes().get(generated.len()) == Some(&b'_'))
            || (name.ends_with(generated.as_str())
                && name.len() > generated.len()
                && name.as_bytes()[name.len() - generated.len() - 1] == b'_')
        {
            return format!("the name {generated}");
        }
    }
    String::new()
}

fn is_c_identifier(name: &str) -> bool {
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    let is_start = first.is_ascii_alphabetic() || first == '_';
    is_start && chars.all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
}

fn is_literal_name(name: &str) -> bool {
    // String literals are L1, L2 and so on
    let bytes = name.as_bytes();
    bytes.len() >= 2 && bytes[0] == b'L' && bytes[1..].iter().all(u8::is_ascii_digit)
}

fn has_module_hash(name: &str) -> bool {
    // A declaration of a module is <kind letter>_<8 hex digits>_<name>
    let chars: Vec<char> = name.chars().collect();
    if chars.len() < 12 || chars[1] != '_' || chars[10] != '_' {
        return false;
    }
    chars[2..10]
        .iter()
        .all(|&ch| ch.is_ascii_digit() || ('a'..='f').contains(&ch))
}

fn hash_module_path(checker: &Checker, path: &str) -> String {
    if let Some((package, rest)) = path.split_once('/') {
        if checker.dependency_names.contains(package) {
            return format!("{package}:{rest}");
        }
        return rest.to_owned();
    }
    path.to_owned()
}

fn hash_module(checker: &Checker, path: &str) -> String {
    hex8_xxh32(&hash_module_path(checker, path), 0)
}

fn decl_head(checker: &Checker, module: &str, name: &str) -> String {
    if module.is_empty() {
        name.to_owned()
    } else {
        format!("{}_{name}", hash_module(checker, module))
    }
}

fn decl_name(checker: &Checker, kind: &str, module: &str, name: &str) -> String {
    format!("{kind}_{}", decl_head(checker, module, name))
}

fn interned_name(kind: &str, head: &str, arguments: &[String]) -> String {
    let fold = format!("{head}|{}|{}", arguments.len(), arguments.join("|"));
    format!("{kind}_{head}_{}", hex8_xxh32(&fold, 0))
}

fn type_ids(checker: &Checker, types: &[Type]) -> Vec<String> {
    types.iter().map(|ty| type_id(checker, ty)).collect()
}

fn struct_name(checker: &Checker, index: i32) -> String {
    let info = &checker.structs[index];
    if info.tuple {
        return interned_name(
            "S",
            &format!("Tuple{}", info.arguments.len()),
            &type_ids(checker, &info.arguments),
        );
    }
    if info.arguments.is_empty() {
        return decl_name(checker, "S", &info.module, &info.name);
    }
    interned_name(
        "S",
        &decl_head(checker, &info.module, &info.name),
        &type_ids(checker, &info.arguments),
    )
}

fn enum_name(checker: &Checker, index: i32) -> String {
    let info = &checker.enums[index];
    if info.arguments.is_empty() {
        return decl_name(checker, "E", &info.module, &info.name);
    }
    interned_name(
        "E",
        &decl_head(checker, &info.module, &info.name),
        &type_ids(checker, &info.arguments),
    )
}

fn function_type_name(checker: &Checker, parameters: &[Type], result: &Type) -> String {
    let mut ids = type_ids(checker, parameters);
    ids.push(type_id(checker, result));
    interned_name("F", &format!("Fn{}", parameters.len()), &ids)
}

fn type_id(checker: &Checker, ty: &Type) -> String {
    match ty {
        Type::TInt => "int".to_owned(),
        Type::TI8 => "i8".to_owned(),
        Type::TI16 => "i16".to_owned(),
        Type::TI32 => "i32".to_owned(),
        Type::TU8 => "u8".to_owned(),
        Type::TU16 => "u16".to_owned(),
        Type::TU32 => "u32".to_owned(),
        Type::TU64 => "u64".to_owned(),
        Type::TF64 => "f64".to_owned(),
        Type::TF32 => "f32".to_owned(),
        Type::TBool => "bool".to_owned(),
        Type::TChar => "char".to_owned(),
        Type::TStr => "string".to_owned(),
        Type::TBytes => "bytes".to_owned(),
        Type::TVoid => "void".to_owned(),
        Type::TStringBuilder => "StringBuilder".to_owned(),
        Type::THandle => "Handle".to_owned(),
        Type::TSync => "Sync".to_owned(),
        Type::TStruct(index) => struct_name(checker, *index),
        Type::TEnum(index) => enum_name(checker, *index),
        Type::TDistinct(index) => decl_name(
            checker,
            "D",
            &checker.distincts[*index].module,
            &checker.distincts[*index].name,
        ),
        Type::TParam(index) => format!("P_{}_{index}", checker.parameters[*index].name),
        Type::TArray(element) => interned_name("A", "Array", &[type_id(checker, element)]),
        Type::TBox(element) => interned_name("B", "Box", &[type_id(checker, element)]),
        Type::TPtr(element) => interned_name("R", "Ptr", &[type_id(checker, element)]),
        Type::TMap(pair) => interned_name(
            "M",
            "Map",
            &[type_id(checker, &pair.0), type_id(checker, &pair.1)],
        ),
        Type::TFunc(func) => function_type_name(checker, &func.parameters, &func.result),
        Type::TRange => "Range".to_owned(),
        Type::TGenerator(gen_ty) => {
            if gen_ty.input == Type::TVoid {
                format!("G_{}", type_id(checker, &gen_ty.element))
            } else {
                format!(
                    "C_{}_{}",
                    type_id(checker, &gen_ty.input),
                    type_id(checker, &gen_ty.element)
                )
            }
        }
        Type::TAsync(value) => format!("Y_{}", type_id(checker, value)),
        Type::TAsyncGenerator(gen_ty) => format!("W_{}", type_id(checker, &gen_ty.element)),
        Type::TConst(value) => {
            if *value < 0 {
                format!("Nm{}", value.unsigned_abs())
            } else {
                format!("N{value}")
            }
        }
        Type::TFixedArray(pair) => interned_name(
            "X",
            "FixedArray",
            &[type_id(checker, &pair.0), type_id(checker, &pair.1)],
        ),
        Type::TModule(_) => "x".to_owned(),
        Type::TDynamic(trait_index) => decl_name(
            checker,
            "Q",
            &checker.traits[*trait_index].module,
            &checker.traits[*trait_index].name,
        ),
        Type::TVector(lane, count) => format_vector_id(lane, *count),
    }
}

fn instance_name(checker: &Checker, module: &str, name: &str, ids: &[String]) -> String {
    let fold = format!(
        "{}|{}|{}",
        decl_head(checker, module, name),
        ids.len(),
        ids.join("|")
    );
    format!("{name}_{}", hex8_xxh32(&fold, 0))
}

fn impl_name(
    checker: &Checker,
    type_name: &str,
    trait_module: &str,
    trait_name: &str,
    member: &str,
) -> String {
    let fold = format!(
        "{type_name}|{}|{trait_name}|{member}",
        hash_module_path(checker, trait_module)
    );
    format!("{type_name}_{trait_name}_{member}_{}", hex8_xxh32(&fold, 0))
}

fn declared_type_name<'a>(checker: &'a Checker, ty: &Type) -> &'a str {
    match ty {
        Type::TStruct(index) => &checker.structs[*index].name,
        Type::TEnum(index) => &checker.enums[*index].name,
        _ => "",
    }
}

fn function_name(checker: &Checker, program: ProgramFunc) -> String {
    match program {
        ProgramFunc::PlainFunc(func_index) => {
            let info = &checker.functions[func_index];
            decl_name(checker, "f", &info.module, &info.name)
        }
        ProgramFunc::InstanceFunc(instance) => {
            let inst = &checker.instance_list[instance];
            let info = &checker.functions[inst.func_index];
            let ids = type_ids(checker, &inst.type_arguments);
            let name = instance_name(checker, &info.module, &info.name, &ids);
            decl_name(checker, "f", &info.module, &name)
        }
        ProgramFunc::ImplFunc(block, index) => {
            let implementation = &checker.implementations[block];
            let trait_info = &checker.traits[implementation.trait_index];
            let slot = usize::try_from(index).unwrap_or(0);
            let member = &implementation.functions[slot].name;
            let name = impl_name(
                checker,
                declared_type_name(checker, &implementation.for_type),
                &trait_info.module,
                &trait_info.name,
                member,
            );
            decl_name(
                checker,
                "f",
                &checker.scopes[implementation.scope].path,
                &name,
            )
        }
    }
}
