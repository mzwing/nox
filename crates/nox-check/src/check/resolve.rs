//! Type resolution, generic instantiation, and substitution (`check/resolve.nra`)

use std::sync::Arc;

use nox_syntax::ast::{Decl, FieldDecl, FuncDecl, Pos, TypeExpr, VariantDecl};
use nox_syntax::fixes::{create_edit, create_fix, move_column};
use nox_syntax::parser::quote_go;
use smol_str::SmolStr;

use crate::check::check::{
    CONST_BUSY, Checker, DynamicTraitUse, FIXED_ARRAY_SIZE_LIMIT, WrittenFunctionType,
    any_type_parameter, check_map_key, check_mutable_type, contains_type_parameter, enter,
    find_fixed_array_size, find_from_name_pos, find_local, find_shared_parameter, get_local,
    intern_composite, lookup_generic, lookup_trait, lookup_type, note_async_use, note_type_bounds,
    report_error, report_error_fix, type_string,
};
use crate::check::constgenerics::{
    find_constant_parameter, reject_constant_type, resolve_constant_argument,
};
use crate::check::generics::{check_poly_recursion, make_env, make_parameters};
use crate::check::scopes::{exported, source_scope};
use crate::check::simdtypes::{is_vector_name, resolve_vector_type};
use crate::check::threadcheck::check_atomic_type;
use crate::check::unsafecode::{imports_pointers, resolve_pointer_type};
use crate::collections::{Map, Set};
use crate::types::{
    AsyncGeneratorType, EnumInfo, Field, FuncType, GeneratorType, GenericState, StructInfo, Type,
    Variant, type_key, type_keys,
};

const CHAIN_SEPARATOR: &str = " -> ";

/// Resolved parameter and result types of a function declaration
#[derive(Clone, Debug)]
pub(crate) struct Signature {
    pub parameters: Vec<Type>,
    pub result: Type,
}

pub(crate) fn resolve_opt(checker: &mut Checker, type_expr: Option<&TypeExpr>) -> Type {
    type_expr.map_or(Type::TVoid, |present| resolve_type(checker, present))
}

pub(crate) fn resolve_signature(
    checker: &mut Checker,
    func_decl: &FuncDecl,
    func_index: i32,
    report: bool,
) -> Signature {
    let saved_index = checker.function_index;
    checker.function_index = func_index;
    let mut parameters = Vec::with_capacity(func_decl.parameters.len());
    let saved_names = std::mem::take(&mut checker.signature_names);
    for param in &func_decl.parameters {
        let resolved_type = resolve_opt(checker, param.ty.as_ref());
        parameters.push(resolved_type.clone());
        checker
            .signature_names
            .insert(param.name.clone(), resolved_type.clone());
        if param.is_mutable && report {
            check_mutable_type(checker, param.pos, &resolved_type, -1);
        }
        if func_decl.is_async && report {
            check_async_parameter(checker, func_decl, param);
        }
        if !func_decl.generator || func_decl.is_async || !report {
            continue;
        }
        let is_func = param.ty.as_ref().is_some_and(|ty| ty.is_func);
        if param.is_mutable {
            report_error(
                checker,
                param.pos,
                "E0196",
                &format!(
                    "generator {} cannot take a mutable parameter {}; a generator is a value that is resumed later",
                    func_decl.name,
                    quote_go(&param.name)
                ),
            );
        } else if is_func && !param.escaping {
            report_error(
                checker,
                param.pos,
                "E0615",
                &format!(
                    "parameter {} of generator {} has a function type, so it must be `escaping`: the generator outlives the call",
                    quote_go(&param.name),
                    func_decl.name
                ),
            );
        }
    }
    let result = resolve_generator_result(checker, func_decl, func_index, report);
    if report {
        check_result_from(checker, func_decl);
    }
    checker.function_index = saved_index;
    checker.signature_names = saved_names;
    Signature { parameters, result }
}

fn check_result_from(checker: &mut Checker, func_decl: &FuncDecl) {
    if let Some(result_type) = &func_decl.result
        && !result_type.result_from.is_empty()
        && find_shared_parameter(func_decl) < 0
    {
        let name_pos = find_from_name_pos(checker, result_type);
        report_error(
            checker,
            name_pos,
            "E0976",
            &format!(
                "from names {}, which is not a parameter of {}",
                quote_go(&result_type.result_from),
                func_decl.name
            ),
        );
    }
}

fn check_async_parameter(
    checker: &mut Checker,
    func_decl: &FuncDecl,
    param: &nox_syntax::ast::Param,
) {
    let is_func = param.ty.as_ref().is_some_and(|ty| ty.is_func);
    if param.is_mutable {
        report_error(
            checker,
            param.pos,
            "E1104",
            &format!(
                "async function {} cannot take a mutable parameter {}; its task outlives the call",
                func_decl.name,
                quote_go(&param.name)
            ),
        );
    } else if is_func && !param.escaping {
        report_error(
            checker,
            param.pos,
            "E1111",
            &format!(
                "parameter {} of async function {} has a function type, so it must be `escaping`: the task outlives the call",
                quote_go(&param.name),
                func_decl.name
            ),
        );
    }
}

fn resolve_generator_result(
    checker: &mut Checker,
    func_decl: &FuncDecl,
    func_index: i32,
    report: bool,
) -> Type {
    if func_decl.is_async && func_decl.generator {
        return resolve_stream_result(checker, func_decl, func_index, report);
    }
    if func_decl.is_async {
        let value = resolve_opt(checker, func_decl.result.as_ref());
        note_async_use(checker);
        return intern_composite(checker, Type::TAsync(Arc::new(value)));
    }
    if !func_decl.generator {
        return resolve_opt(checker, func_decl.result.as_ref());
    }
    let pos = func_decl
        .result
        .as_ref()
        .map_or(func_decl.pos, |result_type| result_type.pos);
    let written_name = func_decl
        .result
        .as_ref()
        .map_or("", |result| result.name.as_str());
    let valid = func_decl.result.as_ref().is_some_and(|result_type| {
        (result_type.name == "Generator" && result_type.arguments.len() == 1)
            || (result_type.name == "Coroutine" && result_type.arguments.len() == 2)
    });
    if !valid && report && written_name == "AsyncGenerator" && !user_type(checker, "AsyncGenerator")
    {
        report_error(
            checker,
            pos,
            "E1113",
            &format!(
                "generator {} cannot return AsyncGenerator<T>, which needs an async body; declare it as `async function* {}`",
                func_decl.name, func_decl.name
            ),
        );
        return Type::TVoid;
    }
    if !valid {
        if report {
            report_error(
                checker,
                pos,
                "E0195",
                &format!(
                    "generator {} must declare its return type as Generator<T> or Coroutine<In, Out>",
                    func_decl.name
                ),
            );
        }
        return Type::TVoid;
    }
    if !func_decl.effects.is_empty() && report {
        report_error(
            checker,
            func_decl.pos,
            "E0195",
            &format!(
                "the effects of generator {} are written on its return type, as in `Generator<T> uses io`",
                func_decl.name
            ),
        );
    }
    let resolved = resolve_opt(checker, func_decl.result.as_ref());
    if let Type::TGenerator(gen_ty) = &resolved {
        if !func_decl.exported {
            return Type::TGenerator(Arc::new(GeneratorType {
                element: gen_ty.element.clone(),
                effects: Box::from([]),
                binder: -1,
                origin: func_index,
                input: gen_ty.input.clone(),
            }));
        }
        return resolved;
    }
    Type::TVoid
}

fn resolve_stream_result(
    checker: &mut Checker,
    func_decl: &FuncDecl,
    func_index: i32,
    report: bool,
) -> Type {
    note_async_use(checker);
    let pos = func_decl.result.as_ref().map_or(func_decl.pos, |r| r.pos);
    let written = func_decl.result.as_ref().map_or("", |r| r.name.as_str());
    if written != "AsyncGenerator" || user_type(checker, "AsyncGenerator") {
        if !report {
            return Type::TVoid;
        }
        if written == "Generator" && !user_type(checker, "Generator") {
            report_error(
                checker,
                pos,
                "E1112",
                &format!(
                    "async generator {} must declare its return type as AsyncGenerator<T>, not Generator<T>; write AsyncGenerator<T>",
                    func_decl.name
                ),
            );
        } else {
            report_error(
                checker,
                pos,
                "E1112",
                &format!(
                    "async generator {} must declare its return type as AsyncGenerator<T>",
                    func_decl.name
                ),
            );
        }
        return Type::TVoid;
    }
    let resolved = resolve_opt(checker, func_decl.result.as_ref());
    if let Type::TAsyncGenerator(gen_ty) = &resolved {
        if !func_decl.exported {
            return Type::TAsyncGenerator(Arc::new(AsyncGeneratorType {
                element: gen_ty.element.clone(),
                effects: Box::from([]),
                binder: -1,
                origin: func_index,
            }));
        }
        return resolved;
    }
    Type::TVoid
}

fn resolve_stream_type(checker: &mut Checker, type_expr: &TypeExpr) -> Type {
    if type_expr.arguments.len() != 1 {
        report_error(
            checker,
            type_expr.pos,
            "E1114",
            "AsyncGenerator takes one type argument, the type of the values it yields",
        );
        return Type::TVoid;
    }
    let element = resolve_type(checker, &type_expr.arguments[0]);
    note_async_use(checker);
    let sorted = sort_effects(&type_expr.effects);
    let binder = find_effect_binder(checker, &sorted);
    Type::TAsyncGenerator(Arc::new(AsyncGeneratorType {
        element,
        effects: sorted,
        binder,
        origin: -1,
    }))
}

pub(crate) fn func_result(checker: &mut Checker, type_expr: Option<&TypeExpr>) -> Type {
    let Some(result_expr) = type_expr else {
        return Type::TVoid;
    };
    if result_expr.name == "void" && result_expr.arguments.is_empty() && !result_expr.is_func {
        return Type::TVoid;
    }
    resolve_type(checker, result_expr)
}

fn resolve_typeof(checker: &mut Checker, type_expr: &TypeExpr) -> Type {
    let name = &type_expr.typeof_name;
    let busy_key = format!("typeof|{name}");
    if checker.busy.get(&busy_key).copied() == Some(true) {
        return report_typeof_cycle(checker, type_expr);
    }
    if let Some(parameter_type) = checker.signature_names.get(name.as_str()) {
        return parameter_type.clone();
    }
    if checker.body >= 0 {
        let local = find_local(checker, name);
        if local >= 0 {
            checker.bodies[checker.body].locals[local].used = true;
            return get_local(checker, local).local_type.clone();
        }
    }
    let scope = checker.current;
    if let Some(&const_index) = checker.scopes[scope].consts.get(name.as_str()) {
        let const_decl = Arc::clone(&checker.consts[const_index].declaration);
        return resolve_const_typeof(checker, type_expr, &const_decl, const_index);
    }
    if let Some(&func_index) = checker.scopes[scope].functions.get(name.as_str()) {
        let func_decl = Arc::clone(&checker.functions[func_index].declaration);
        return resolve_function_typeof(checker, type_expr, &func_decl, func_index);
    }
    let declarations = Arc::clone(&checker.scopes[scope].declarations);
    for declaration in declarations.iter() {
        if let Decl::Const(const_decl) = declaration
            && const_decl.name == *name
        {
            return resolve_const_typeof(checker, type_expr, const_decl, -1);
        }
        if let Decl::Func(func_decl) = declaration
            && func_decl.name == *name
        {
            return resolve_function_typeof(checker, type_expr, func_decl, -1);
        }
    }
    let is_type = checker.scopes[scope].types.contains_key(name.as_str())
        || checker.scopes[scope].generics.contains_key(name.as_str())
        || checker.scopes[scope].aliases.contains_key(name.as_str())
        || checker.environment.contains_key(name.as_str());
    if is_type {
        report_error(
            checker,
            type_expr.pos,
            "E0982",
            &format!(
                "typeof needs a value, but {} is a type; write the type itself, or the name of a const, let, parameter or function",
                quote_go(name)
            ),
        );
        return Type::TVoid;
    }
    if checker.scopes[scope].modules.contains_key(name.as_str()) {
        report_error(
            checker,
            type_expr.pos,
            "E0982",
            &format!(
                "typeof needs a value, but {} is a module; name a const, let, parameter or function",
                quote_go(name)
            ),
        );
        return Type::TVoid;
    }
    report_error(
        checker,
        type_expr.pos,
        "E0203",
        &format!("unknown name {}", quote_go(name)),
    );
    Type::TVoid
}

fn report_typeof_cycle(checker: &mut Checker, type_expr: &TypeExpr) -> Type {
    let name = &type_expr.typeof_name;
    let haystack = format!("{CHAIN_SEPARATOR}{}{CHAIN_SEPARATOR}", checker.typeof_chain);
    let needle = format!("{CHAIN_SEPARATOR}{name}{CHAIN_SEPARATOR}");
    if let Some(start) = haystack.find(&needle) {
        let cycle = format!("{}{name}", &haystack[start + CHAIN_SEPARATOR.len()..]);
        if cycle != format!("{name}{CHAIN_SEPARATOR}{name}") {
            report_error(
                checker,
                type_expr.pos,
                "E0981",
                &format!("typeof {name} is part of the cycle {cycle}; write one of the types out"),
            );
            return Type::TVoid;
        }
    }
    report_error(
        checker,
        type_expr.pos,
        "E0981",
        &format!("typeof {name} refers to its own declaration; write the type out"),
    );
    Type::TVoid
}

pub(crate) fn enter_typeof_chain(checker: &mut Checker, name: &str) -> String {
    let saved = checker.typeof_chain.clone();
    if saved.is_empty() {
        name.clone_into(&mut checker.typeof_chain);
    } else {
        checker.typeof_chain = format!("{saved}{CHAIN_SEPARATOR}{name}");
    }
    saved
}

fn resolve_const_typeof(
    checker: &mut Checker,
    type_expr: &TypeExpr,
    const_decl: &nox_syntax::ast::ConstDecl,
    const_index: i32,
) -> Type {
    let name = &type_expr.typeof_name;
    let mut scope = checker.current;
    if const_index >= 0 {
        let info = &checker.consts[const_index];
        scope = info.scope;
        if let Some(value_type) = &info.value_type {
            return value_type.clone();
        }
        if info.state == CONST_BUSY {
            return report_typeof_cycle(checker, type_expr);
        }
        if let Some(declared_type) = &info.declared_type {
            return declared_type.clone();
        }
    }
    if let Some(written) = &const_decl.ty {
        let busy_key = format!("typeof|{name}");
        checker.busy.insert(busy_key.clone(), true);
        let saved_chain = enter_typeof_chain(checker, name);
        let saved_scope = enter(checker, scope);
        let resolved = resolve_type(checker, written);
        enter(checker, saved_scope);
        checker.typeof_chain = saved_chain;
        checker.busy.insert(busy_key, false);
        return resolved;
    }
    report_error(
        checker,
        type_expr.pos,
        "E1003",
        &format!(
            "the type of constant {} is not known here; write it as `const {name}: Type = ...`",
            quote_go(name)
        ),
    );
    Type::TVoid
}

fn resolve_function_typeof(
    checker: &mut Checker,
    type_expr: &TypeExpr,
    func_decl: &FuncDecl,
    func_index: i32,
) -> Type {
    let name = &type_expr.typeof_name;
    let mutable_parameter = func_decl
        .parameters
        .iter()
        .any(|parameter| parameter.is_mutable);
    if !func_decl.type_parameters.is_empty()
        || !func_decl.effect_parameters.is_empty()
        || mutable_parameter
    {
        report_error(
            checker,
            type_expr.pos,
            "E0982",
            &format!(
                "typeof {name} has no function type to write: a generic function, one with effect variables and one with a mutable parameter cannot be used as a value"
            ),
        );
        return Type::TVoid;
    }
    if !func_decl.requires.is_empty() {
        report_error(
            checker,
            type_expr.pos,
            "E0982",
            &format!(
                "typeof {name} has no function type to write: a function with requires cannot be used as a value"
            ),
        );
        return Type::TVoid;
    }
    let (parameters, result) = if func_index >= 0 {
        let params: Vec<Type> = func_decl
            .parameters
            .iter()
            .map(|parameter| checker.param_types[parameter.id].clone())
            .collect();
        (params, checker.functions[func_index].result.clone())
    } else {
        let busy_key = format!("typeof|{name}");
        checker.busy.insert(busy_key.clone(), true);
        let saved_chain = enter_typeof_chain(checker, name);
        let saved_environment = std::mem::take(&mut checker.environment);
        let signature = resolve_signature(checker, func_decl, -1, false);
        checker.environment = saved_environment;
        checker.typeof_chain = saved_chain;
        checker.busy.insert(busy_key, false);
        (signature.parameters, signature.result)
    };
    intern_composite(
        checker,
        Type::TFunc(Arc::new(FuncType {
            parameters: parameters.into_boxed_slice(),
            result,
            effects: sort_effects(&func_decl.effects),
            binder: -1,
            shared: find_shared_parameter(func_decl),
        })),
    )
}

fn sort_effects(effects: &[SmolStr]) -> Box<[SmolStr]> {
    let mut sorted = Vec::with_capacity(effects.len());
    for name in effects {
        if !sorted.contains(name) {
            sorted.push(name.clone());
        }
    }
    sorted.sort();
    sorted.into_boxed_slice()
}

fn find_effect_binder(checker: &Checker, effects: &[SmolStr]) -> i32 {
    if checker.function_index < 0 {
        return -1;
    }
    let effect_params = &checker.functions[checker.function_index]
        .declaration
        .effect_parameters;
    for name in effects {
        if effect_params.iter().any(|variable| variable == name) {
            return checker.function_index;
        }
    }
    -1
}

fn make_generator(checker: &Checker, element: Type, input: Type, effects: &[SmolStr]) -> Type {
    let sorted = sort_effects(effects);
    let binder = find_effect_binder(checker, &sorted);
    Type::TGenerator(Arc::new(GeneratorType {
        element,
        effects: sorted,
        binder,
        origin: -1,
        input,
    }))
}

fn note_written_function_type(checker: &mut Checker, type_expr: &TypeExpr, resolved: &Type) {
    if !checker.scopes[checker.current].is_source {
        return;
    }
    let key = type_key(resolved);
    let scope = checker.current;
    let written = checker.written_function_types.entry(key).or_default();
    if written
        .iter()
        .any(|site| site.scope == scope && site.type_pos_matches(type_expr.pos))
    {
        return;
    }
    written.push(WrittenFunctionType {
        scope,
        ty: type_expr.clone(),
    });
}

impl WrittenFunctionType {
    const fn type_pos_matches(&self, pos: Pos) -> bool {
        self.ty.pos.line == pos.line && self.ty.pos.column == pos.column
    }
}

fn find_type_shared(checker: &mut Checker, type_expr: &TypeExpr) -> i32 {
    if let Some(boxed) = &type_expr.result {
        let name = &boxed.result_from;
        if name.is_empty() {
            return -1;
        }
        for (index, parameter_name) in type_expr.parameter_names.iter().enumerate() {
            if parameter_name == name {
                return i32::try_from(index).unwrap_or(-1);
            }
        }
        let name_pos = find_from_name_pos(checker, boxed);
        report_error(
            checker,
            name_pos,
            "E0976",
            &format!(
                "from names {}, which is not a parameter of this function type; name the parameter, as in `({name}: T) => R from {name}`",
                quote_go(name)
            ),
        );
    }
    -1
}

pub(crate) fn resolve_type(checker: &mut Checker, type_expr: &TypeExpr) -> Type {
    stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
        resolve_type_inner(checker, type_expr)
    })
}

fn resolve_type_inner(checker: &mut Checker, type_expr: &TypeExpr) -> Type {
    if !type_expr.typeof_name.is_empty() {
        return resolve_typeof(checker, type_expr);
    }
    if report_effect_argument(checker, &type_expr.arguments) {
        return Type::TVoid;
    }
    if type_expr.is_func {
        let mut parameters = Vec::new();
        for argument in &type_expr.arguments {
            let parameter = resolve_type(checker, argument);
            if parameter != Type::TVoid {
                parameters.push(parameter);
            }
        }
        let result_type = func_result(checker, type_expr.result.as_deref());
        let sorted = sort_effects(&type_expr.effects);
        let binder = find_effect_binder(checker, &sorted);
        let shared = find_type_shared(checker, type_expr);
        let resolved = intern_composite(
            checker,
            Type::TFunc(Arc::new(FuncType {
                parameters: parameters.into_boxed_slice(),
                result: result_type,
                effects: sorted,
                binder,
                shared,
            })),
        );
        if shared < 0 {
            note_written_function_type(checker, type_expr, &resolved);
        }
        return resolved;
    }
    if type_expr.is_tuple {
        return tuple_type(checker, type_expr);
    }
    if reject_constant_type(checker, type_expr) {
        return Type::TVoid;
    }
    let arg_count = type_expr.arguments.len();
    if arg_count == 0
        && let Some(param_type) = checker.environment.get(type_expr.name.as_str())
    {
        return param_type.clone();
    }
    if type_expr.name.contains('.') {
        return qualified_type(checker, type_expr);
    }
    if let Some(&alias) = checker.scopes[checker.current]
        .aliases
        .get(type_expr.name.as_str())
    {
        return use_alias(checker, alias, type_expr);
    }
    if type_expr.name == "Ptr" && !user_type(checker, "Ptr") && imports_pointers(checker) {
        if arg_count != 1 {
            report_error(
                checker,
                type_expr.pos,
                "E0998",
                "Ptr takes one type argument",
            );
            return Type::TVoid;
        }
        let pointee = resolve_type(checker, &type_expr.arguments[0]);
        return resolve_pointer_type(checker, type_expr.pos, pointee);
    }
    if is_vector_name(&type_expr.name)
        && !user_type(checker, &type_expr.name)
        && let Some(vector) = resolve_vector_type(checker, type_expr)
    {
        return vector;
    }
    if type_expr.name == "Box" && !user_type(checker, "Box") {
        if arg_count != 1 {
            report_error(
                checker,
                type_expr.pos,
                "E0110",
                "Box takes one type argument",
            );
            return Type::TVoid;
        }
        let boxed = resolve_type(checker, &type_expr.arguments[0]);
        return intern_composite(checker, Type::TBox(Arc::new(boxed)));
    }
    if type_expr.name == "Dynamic" && !user_type(checker, "Dynamic") {
        return resolve_dynamic_type(checker, type_expr);
    }
    if type_expr.name == "Map" && !user_type(checker, "Map") {
        if arg_count != 2 {
            report_error(
                checker,
                type_expr.pos,
                "E0111",
                "Map takes two type arguments",
            );
            return Type::TVoid;
        }
        let key_type = resolve_type(checker, &type_expr.arguments[0]);
        let value_type = resolve_type(checker, &type_expr.arguments[1]);
        check_map_key(checker, type_expr.pos, key_type.clone());
        return intern_composite(checker, Type::TMap(Arc::new((key_type, value_type))));
    }
    if type_expr.name == "Generator" && !user_type(checker, "Generator") {
        if arg_count != 1 {
            report_error(
                checker,
                type_expr.pos,
                "E0195",
                "Generator takes one type argument",
            );
            return Type::TVoid;
        }
        let element = resolve_type(checker, &type_expr.arguments[0]);
        return make_generator(checker, element, Type::TVoid, &type_expr.effects);
    }
    if type_expr.name == "AsyncGenerator" && !user_type(checker, "AsyncGenerator") {
        return resolve_stream_type(checker, type_expr);
    }
    if type_expr.name == "Async" && !user_type(checker, "Async") {
        if arg_count != 1 {
            report_error(
                checker,
                type_expr.pos,
                "E1109",
                "Async takes one type argument, the value of the task",
            );
            return Type::TVoid;
        }
        let argument = &type_expr.arguments[0];
        let value = if argument.name != "void" || !argument.arguments.is_empty() || argument.is_func
        {
            resolve_type(checker, argument)
        } else {
            Type::TVoid
        };
        note_async_use(checker);
        return intern_composite(checker, Type::TAsync(Arc::new(value)));
    }
    if type_expr.name == "Coroutine" && !user_type(checker, "Coroutine") {
        if arg_count != 2 {
            report_error(
                checker,
                type_expr.pos,
                "E0197",
                "Coroutine takes two type arguments",
            );
            return Type::TVoid;
        }
        let input = resolve_type(checker, &type_expr.arguments[0]);
        let element = resolve_type(checker, &type_expr.arguments[1]);
        return make_generator(checker, element, input, &type_expr.effects);
    }
    if type_expr.name == "FixedArray" && !user_type(checker, "FixedArray") {
        if arg_count != 2 {
            report_error(
                checker,
                type_expr.pos,
                "E0995",
                "FixedArray takes an element type and a length, as in FixedArray<int, 4>",
            );
            return Type::TVoid;
        }
        let element = resolve_type(checker, &type_expr.arguments[0]);
        let length = resolve_fixed_length(checker, &type_expr.arguments[1]);
        if element == Type::TVoid || length == Type::TVoid {
            return Type::TVoid;
        }
        let fixed_type = Type::TFixedArray(Arc::new((element, length)));
        if find_fixed_array_size(checker, &fixed_type) > FIXED_ARRAY_SIZE_LIMIT {
            let shown = type_string(checker, &fixed_type);
            report_error(
                checker,
                type_expr.pos,
                "E0995",
                &format!(
                    "{shown} takes more than {FIXED_ARRAY_SIZE_LIMIT} bytes, the limit for a FixedArray; use an Array"
                ),
            );
            return Type::TVoid;
        }
        return intern_composite(checker, fixed_type);
    }
    if type_expr.name == "Array" {
        if arg_count != 1 {
            report_error(
                checker,
                type_expr.pos,
                "E0112",
                "Array takes one type argument",
            );
            return Type::TVoid;
        }
        let element = resolve_type(checker, &type_expr.arguments[0]);
        return intern_composite(checker, Type::TArray(Arc::new(element)));
    }
    if type_expr.name == "number" {
        let end = move_column(type_expr.pos, 6);
        report_error_fix(
            checker,
            type_expr.pos,
            "E0113",
            vec![
                create_fix("use int", vec![create_edit(type_expr.pos, end, "int")]),
                create_fix("use f64", vec![create_edit(type_expr.pos, end, "f64")]),
            ],
            "there is no `number`; use `int` or `f64`",
        );
        return Type::TInt;
    }
    if type_expr.name == "boolean" {
        let end = move_column(type_expr.pos, 7);
        report_error_fix(
            checker,
            type_expr.pos,
            "E0114",
            vec![create_fix(
                "use bool",
                vec![create_edit(type_expr.pos, end, "bool")],
            )],
            "use `bool`",
        );
        return Type::TBool;
    }
    if let Some(generic) = lookup_generic(checker, &type_expr.name) {
        let want = checker.generics[generic].parameters.len();
        if arg_count != want {
            report_error(
                checker,
                type_expr.pos,
                "E0115",
                &format!("{} takes {want} type arguments", type_expr.name),
            );
            return Type::TVoid;
        }
        let parameters = checker.generics[generic].parameters.clone();
        let arguments = resolve_type_arguments(checker, &type_expr.arguments, &parameters);
        note_type_bounds(checker, type_expr.pos, generic, arguments.clone());
        check_atomic_type(checker, type_expr.pos, generic, &arguments);
        return instantiate(checker, generic, arguments);
    }
    let named = lookup_type(checker, &type_expr.name).cloned();
    if named.is_none() && type_expr.name == "Range" && arg_count == 0 {
        return Type::TRange;
    }
    if named.is_none() && type_expr.name == "Tuple" {
        report_error(
            checker,
            type_expr.pos,
            "E0116",
            "there is no Tuple type; write a tuple type as #[A, B]",
        );
        return Type::TVoid;
    }
    if arg_count > 0 {
        report_error(
            checker,
            type_expr.pos,
            "E0117",
            &format!("type {} is not generic", type_expr.name),
        );
        return Type::TVoid;
    }
    if let Some(named_type) = named {
        return named_type;
    }
    report_unknown_type(checker, type_expr);
    Type::TVoid
}

pub(crate) fn report_unknown_type(checker: &mut Checker, type_expr: &TypeExpr) {
    if is_effect_name(checker, type_expr) {
        report_error(
            checker,
            type_expr.pos,
            "E1241",
            &format!("`{}` is an effect, not a type", type_expr.name),
        );
        return;
    }
    report_error(
        checker,
        type_expr.pos,
        "E0118",
        &format!("unknown type {}", quote_go(&type_expr.name)),
    );
}

fn report_effect_argument(checker: &mut Checker, arguments: &[TypeExpr]) -> bool {
    for index in 1..arguments.len() {
        let argument = &arguments[index];
        if is_effect_name(checker, argument) {
            let before = find_trailing_effects(&arguments[index - 1]);
            if !before.is_empty() {
                let mut effects: Vec<&str> = before.iter().map(SmolStr::as_str).collect();
                effects.push(&argument.name);
                report_error(
                    checker,
                    argument.pos,
                    "E1241",
                    &format!(
                        "`{}` is an effect, not a type; a type takes several effects in parentheses: write `uses ({})`",
                        argument.name,
                        effects.join(", ")
                    ),
                );
                return true;
            }
        }
    }
    false
}

fn find_trailing_effects(type_expr: &TypeExpr) -> &[SmolStr] {
    if !type_expr.effects.is_empty() {
        return &type_expr.effects;
    }
    if type_expr.is_func
        && let Some(result_type) = &type_expr.result
    {
        return find_trailing_effects(result_type);
    }
    &[]
}

fn is_effect_name(checker: &Checker, type_expr: &TypeExpr) -> bool {
    if type_expr.is_func
        || type_expr.is_tuple
        || !type_expr.typeof_name.is_empty()
        || !type_expr.arguments.is_empty()
        || lookup_type(checker, &type_expr.name).is_some()
    {
        return false;
    }
    let name = &type_expr.name;
    if matches!(name.as_str(), "io" | "alloc" | "unsafe") {
        return true;
    }
    find_effect_binder(checker, std::slice::from_ref(name)) >= 0
}

pub(crate) fn resolve_type_arguments(
    checker: &mut Checker,
    written: &[TypeExpr],
    parameters: &[i32],
) -> Vec<Type> {
    let mut arguments = Vec::with_capacity(written.len());
    for (index, item) in written.iter().enumerate() {
        if let Some(&parameter) = parameters.get(index)
            && checker.parameters[parameter].is_constant
        {
            arguments.push(resolve_constant_argument(checker, item, parameter));
        } else {
            arguments.push(resolve_type(checker, item));
        }
    }
    arguments
}

fn qualified_type(checker: &mut Checker, type_expr: &TypeExpr) -> Type {
    let (alias, name) = type_expr
        .name
        .split_once('.')
        .unwrap_or((&type_expr.name, ""));
    let scope = checker.scopes[checker.current]
        .modules
        .get(alias)
        .map_or(-1, |path| source_scope(checker, path));
    if scope < 0 {
        report_error(
            checker,
            type_expr.pos,
            "E0403",
            &format!(
                "unknown module {} in type {}; import it with `import * as {alias} from \"...\"`",
                quote_go(alias),
                type_expr.name
            ),
        );
        return Type::TVoid;
    }
    let Some(declaration) = exported(checker, type_expr.pos, scope, name) else {
        return Type::TVoid;
    };
    let is_type = matches!(
        declaration,
        Decl::Struct(_) | Decl::Enum(_) | Decl::Distinct(_) | Decl::Alias(_)
    );
    if !is_type {
        report_error(
            checker,
            type_expr.pos,
            "E0404",
            &format!("{} is not a type", type_expr.name),
        );
        return Type::TVoid;
    }
    let arg_count = type_expr.arguments.len();
    if let Some(&alias_index) = checker.scopes[scope].aliases.get(name) {
        return use_alias(checker, alias_index, type_expr);
    }
    if let Some(&generic) = checker.scopes[scope].generics.get(name)
        && !checker.scopes[scope].types.contains_key(name)
    {
        let want = checker.generics[generic].parameters.len();
        if arg_count != want {
            report_error(
                checker,
                type_expr.pos,
                "E0115",
                &format!("{} takes {want} type arguments", type_expr.name),
            );
            return Type::TVoid;
        }
        let parameters = checker.generics[generic].parameters.clone();
        let arguments = resolve_type_arguments(checker, &type_expr.arguments, &parameters);
        note_type_bounds(checker, type_expr.pos, generic, arguments.clone());
        check_atomic_type(checker, type_expr.pos, generic, &arguments);
        return instantiate(checker, generic, arguments);
    }
    if arg_count > 0 {
        report_error(
            checker,
            type_expr.pos,
            "E0117",
            &format!("type {} is not generic", type_expr.name),
        );
        return Type::TVoid;
    }
    checker.scopes[scope]
        .types
        .get(name)
        .cloned()
        .unwrap_or(Type::TVoid)
}

fn resolve_dynamic_type(checker: &mut Checker, type_expr: &TypeExpr) -> Type {
    if type_expr.arguments.len() != 1 {
        report_error(
            checker,
            type_expr.pos,
            "E1022",
            "Dynamic takes one trait argument",
        );
        return Type::TVoid;
    }
    let argument = &type_expr.arguments[0];
    let trait_index = if argument.arguments.is_empty() && !argument.is_func && !argument.is_tuple {
        lookup_trait(checker, &argument.name)
    } else {
        -1
    };
    if trait_index < 0 {
        let written = resolve_type(checker, argument);
        if written == Type::TVoid {
            return Type::TVoid;
        }
        let message = format!(
            "Dynamic takes a trait, and {} is not a trait",
            type_string(checker, &written)
        );
        report_error(checker, argument.pos, "E1022", &message);
        return Type::TVoid;
    }
    let file = checker.scopes[checker.current].file.to_string();
    checker.dynamic_traits.push(DynamicTraitUse {
        pos: type_expr.pos,
        trait_index,
        file,
    });
    Type::TDynamic(trait_index)
}

fn user_type(checker: &Checker, name: &str) -> bool {
    lookup_generic(checker, name).is_some()
        || lookup_type(checker, name).is_some()
        || checker.scopes[checker.current].aliases.contains_key(name)
}

pub(crate) fn resolve_alias(checker: &mut Checker, alias: i32, use_pos: Pos) -> bool {
    let state = checker.aliases[alias].state;
    if state == 2 {
        return true;
    }
    if state == 3 {
        return false;
    }
    if state == 1 {
        checker.aliases[alias].state = 3;
        let alias_name = checker.aliases[alias].name.clone();
        report_error(
            checker,
            use_pos,
            "E0972",
            &format!("type alias {alias_name} refers to itself; a recursive type needs an enum"),
        );
        return false;
    }
    checker.aliases[alias].state = 1;
    let info = checker.aliases[alias].clone();
    let saved_scope = enter(checker, info.scope);
    let parameters = make_parameters(checker, &info.type_parameters);
    let env = make_env(checker, &parameters);
    let saved_env = std::mem::replace(&mut checker.environment, env);
    let body = resolve_type(checker, &info.body);
    checker.environment = saved_env;
    enter(checker, saved_scope);
    if checker.aliases[alias].state == 1 {
        checker.aliases[alias].state = 2;
        checker.aliases[alias].r#type = body.clone();
        if info.type_parameters.is_empty() {
            checker.scopes[info.scope].types.insert(info.name, body);
        }
    }
    checker.aliases[alias].state == 2
}

fn use_alias(checker: &mut Checker, alias: i32, type_expr: &TypeExpr) -> Type {
    if !resolve_alias(checker, alias, type_expr.pos) {
        return Type::TVoid;
    }
    let info = checker.aliases[alias].clone();
    let want = info.type_parameters.len();
    let arg_count = type_expr.arguments.len();
    if arg_count != want {
        report_error(
            checker,
            type_expr.pos,
            "E0973",
            &format!(
                "type alias {} takes {want} type arguments, found {arg_count}",
                info.name
            ),
        );
        return Type::TVoid;
    }
    if want == 0 {
        note_alias_use(checker, &info.name, &info.r#type);
        return info.r#type;
    }
    let arguments: Vec<Type> = type_expr
        .arguments
        .iter()
        .map(|argument| resolve_type(checker, argument))
        .collect();
    let saved_scope = enter(checker, info.scope);
    let saved_env = std::mem::take(&mut checker.environment);
    for (param_name, argument) in info.type_parameters.iter().zip(arguments) {
        checker.environment.insert(param_name.clone(), argument);
    }
    let body = resolve_type(checker, &info.body);
    checker.environment = saved_env;
    enter(checker, saved_scope);
    note_alias_use(checker, &info.name, &body);
    body
}

fn note_alias_use(checker: &mut Checker, name: &SmolStr, ty: &Type) {
    checker.alias_names.insert(type_key(ty), name.clone());
}

fn tuple_type(checker: &mut Checker, type_expr: &TypeExpr) -> Type {
    let count = type_expr.arguments.len();
    if count < 2 {
        report_error(
            checker,
            type_expr.pos,
            "E0718",
            &format!("a tuple type needs at least two element types, found {count}"),
        );
        return Type::TVoid;
    }
    let elements: Vec<Type> = type_expr
        .arguments
        .iter()
        .map(|argument| resolve_type(checker, argument))
        .collect();
    find_tuple_type(checker, elements)
}

pub(crate) fn find_tuple_type(checker: &mut Checker, elements: Vec<Type>) -> Type {
    let key = format!("T|{}", type_keys(&elements));
    if let Some(ty) = checker.instances.get(&key) {
        return ty.clone();
    }
    let fields: Vec<Field> = elements
        .iter()
        .enumerate()
        .map(|(index, element)| Field {
            name: SmolStr::new(index.to_string()),
            ty: element.clone(),
            default: None,
            pos: zero_pos(),
        })
        .collect();
    let struct_index = checker.structs.push(StructInfo {
        name: SmolStr::new_static("Tuple"),
        module: SmolStr::default(),
        scope: 0,
        pos: zero_pos(),
        opaque: false,
        tuple: true,
        arguments: elements,
        generic: -1,
        fields,
    });
    let ty = Type::TStruct(struct_index);
    checker.instances.insert(key, ty.clone());
    checker.instance_types.push(ty.clone());
    ty
}

const fn zero_pos() -> Pos {
    Pos { line: 0, column: 0 }
}

pub(crate) fn resolve_fields(checker: &mut Checker, declarations: &[FieldDecl]) -> Vec<Field> {
    let mut fields = Vec::with_capacity(declarations.len());
    let mut seen: Set<SmolStr> = Set::default();
    let arena = Arc::clone(&checker.scopes[checker.current].arena);
    for field_decl in declarations {
        if !seen.insert(field_decl.name.clone()) {
            report_error(
                checker,
                field_decl.pos,
                "E0105",
                &format!("field {} is declared twice", quote_go(&field_decl.name)),
            );
        }
        let field_type = resolve_type(checker, &field_decl.ty);
        fields.push(Field {
            name: field_decl.name.clone(),
            ty: field_type,
            default: field_decl
                .default
                .map(|expr_id| (Arc::clone(&arena), expr_id)),
            pos: field_decl.pos,
        });
    }
    fields
}

pub(crate) fn resolve_variants(
    checker: &mut Checker,
    declarations: &[VariantDecl],
) -> Vec<Variant> {
    let mut variants = Vec::with_capacity(declarations.len());
    for (index, declaration) in declarations.iter().enumerate() {
        let fields = resolve_fields(checker, &declaration.fields);
        variants.push(Variant {
            name: declaration.name.clone(),
            index: i32::try_from(index).unwrap_or(0),
            fields,
        });
    }
    variants
}

pub(crate) fn build_generic(checker: &mut Checker, generic: i32) {
    if checker.generics[generic].state != GenericState::Unbuilt {
        return;
    }
    checker.generics[generic].state = GenericState::Building;
    let saved_scope = enter(checker, checker.generics[generic].scope);
    let parameters = checker.generics[generic].parameters.clone();
    let env = make_env(checker, &parameters);
    let saved_env = std::mem::replace(&mut checker.environment, env);
    if checker.generics[generic].is_struct {
        let field_declarations = Arc::clone(&checker.generics[generic].field_declarations);
        let fields = resolve_fields(checker, &field_declarations);
        if checker.checking_bodies {
            checker.pending_defaults.push(generic);
        }
        checker.generics[generic].fields = fields;
    } else {
        let variant_declarations = Arc::clone(&checker.generics[generic].variant_declarations);
        let variants = resolve_variants(checker, &variant_declarations);
        checker.generics[generic].variants = variants;
    }
    checker.environment = saved_env;
    check_poly_recursion(checker, generic);
    checker.generics[generic].state = GenericState::Built;
    let pending = std::mem::take(&mut checker.generics[generic].pending);
    for instance in pending {
        fill_instance(checker, generic, &instance);
    }
    enter(checker, saved_scope);
}

pub(crate) fn instantiate(checker: &mut Checker, generic: i32, arguments: Vec<Type>) -> Type {
    build_generic(checker, generic);
    let key = format!("{generic}|{}", type_keys(&arguments));
    if let Some(ty) = checker.instances.get(&key) {
        return ty.clone();
    }
    let info = &checker.generics[generic];
    let pos = if info.module.is_empty() {
        zero_pos()
    } else {
        info.pos
    };
    let name = info.name.clone();
    let module = info.module.clone();
    let scope = info.scope;
    let opaque = info.opaque;
    let is_struct = info.is_struct;
    let building = info.state == GenericState::Building;
    let ty = if is_struct {
        let idx = checker.structs.push(StructInfo {
            name,
            module,
            scope,
            pos,
            opaque,
            tuple: false,
            arguments,
            generic,
            fields: Vec::new(),
        });
        Type::TStruct(idx)
    } else {
        let idx = checker.enums.push(EnumInfo {
            name,
            module,
            scope,
            pos,
            arguments,
            generic,
            variants: Vec::new(),
        });
        Type::TEnum(idx)
    };
    checker.instances.insert(key, ty.clone());
    if building {
        checker.generics[generic].pending.push(ty.clone());
        return ty;
    }
    fill_instance(checker, generic, &ty);
    ty
}

fn fill_instance(checker: &mut Checker, generic: i32, instance: &Type) {
    let parameters = checker.generics[generic].parameters.clone();
    let template_fields = checker.generics[generic].fields.clone();
    let template_variants = checker.generics[generic].variants.clone();
    let mut bindings: Map<i32, Type> = Map::default();
    match instance {
        Type::TStruct(index) => {
            let arguments = checker.structs[*index].arguments.clone();
            for (param, arg) in parameters.iter().zip(arguments) {
                bindings.insert(*param, arg);
            }
            let fields: Vec<Field> = template_fields
                .iter()
                .map(|field| Field {
                    name: field.name.clone(),
                    ty: substitute(checker, &field.ty, &bindings),
                    default: field.default.clone(),
                    pos: field.pos,
                })
                .collect();
            checker.structs[*index].fields = fields;
        }
        Type::TEnum(index) => {
            let arguments = checker.enums[*index].arguments.clone();
            for (param, arg) in parameters.iter().zip(arguments) {
                bindings.insert(*param, arg);
            }
            let variants: Vec<Variant> = template_variants
                .iter()
                .map(|variant| {
                    let fields = variant
                        .fields
                        .iter()
                        .map(|field| Field {
                            name: field.name.clone(),
                            ty: substitute(checker, &field.ty, &bindings),
                            default: None,
                            pos: field.pos,
                        })
                        .collect();
                    Variant {
                        name: variant.name.clone(),
                        index: variant.index,
                        fields,
                    }
                })
                .collect();
            checker.enums[*index].variants = variants;
        }
        _ => {}
    }
    checker.instance_types.push(instance.clone());
    if checker.checking_bodies {
        queue_instance_defaults(checker, &template_fields, instance);
    }
}

fn queue_instance_defaults(checker: &mut Checker, fields: &[Field], instance: &Type) {
    if let Type::TStruct(index) = instance {
        if any_type_parameter(checker, &checker.structs[*index].arguments) {
            return;
        }
        if fields
            .iter()
            .any(|field| field.default.is_some() && contains_type_parameter(checker, &field.ty))
        {
            checker.pending_instance_defaults.push(*index);
        }
    }
}

fn resolve_fixed_length(checker: &mut Checker, argument: &TypeExpr) -> Type {
    if argument.is_constant {
        let (negative, digits) = argument
            .name
            .strip_prefix('-')
            .map_or((false, argument.name.as_str()), |rest| (true, rest));
        if let Some(value) = parse_length_text(digits) {
            if negative && value != 0 {
                report_error(
                    checker,
                    argument.pos,
                    "E0995",
                    &format!(
                        "the length of a FixedArray cannot be negative, found {}",
                        argument.name
                    ),
                );
                return Type::TVoid;
            }
            if value >= 0 {
                return Type::TConst(value);
            }
        }
        report_error(
            checker,
            argument.pos,
            "E0995",
            &format!(
                "the length {} of a FixedArray does not fit an int",
                argument.name
            ),
        );
        return Type::TVoid;
    }
    let is_name = argument.arguments.is_empty()
        && !argument.is_func
        && !argument.is_tuple
        && argument.typeof_name.is_empty()
        && !argument.name.is_empty();
    if is_name && let Some(bound) = find_constant_parameter(checker, &argument.name).cloned() {
        if let Type::TConst(value) = bound
            && value < 0
        {
            report_error(
                checker,
                argument.pos,
                "E0995",
                &format!(
                    "the length of a FixedArray cannot be negative, found {} = {value}",
                    argument.name
                ),
            );
            return Type::TVoid;
        }
        return bound;
    }
    let found = if is_name {
        format!("`{}`", argument.name)
    } else {
        "a type".to_owned()
    };
    report_error(
        checker,
        argument.pos,
        "E0995",
        &format!(
            "the length of a FixedArray is an integer literal or a constant parameter, found {found}"
        ),
    );
    Type::TVoid
}

fn parse_length_text(text: &str) -> Option<i64> {
    let cleaned = text.replace('_', "");
    let mut digits = cleaned.as_str();
    let radix = if digits.starts_with("0x") || digits.starts_with("0X") {
        digits = &digits[2..];
        16
    } else if digits.starts_with("0b") || digits.starts_with("0B") {
        digits = &digits[2..];
        2
    } else if digits.starts_with("0o") || digits.starts_with("0O") {
        digits = &digits[2..];
        8
    } else if digits.len() >= 2 && digits.starts_with('0') {
        digits = &digits[1..];
        8
    } else {
        10
    };
    i64::from_str_radix(digits, radix).ok()
}

pub(crate) fn substitute(checker: &mut Checker, ty: &Type, bindings: &Map<i32, Type>) -> Type {
    match ty {
        Type::TParam(param) => bindings.get(param).cloned().unwrap_or_else(|| ty.clone()),
        Type::TArray(element) => {
            let new_element = substitute(checker, element, bindings);
            intern_composite(checker, Type::TArray(Arc::new(new_element)))
        }
        Type::TBox(element) => {
            let new_element = substitute(checker, element, bindings);
            intern_composite(checker, Type::TBox(Arc::new(new_element)))
        }
        Type::TPtr(element) => {
            let new_element = substitute(checker, element, bindings);
            intern_composite(checker, Type::TPtr(Arc::new(new_element)))
        }
        Type::TAsync(value) => {
            let new_value = substitute(checker, value, bindings);
            intern_composite(checker, Type::TAsync(Arc::new(new_value)))
        }
        Type::TFixedArray(pair) => {
            let new_element = substitute(checker, &pair.0, bindings);
            let new_length = substitute(checker, &pair.1, bindings);
            intern_composite(
                checker,
                Type::TFixedArray(Arc::new((new_element, new_length))),
            )
        }
        Type::TGenerator(gen_ty) => {
            if !contains_type_parameter(checker, &gen_ty.element)
                && !contains_type_parameter(checker, &gen_ty.input)
            {
                return ty.clone();
            }
            let new_element = substitute(checker, &gen_ty.element, bindings);
            let new_input = substitute(checker, &gen_ty.input, bindings);
            Type::TGenerator(Arc::new(GeneratorType {
                element: new_element,
                effects: gen_ty.effects.clone(),
                binder: gen_ty.binder,
                origin: gen_ty.origin,
                input: new_input,
            }))
        }
        Type::TAsyncGenerator(gen_ty) => {
            if !contains_type_parameter(checker, &gen_ty.element) {
                return ty.clone();
            }
            let new_element = substitute(checker, &gen_ty.element, bindings);
            Type::TAsyncGenerator(Arc::new(AsyncGeneratorType {
                element: new_element,
                effects: gen_ty.effects.clone(),
                binder: gen_ty.binder,
                origin: gen_ty.origin,
            }))
        }
        Type::TMap(pair) => {
            let new_key = substitute(checker, &pair.0, bindings);
            let new_value = substitute(checker, &pair.1, bindings);
            intern_composite(checker, Type::TMap(Arc::new((new_key, new_value))))
        }
        Type::TFunc(func) => {
            if !contains_type_parameter(checker, ty) {
                return ty.clone();
            }
            let mut new_params = Vec::with_capacity(func.parameters.len());
            for parameter in &func.parameters {
                let new_param = substitute(checker, parameter, bindings);
                if new_param != Type::TVoid {
                    new_params.push(new_param);
                }
            }
            let new_result = substitute(checker, &func.result, bindings);
            intern_composite(
                checker,
                Type::TFunc(Arc::new(FuncType {
                    parameters: new_params.into_boxed_slice(),
                    result: new_result,
                    effects: func.effects.clone(),
                    binder: func.binder,
                    shared: func.shared,
                })),
            )
        }
        Type::TStruct(index) => {
            let info = &checker.structs[*index];
            if info.arguments.is_empty() {
                return ty.clone();
            }
            let args = info.arguments.clone();
            let tuple = info.tuple;
            let generic = info.generic;
            let arguments = substitute_all(checker, &args, bindings);
            if tuple {
                find_tuple_type(checker, arguments)
            } else {
                instantiate(checker, generic, arguments)
            }
        }
        Type::TEnum(index) => {
            let info = &checker.enums[*index];
            if info.arguments.is_empty() {
                return ty.clone();
            }
            let args = info.arguments.clone();
            let generic = info.generic;
            let arguments = substitute_all(checker, &args, bindings);
            instantiate(checker, generic, arguments)
        }
        _ => ty.clone(),
    }
}

pub(crate) fn substitute_all(
    checker: &mut Checker,
    types: &[Type],
    bindings: &Map<i32, Type>,
) -> Vec<Type> {
    types
        .iter()
        .map(|ty| substitute(checker, ty, bindings))
        .collect()
}
