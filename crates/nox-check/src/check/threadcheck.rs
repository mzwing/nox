//! Compile-time thread rules (`Sendable`, handles, atomics) (`check/threadcheck.nra`)

use nox_syntax::arena::{AstArena, ExprId};
use nox_syntax::ast::{Arg, Expr, FuncDecl, NodeId, Pos};
use nox_syntax::parser::quote_go;

use crate::check::check::{
    BodyRef, Checker, get_expression_id, get_expression_pos, get_node_type, get_ref, report_error,
    type_string,
};
use crate::collections::Set;
use crate::types::{Field, Type, type_key};

struct HandleType {
    module: &'static str,
    name: &'static str,
    sendable: bool,
    compare: &'static str,
}

const THREAD_HANDLES: &[HandleType] = &[
    HandleType {
        module: "std/thread",
        name: "Thread",
        sendable: false,
        compare: "compare the values it gives",
    },
    HandleType {
        module: "std/thread",
        name: "Scope",
        sendable: false,
        compare: "compare the values it gives",
    },
    HandleType {
        module: "std/channel",
        name: "Sender",
        sendable: true,
        compare: "compare the values sent through the channel",
    },
    HandleType {
        module: "std/channel",
        name: "Receiver",
        sendable: true,
        compare: "compare the values received from the channel",
    },
    HandleType {
        module: "std/shared",
        name: "Shared",
        sendable: true,
        compare: "compare the values it holds, from Shared.get",
    },
    HandleType {
        module: "std/atomic",
        name: "Atomic",
        sendable: true,
        compare: "compare the values it holds, from Atomic.load",
    },
];

struct ThreadFunction {
    module: &'static str,
    name: &'static str,
    work: usize,
}

const THREAD_FUNCTIONS: &[ThreadFunction] = &[
    ThreadFunction {
        module: "std/thread",
        name: "start",
        work: 1,
    },
    ThreadFunction {
        module: "std/thread",
        name: "startAsync",
        work: 1,
    },
    ThreadFunction {
        module: "std/parallel",
        name: "map",
        work: 1,
    },
];

struct Unsendable {
    text: String,
    kind: &'static str,
}

#[must_use]
pub(crate) fn is_thread_module(path: &str) -> bool {
    matches!(
        path,
        "std/thread"
            | "std/parallel"
            | "std/channel"
            | "std/shared"
            | "std/atomic"
            | "std/internal/thread"
    )
}

#[must_use]
pub(crate) fn is_sendable_trait(checker: &Checker, trait_index: i32) -> bool {
    trait_index >= 0
        && checker.traits[trait_index].module.is_empty()
        && checker.traits[trait_index].name == "Sendable"
}

fn find_sendable_trait(checker: &Checker) -> i32 {
    if let Some(&index) = checker.scopes[0].traits.get("Sendable")
        && is_sendable_trait(checker, index)
    {
        return index;
    }
    -1
}

fn find_handle(checker: &Checker, ty: &Type) -> Option<&'static HandleType> {
    if let Type::TStruct(index) = ty {
        let info = &checker.structs[*index];
        return THREAD_HANDLES
            .iter()
            .find(|handle| info.name == handle.name && info.module == handle.module);
    }
    None
}

#[must_use]
pub(crate) fn is_thread_handle(checker: &Checker, ty: &Type) -> bool {
    find_handle(checker, ty).is_some()
}

fn is_scope_type(checker: &Checker, ty: &Type) -> bool {
    if let Type::TStruct(index) = ty {
        checker.structs[*index].name == "Scope" && checker.structs[*index].module == "std/thread"
    } else {
        false
    }
}

fn is_cell(checker: &Checker, ty: &Type) -> bool {
    if let Type::TStruct(index) = ty {
        checker.structs[*index].module == "std/cell" && checker.structs[*index].name == "Cell"
    } else {
        false
    }
}

#[must_use]
pub(crate) fn is_sendable(checker: &Checker, ty: &Type) -> bool {
    let mut seen = Set::default();
    find_unsendable(checker, ty, &mut seen).text.is_empty()
}

fn find_unsendable(checker: &Checker, ty: &Type, seen: &mut Set<String>) -> Unsendable {
    let key = type_key(ty);
    if !seen.insert(key) {
        return Unsendable {
            text: String::new(),
            kind: "",
        };
    }
    let text = type_string(checker, ty);
    match ty {
        Type::TParam(param) => {
            let sendable = find_sendable_trait(checker);
            if let Some(bounds) = checker.bounds.get(param)
                && bounds.contains(&sendable)
            {
                return Unsendable {
                    text: String::new(),
                    kind: "",
                };
            }
            Unsendable {
                text,
                kind: "parameter",
            }
        }
        Type::TFunc(_) => Unsendable {
            text,
            kind: "function",
        },
        Type::TPtr(_)
        | Type::TDynamic(_)
        | Type::TAsync(_)
        | Type::TAsyncGenerator(_)
        | Type::TGenerator(_)
        | Type::THandle
        | Type::TModule(_)
        | Type::TVoid => Unsendable {
            text: String::new(),
            kind: "",
        }
        .with_text(text),
        Type::TArray(element) | Type::TBox(element) => find_unsendable(checker, element, seen),
        Type::TFixedArray(pair) => find_unsendable(checker, &pair.0, seen),
        Type::TMap(pair) => {
            let key_part = find_unsendable(checker, &pair.0, seen);
            if !key_part.text.is_empty() {
                return key_part;
            }
            find_unsendable(checker, &pair.1, seen)
        }
        Type::TDistinct(index) => checker.distincts[*index].base.as_ref().map_or(
            Unsendable {
                text: String::new(),
                kind: "",
            },
            |base| find_unsendable(checker, base, seen),
        ),
        Type::TStruct(_) | Type::TEnum(_) => find_nominal_unsendable(checker, ty, &text, seen),
        _ => Unsendable {
            text: String::new(),
            kind: "",
        },
    }
}

impl Unsendable {
    fn with_text(self, text: String) -> Self {
        Self {
            text,
            kind: self.kind,
        }
    }
}

fn find_nominal_unsendable(
    checker: &Checker,
    ty: &Type,
    text: &str,
    seen: &mut Set<String>,
) -> Unsendable {
    if is_cell(checker, ty) {
        return Unsendable {
            text: text.to_owned(),
            kind: "cell",
        };
    }
    if let Some(handle) = find_handle(checker, ty) {
        if !handle.sendable {
            return Unsendable {
                text: text.to_owned(),
                kind: "",
            };
        }
        if let Type::TStruct(index) = ty {
            for argument in &checker.structs[*index].arguments {
                let argument_part = find_unsendable(checker, argument, seen);
                if !argument_part.text.is_empty() {
                    return argument_part;
                }
            }
        }
        return Unsendable {
            text: String::new(),
            kind: "",
        };
    }
    let mut fields: Vec<&Field> = Vec::new();
    match ty {
        Type::TStruct(index) => fields.extend(checker.structs[*index].fields.iter()),
        Type::TEnum(index) => {
            for variant in &checker.enums[*index].variants {
                fields.extend(variant.fields.iter());
            }
        }
        _ => {}
    }
    for field in fields {
        let part = find_unsendable(checker, &field.ty, seen);
        if !part.text.is_empty() {
            return Unsendable {
                text: format!("{} in field {} of {text}", part.text, quote_go(&field.name)),
                kind: part.kind,
            };
        }
    }
    Unsendable {
        text: String::new(),
        kind: "",
    }
}

pub(crate) fn check_sendable(checker: &mut Checker, pos: Pos, ty: &Type, site: &str) {
    let mut seen = Set::default();
    let part = find_unsendable(checker, ty, &mut seen);
    if part.text.is_empty() {
        return;
    }
    let text = type_string(checker, ty);
    let mut detail = if part.text == text {
        String::new()
    } else {
        format!(", because of {}", part.text)
    };
    match part.kind {
        "cell" => detail.push_str("; keep state that threads share in a Shared from std/shared"),
        "parameter" => detail.push_str("; declare the type parameter as <T: Sendable>"),
        "function" => detail.push_str("; a function value does not show what it captures"),
        _ => {}
    }
    report_error(
        checker,
        pos,
        "E1190",
        &format!("{site}: {text} is not Sendable{detail}"),
    );
}

const fn is_atomic_value(ty: &Type) -> bool {
    matches!(
        ty,
        Type::TBool
            | Type::TInt
            | Type::TI8
            | Type::TI16
            | Type::TI32
            | Type::TU8
            | Type::TU16
            | Type::TU32
            | Type::TU64
    )
}

fn report_atomic_value(checker: &mut Checker, pos: Pos, ty: &Type) {
    let text = type_string(checker, ty);
    report_error(
        checker,
        pos,
        "E1411",
        &format!(
            "Atomic<{text}> is not allowed: an Atomic holds bool or an integer type up to 64 bits; keep other values in a Shared from std/shared"
        ),
    );
}

pub(crate) fn check_atomic_type(checker: &mut Checker, pos: Pos, generic: i32, arguments: &[Type]) {
    if !checker.threads || arguments.len() != 1 {
        return;
    }
    let info = &checker.generics[generic];
    if info.module != "std/atomic" || info.name != "Atomic" {
        return;
    }
    if !checker.scopes.is_empty() && checker.scopes[checker.current].path == "std/atomic" {
        return;
    }
    if !is_atomic_value(&arguments[0]) {
        report_atomic_value(checker, pos, &arguments[0]);
    }
}

#[must_use]
pub(crate) fn describe_handle(checker: &Checker, ty: &Type) -> String {
    let Some(handle) = find_handle(checker, ty) else {
        return String::new();
    };
    if handle.name == "Atomic" {
        "an Atomic".to_owned()
    } else {
        format!("a {}", handle.name)
    }
}

#[must_use]
pub(crate) fn describe_compare(checker: &Checker, ty: &Type) -> &'static str {
    find_handle(checker, ty).map_or("", |handle| handle.compare)
}

pub(crate) fn report_sendable_written(checker: &mut Checker, pos: Pos, form: &str) {
    report_error(
        checker,
        pos,
        "E1194",
        &format!(
            "cannot write `{form} Sendable`: the compiler implements Sendable for every type whose parts can cross a thread"
        ),
    );
}

pub(crate) fn check_thread_call(
    checker: &mut Checker,
    func_index: i32,
    arena: &AstArena,
    arguments: &[Arg],
    pos: Pos,
    result: &Type,
) {
    if is_instance_body(checker) {
        return;
    }
    let info = checker.functions[func_index].clone();
    if info.module == "std/channel" && info.name == "create" {
        check_channel_element(checker, pos, result);
        return;
    }
    if info.module == "std/shared" || info.module == "std/atomic" {
        check_shared_call(
            checker,
            &info.module,
            &info.name,
            arena,
            arguments,
            pos,
            result,
        );
        return;
    }
    let Some(work) = THREAD_FUNCTIONS
        .iter()
        .find(|entry| info.name == entry.name && info.module == entry.module)
        .map(|entry| entry.work)
    else {
        return;
    };
    if work >= arguments.len() {
        return;
    }
    if info.module == "std/thread"
        && info.name == "start"
        && is_async_work(checker, arena, arguments[work].value)
    {
        report_async_thread(checker, get_expression_pos(arena, arguments[work].value));
        return;
    }
    check_thread_function(
        checker,
        arena,
        arguments[work].value,
        info.name == "startAsync",
    );
    if info.module == "std/parallel"
        && let Some(first) = arguments.first()
        && let Some(Type::TArray(element)) =
            get_node_type(checker, get_expression_id(arena, first.value)).cloned()
    {
        check_sendable(
            checker,
            get_expression_pos(arena, first.value),
            &element,
            "the items of Parallel.map",
        );
    }
}

fn check_channel_element(checker: &mut Checker, pos: Pos, result: &Type) {
    if let Type::TStruct(tuple_index) = result
        && let Some(first_field) = checker.structs[*tuple_index].fields.first()
        && let Type::TStruct(sender_index) = first_field.ty
        && let [argument] = checker.structs[sender_index].arguments.as_slice()
    {
        let argument = argument.clone();
        check_sendable(checker, pos, &argument, "the values of Channel.create");
    }
}

fn check_shared_call(
    checker: &mut Checker,
    module: &str,
    name: &str,
    arena: &AstArena,
    arguments: &[Arg],
    pos: Pos,
    result: &Type,
) {
    if name == "create" {
        if let Some(value_type) = find_handle_argument(checker, result) {
            if module == "std/shared" {
                check_sendable(checker, pos, &value_type, "the value of Shared.create");
            } else if !is_atomic_value(&value_type) {
                report_atomic_value(checker, pos, &value_type);
            }
        }
        return;
    }
    if module == "std/atomic"
        && name == "add"
        && let Some(first) = arguments.first()
        && let Some(atomic_type) = get_node_type(checker, get_expression_id(arena, first.value))
        && find_handle_argument(checker, atomic_type).is_some_and(|inner| inner == Type::TBool)
    {
        report_error(
            checker,
            pos,
            "E1412",
            "Atomic.add needs an integer type, found Atomic<bool>; use Atomic.store or Atomic.compareExchange",
        );
        return;
    }
    if module == "std/shared"
        && (name == "update" || name == "read")
        && let Some(callback) = arguments.get(1)
    {
        check_lock_callback(checker, arena, callback.value, &format!("Shared.{name}"));
    }
}

fn find_handle_argument(checker: &Checker, ty: &Type) -> Option<Type> {
    if let Type::TStruct(index) = ty
        && let [argument] = checker.structs[*index].arguments.as_slice()
    {
        return Some(argument.clone());
    }
    None
}

fn check_lock_callback(checker: &mut Checker, arena: &AstArena, callback: ExprId, name: &str) {
    let mut is_async = matches!(&arena[callback], Expr::AsyncExpr { .. });
    let node_id = get_expression_id(arena, callback);
    if let BodyRef::Function(func_index) = get_ref(checker, node_id)
        && checker.functions[*func_index].declaration.is_async
    {
        is_async = true;
    }
    if let Some(Type::TFunc(func)) = get_node_type(checker, node_id)
        && matches!(func.result, Type::TAsync(_))
    {
        is_async = true;
    }
    if is_async {
        report_error(
            checker,
            get_expression_pos(arena, callback),
            "E1410",
            &format!(
                "the callback of {name} cannot be async: it runs while the lock is held, and a task must not suspend there"
            ),
        );
    }
}

fn is_async_work(checker: &Checker, arena: &AstArena, work: ExprId) -> bool {
    match &arena[work] {
        Expr::AsyncExpr { body, .. } => matches!(&arena[*body], Expr::ArrowExpr { .. }),
        Expr::Ident { id, .. } | Expr::FieldExpr { id, .. } => {
            matches!(get_ref(checker, *id), BodyRef::Function(func_index) if checker.functions[*func_index].declaration.is_async)
        }
        _ => false,
    }
}

fn report_async_thread(checker: &mut Checker, pos: Pos) {
    report_error(
        checker,
        pos,
        "E1192",
        "Thread.start takes a plain function; use Thread.startAsync to run an async function on a thread",
    );
}

fn check_thread_function(checker: &mut Checker, arena: &AstArena, work: ExprId, runs_task: bool) {
    match &arena[work] {
        Expr::AsyncExpr { pos, body, .. } => {
            if let Expr::ArrowExpr { id, .. } = &arena[*body] {
                check_arrow_captures(checker, *id, *pos);
                check_thread_result(checker, *id, *pos, runs_task);
            } else {
                report_function_value(checker, get_expression_pos(arena, work));
            }
        }
        Expr::ArrowExpr { id, pos, .. } => {
            check_arrow_captures(checker, *id, *pos);
            check_thread_result(checker, *id, *pos, runs_task);
        }
        Expr::Ident { id, pos, .. } | Expr::FieldExpr { id, pos, .. } => {
            check_named_thread_function(checker, *id, *pos, runs_task);
        }
        _ => report_function_value(checker, get_expression_pos(arena, work)),
    }
}

fn check_named_thread_function(checker: &mut Checker, node_id: NodeId, pos: Pos, runs_task: bool) {
    if matches!(get_ref(checker, node_id), BodyRef::Function(_)) {
        check_thread_result(checker, node_id, pos, runs_task);
        return;
    }
    report_function_value(checker, pos);
}

fn report_function_value(checker: &mut Checker, pos: Pos) {
    report_error(
        checker,
        pos,
        "E1193",
        "a thread function must be an arrow function written at the call or the name of a top-level function, so its captures can be checked",
    );
}

fn check_arrow_captures(checker: &mut Checker, node_id: NodeId, pos: Pos) {
    let body = checker.body;
    let Some(&closure) = checker.bodies[body].closure_index.get(&node_id) else {
        return;
    };
    let captures = checker.bodies[body].closures[closure].captures.clone();
    for index in captures {
        let local = &checker.bodies[body].locals[index];
        let local_name = local.name.clone();
        let local_type = local.local_type.clone();
        if !is_scope_type(checker, &local_type) {
            check_sendable(
                checker,
                pos,
                &local_type,
                &format!("capture {} of the thread function", quote_go(&local_name)),
            );
        }
    }
}

fn check_thread_result(checker: &mut Checker, node_id: NodeId, pos: Pos, runs_task: bool) {
    let Some(Type::TFunc(func)) = get_node_type(checker, node_id).cloned() else {
        return;
    };
    let crossing = if runs_task && let Type::TAsync(value) = &func.result {
        value.as_ref()
    } else {
        &func.result
    };
    if *crossing != Type::TVoid {
        check_sendable(checker, pos, crossing, "the result of the thread function");
    }
}

fn contains_scope(checker: &Checker, ty: &Type, seen: &mut Set<String>) -> bool {
    if !seen.insert(type_key(ty)) {
        return false;
    }
    match ty {
        Type::TFunc(func) => contains_scope(checker, &func.result, seen),
        Type::TArray(element) | Type::TBox(element) | Type::TAsync(element) => {
            contains_scope(checker, element, seen)
        }
        Type::TFixedArray(pair) => contains_scope(checker, &pair.0, seen),
        Type::TGenerator(gen_ty) => contains_scope(checker, &gen_ty.element, seen),
        Type::TAsyncGenerator(gen_ty) => contains_scope(checker, &gen_ty.element, seen),
        Type::TMap(pair) => {
            contains_scope(checker, &pair.0, seen) || contains_scope(checker, &pair.1, seen)
        }
        Type::TStruct(index) => {
            if is_scope_type(checker, ty) {
                return true;
            }
            checker.structs[*index]
                .fields
                .iter()
                .any(|field| contains_scope(checker, &field.ty, seen))
        }
        Type::TEnum(index) => checker.enums[*index].variants.iter().any(|variant| {
            variant
                .fields
                .iter()
                .any(|field| contains_scope(checker, &field.ty, seen))
        }),
        _ => false,
    }
}

const fn is_frame_type(ty: &Type) -> bool {
    matches!(
        ty,
        Type::TGenerator(_) | Type::TAsyncGenerator(_) | Type::TAsync(_)
    )
}

fn any_scope(checker: &Checker, types: &[Type]) -> bool {
    types
        .iter()
        .any(|ty| contains_scope(checker, ty, &mut Set::default()))
}

fn is_instance_body(checker: &Checker) -> bool {
    let body = checker.body;
    body >= 0 && body < checker.bodies.len() && !checker.bodies[body].type_arguments.is_empty()
}

fn holds_scope(checker: &Checker, ty: &Type) -> bool {
    if is_scope_type(checker, ty) {
        return false;
    }
    contains_scope(checker, ty, &mut Set::default())
}

pub(crate) fn check_scope_value(
    checker: &mut Checker,
    arena: &AstArena,
    expression: ExprId,
    ty: &Type,
) {
    if is_instance_body(checker) {
        return;
    }
    let mut parts: Vec<ExprId> = Vec::new();
    match &arena[expression] {
        Expr::ArrayLit { elements, .. } => parts.extend(elements.iter().copied()),
        Expr::StructLit { data, .. } => {
            for field in &data.fields {
                parts.push(field.value);
            }
            if let Some(spread_value) = data.spread {
                parts.push(spread_value);
            }
        }
        Expr::MapLit { data, .. } => {
            parts.extend(data.keys.iter().copied());
            parts.extend(data.values.iter().copied());
        }
        Expr::CallExpr { data, .. } => {
            for argument in &data.arguments {
                parts.push(argument.value);
            }
            if is_frame_type(ty) && check_frame_call(checker, arena, expression, &parts) {
                return;
            }
        }
        Expr::ArrowExpr { .. } => {}
        Expr::AsyncExpr { pos, body, .. } if matches!(&arena[*body], Expr::ArrowExpr { .. }) => {
            if let Type::TFunc(func) = ty
                && any_scope(checker, &func.parameters)
            {
                let text = type_string(checker, ty);
                report_scope_frame(checker, *pos, &text);
            }
            return;
        }
        _ => return,
    }
    if !holds_scope(checker, ty) {
        return;
    }
    for part in parts {
        if let Some(known_type) = get_node_type(checker, get_expression_id(arena, part))
            && holds_scope(checker, known_type)
        {
            return;
        }
    }
    let pos = get_expression_pos(arena, expression);
    let text = type_string(checker, ty);
    if let Type::TFunc(func) = ty {
        let mut seen = Set::default();
        if contains_scope(checker, &func.result, &mut seen) {
            report_scope_returned(checker, pos, &text);
        } else {
            report_scope_frame(checker, pos, &text);
        }
        return;
    }
    report_error(
        checker,
        pos,
        "E1191",
        &format!(
            "{text} holds a Scope; a Scope can be passed to a function, but not stored in a field, element, tuple or constructor"
        ),
    );
}

fn check_frame_call(
    checker: &mut Checker,
    arena: &AstArena,
    call: ExprId,
    arguments: &[ExprId],
) -> bool {
    if let BodyRef::Function(func_index) = get_ref(checker, get_expression_id(arena, call))
        && is_frame_function(checker, &checker.functions[*func_index].declaration)
    {
        return true;
    }
    let mut types = Vec::new();
    for &argument in arguments {
        if let Some(known_type) = get_node_type(checker, get_expression_id(arena, argument)) {
            if holds_scope(checker, known_type) {
                return true;
            }
            types.push(known_type.clone());
        }
    }
    if !any_scope(checker, &types) {
        return false;
    }
    let text = get_node_type(checker, get_expression_id(arena, call))
        .map_or_else(String::new, |known_type| type_string(checker, known_type));
    report_scope_frame(checker, get_expression_pos(arena, call), &text);
    true
}

fn is_frame_function(checker: &Checker, declaration: &FuncDecl) -> bool {
    if !declaration.generator && !declaration.is_async {
        return false;
    }
    let types: Vec<Type> = declaration
        .parameters
        .iter()
        .map(|parameter| checker.param_types[parameter.id].clone())
        .collect();
    any_scope(checker, &types)
}

pub(crate) fn check_scope_function(checker: &mut Checker, declaration: &FuncDecl, result: &Type) {
    let mut seen = Set::default();
    if contains_scope(checker, result, &mut seen) {
        let text = type_string(checker, result);
        report_scope_returned(checker, declaration.pos, &text);
        return;
    }
    if is_frame_function(checker, declaration) {
        let result_text = type_string(checker, result);
        report_scope_frame(checker, declaration.pos, &result_text);
    }
}

fn report_scope_frame(checker: &mut Checker, pos: Pos, text: &str) {
    report_error(
        checker,
        pos,
        "E1191",
        &format!(
            "a generator, coroutine, stream or task cannot hold a Scope ({text}): it can run after its Thread.scope returns"
        ),
    );
}

fn report_scope_returned(checker: &mut Checker, pos: Pos, text: &str) {
    report_error(
        checker,
        pos,
        "E1191",
        &format!(
            "a function cannot return a Scope ({text}): every thread of a Scope ends when its Thread.scope returns"
        ),
    );
}

pub(crate) fn check_scope_capture(
    checker: &mut Checker,
    pos: Pos,
    index: i32,
    first: usize,
    innermost: usize,
) {
    let body = checker.body;
    let local = &checker.bodies[body].locals[index];
    if is_instance_body(checker) || !is_scope_type(checker, &local.local_type) {
        return;
    }
    let local_name = local.name.clone();
    for level in first..=innermost {
        let closure = checker.bodies[body].arrows[level].closure;
        let info = &checker.bodies[body].closures[closure];
        if !info.stack || info.is_task {
            report_error(
                checker,
                pos,
                "E1191",
                &format!(
                    "an escaping closure or a task cannot capture Scope {}; pass the Scope to a function as a parameter, or open a new Thread.scope inside the closure",
                    quote_go(&local_name)
                ),
            );
            return;
        }
    }
}
