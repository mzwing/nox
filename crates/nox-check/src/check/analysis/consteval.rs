//! Compile-time evaluation of top-level constants that call `@const` functions
//! (`check/consteval.nra`)

use std::fmt::Write as _;
use std::sync::Arc;

use nox_project::textops::trim;
use nox_syntax::arena::{AstArena, ExprId, PatId, StmtId};
use nox_syntax::ast::{
    Arg, Block, Expr, FieldInit, LoopReference, MatchArm, NodeId, Param, Pattern, Pos, Stmt,
    TemplatePart,
};

use crate::check::analysis::constfunctions::{check_const_functions, is_const_function};
use crate::check::analysis::conststd::{
    StdOutcome, call_std_function, compare_scalars, f64_to_string, float_truncate, parse_int_bits,
    wrap_integer,
};
use crate::check::analysis::effects::EffectState;
use crate::check::analysis::{find_body_declared_local, read_body_ref, read_body_type};
use crate::check::check::{
    BodyRef, Checker, ConstValue, find_body, is_raw_parts, order_arguments, report_error_in,
};
use crate::check::paramdefaults::{
    fill_arguments, find_call_default_body, find_written_indexes, leaves_out_defaults,
};
use crate::collections::Map;
use crate::types::Type;

const STEP_LIMIT: i64 = 10_000_000;
const MEMORY_LIMIT: i64 = 67_108_864;
/// Maximum recursive call depth during `@const` evaluation
pub const DEPTH_LIMIT: i32 = 1000;
const NESTING_LIMIT: i32 = 5000;
const VALUE_DEPTH_LIMIT: i32 = 1000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Flow {
    Normal,
    Breaking,
    Continuing,
    Returning,
    TailCalling,
    Failing,
}

#[derive(Clone, Debug)]
enum PlaceStep {
    Element(usize),
    Field(usize),
    Key(ConstValue),
}

#[derive(Clone, Debug)]
struct Place {
    slot: i32,
    steps: Vec<PlaceStep>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ChainNote {
    file: String,
    pos: Pos,
    text: String,
}

struct ConstEvaluator {
    slots: Vec<ConstValue>,
    top: usize,
    base: usize,
    body: i32,
    function_index: i32,
    running_name: String,
    depth: i32,
    nesting: i32,
    steps: i64,
    memory: i64,
    failed: bool,
    code: String,
    message: String,
    failure_pos: Pos,
    failure_body: i32,
    chain: Vec<ChainNote>,
    return_value: ConstValue,
    flow_label: String,
    tail_arguments: Vec<ConstValue>,
    /// 1 while evaluating, 2 once stored in `const_results`
    const_states: Map<i32, u8>,
    const_results: Map<i32, ConstValue>,
}

impl ConstEvaluator {
    fn new() -> Self {
        Self {
            slots: Vec::new(),
            top: 0,
            base: 0,
            body: -1,
            function_index: -1,
            running_name: String::new(),
            depth: 0,
            nesting: 0,
            steps: 0,
            memory: 0,
            failed: false,
            code: String::new(),
            message: String::new(),
            failure_pos: Pos::default(),
            failure_body: -1,
            chain: Vec::new(),
            return_value: ConstValue::Unit,
            flow_label: String::new(),
            tail_arguments: Vec::new(),
            const_states: Map::default(),
            const_results: Map::default(),
        }
    }
}

/// Validates `@const` functions and evaluates top-level constants that call them
pub fn check_constants(checker: &mut Checker, effects: &EffectState) {
    if checker.errors.is_empty() {
        check_const_functions(checker, effects);
    }
    if checker.errors.is_empty() {
        evaluate_constants(checker);
    }
}

fn evaluate_constants(checker: &mut Checker) {
    let mut state = ConstEvaluator::new();
    let program_consts = checker.program_consts.clone();
    for const_index in program_consts {
        let body = find_body(checker, &format!("const|{const_index}"));
        if body < 0 {
            continue;
        }
        let value_id = checker.consts[const_index].declaration.value;
        let arena = Arc::clone(&checker.bodies[body].arena);
        if !calls_const_function(checker, &arena, body, value_id) {
            continue;
        }
        state.steps = 0;
        state.memory = 0;
        state.depth = 0;
        state.nesting = 0;
        state.failed = false;
        state.chain.clear();
        let value = read_constant(checker, &mut state, const_index);
        if !state.failed && measure_value_depth(&value) > VALUE_DEPTH_LIMIT {
            stop_evaluation(&mut state, arena[value_id].pos(), "E1056", "value");
            state.failure_body = -1;
        }
        if state.failed {
            report_failure(checker, &state, const_index);
            return;
        }
        checker.const_values.insert(const_index, value);
    }
}

fn calls_const_function(checker: &Checker, arena: &AstArena, body: i32, value: ExprId) -> bool {
    match &arena[value] {
        Expr::CallExpr { id, data, .. } => {
            if let BodyRef::Function(func_index) = *read_body_ref(checker, body, *id)
                && is_const_function(checker, func_index)
            {
                return true;
            }
            data.arguments
                .iter()
                .any(|argument| calls_const_function(checker, arena, body, argument.value))
        }
        Expr::StructLit { data, .. } => {
            if let Some(base) = data.spread
                && calls_const_function(checker, arena, body, base)
            {
                return true;
            }
            data.fields
                .iter()
                .any(|field| calls_const_function(checker, arena, body, field.value))
        }
        Expr::ArrayLit { elements, .. }
        | Expr::TemplateLit {
            parts: elements, ..
        } => any_calls_const_function(checker, arena, body, elements),
        Expr::MapLit { data, .. } => {
            any_calls_const_function(checker, arena, body, &data.keys)
                || any_calls_const_function(checker, arena, body, &data.values)
        }
        Expr::UnaryExpr { operand, .. }
        | Expr::AwaitExpr { operand, .. }
        | Expr::AsyncExpr { body: operand, .. } => {
            calls_const_function(checker, arena, body, *operand)
        }
        Expr::BinaryExpr { .. } => calls_const_function_in_chain(checker, arena, body, value),
        _ => false,
    }
}

fn calls_const_function_in_chain(
    checker: &Checker,
    arena: &AstArena,
    body: i32,
    value: ExprId,
) -> bool {
    let mut rights = Vec::new();
    let mut current = value;
    while let Expr::BinaryExpr { left, right, .. } = &arena[current] {
        rights.push(*right);
        current = *left;
    }
    if calls_const_function(checker, arena, body, current) {
        return true;
    }
    rights
        .into_iter()
        .rev()
        .any(|right| calls_const_function(checker, arena, body, right))
}

fn any_calls_const_function(
    checker: &Checker,
    arena: &AstArena,
    body: i32,
    values: &[ExprId],
) -> bool {
    values
        .iter()
        .any(|&value| calls_const_function(checker, arena, body, value))
}

fn find_file(checker: &Checker, body: i32) -> &str {
    if body < 0 {
        return "";
    }
    checker
        .scope_index
        .get(&checker.bodies[body].module)
        .map_or("", |&scope| checker.scopes[scope].file.as_str())
}

fn report_failure(checker: &mut Checker, state: &ConstEvaluator, const_index: i32) {
    let name = checker.consts[const_index].name.clone();
    let scope = checker.consts[const_index].scope;
    let value_id = checker.consts[const_index].declaration.value;
    let value_pos = checker.scopes[scope].arena[value_id].pos();
    let text = if state.code == "E1053" {
        format!(
            "constant {name} panicked while the compiler computed it: {}",
            state.message
        )
    } else if state.code == "E1054" {
        let hint = write_limit_hint(checker, const_index);
        format!("constant {name} needs more than {STEP_LIMIT} evaluation steps; {hint}")
    } else if state.code == "E1055" {
        let hint = write_limit_hint(checker, const_index);
        format!(
            "constant {name} needs more than 64 MiB of values ({}); {hint}",
            state.message
        )
    } else if state.code == "E1056" && state.message == "value" {
        format!(
            "constant {name} holds a value nested more than {VALUE_DEPTH_LIMIT} levels deep; the compiler writes a computed value only up to that depth"
        )
    } else if state.code == "E1056" && state.message == "nesting" {
        format!(
            "constant {name} nests calls, blocks and expressions more than {NESTING_LIMIT} deep; a self-call in tail position runs as a loop and does not count"
        )
    } else if state.code == "E1056" {
        format!(
            "constant {name} makes more than {DEPTH_LIMIT} nested calls; a self-call in tail position runs as a loop and does not count"
        )
    } else if state.code == "E1057" {
        format!(
            "constant {} is read by an @const function while it is computed, so it is defined in terms of itself",
            state.message
        )
    } else {
        format!(
            "constant {name} cannot be computed while compiling: {}",
            state.message
        )
    };
    let mut out = text;
    let mut index = state.chain.len();
    while index > 0 {
        let note = &state.chain[index - 1];
        let mut repeats = 1;
        while repeats < index && &state.chain[index - 1 - repeats] == note {
            repeats += 1;
        }
        let times = if repeats > 1 {
            format!(" ({repeats} times)")
        } else {
            String::new()
        };
        let _ = write!(
            out,
            "\n{}:{}:{}: note: {}{times}",
            note.file, note.pos.line, note.pos.column, note.text
        );
        index -= repeats;
    }
    if state.failure_body >= 0 && state.code != "E1057" {
        let file = find_file(checker, state.failure_body);
        let pos = state.failure_pos;
        let _ = write!(
            out,
            "\n{file}:{}:{}: note: the evaluation stops here",
            pos.line, pos.column
        );
    }
    let file = checker.scopes[scope].file.as_str().to_owned();
    report_error_in(checker, &file, value_pos, &state.code, &out);
}

fn write_limit_hint(checker: &Checker, const_index: i32) -> &'static str {
    let body = find_body(checker, &format!("const|{const_index}"));
    let const_info = &checker.consts[const_index];
    if body >= 0
        && let Expr::CallExpr { id, .. } =
            &checker.scopes[const_info.scope].arena[const_info.declaration.value]
        && let BodyRef::Function(func_index) = *read_body_ref(checker, body, *id)
    {
        let called = &checker.functions[func_index];
        if called.module == "std/regex" && called.name == "checked" {
            return "compile this pattern at run time with Regexes.compile";
        }
    }
    "compute a value this large at run time in a function, or generate a source file"
}

fn stop_evaluation(state: &mut ConstEvaluator, pos: Pos, code: &str, message: &str) {
    if state.failed {
        return;
    }
    state.failed = true;
    code.clone_into(&mut state.code);
    message.clone_into(&mut state.message);
    state.failure_pos = pos;
    state.failure_body = state.body;
}

fn count_step(state: &mut ConstEvaluator, pos: Pos) -> bool {
    if state.failed {
        return false;
    }
    state.steps += 1;
    if state.steps > STEP_LIMIT {
        stop_evaluation(state, pos, "E1054", "steps");
        return false;
    }
    true
}

fn charge(state: &mut ConstEvaluator, pos: Pos, bytes: i64, what: &str) -> bool {
    if state.failed {
        return false;
    }
    if bytes > MEMORY_LIMIT - state.memory {
        stop_evaluation(state, pos, "E1055", what);
        return false;
    }
    state.memory += bytes;
    true
}

fn count_text_bytes(length: usize) -> i64 {
    let len = i64::try_from(length).unwrap_or(i64::MAX);
    len.saturating_add(7) / 8 * 8
}

fn find_underlying<'a>(checker: &'a Checker, mut ty: &'a Type) -> &'a Type {
    while let Type::TDistinct(index) = ty {
        let Some(base) = &checker.distincts[*index].base else {
            break;
        };
        ty = base;
    }
    ty
}

fn find_variant(checker: &Checker, enum_type: &Type, name: &str) -> i32 {
    if let Type::TEnum(enum_index) = *find_underlying(checker, enum_type) {
        for variant in &checker.enums[enum_index].variants {
            if variant.name == name {
                return variant.index;
            }
        }
    }
    0
}

fn find_struct_field(checker: &Checker, struct_type: &Type, name: &str) -> Option<usize> {
    if let Type::TStruct(struct_index) = *find_underlying(checker, struct_type) {
        return checker.structs[struct_index]
            .fields
            .iter()
            .position(|field| field.name == name);
    }
    None
}

fn find_field_type<'a>(checker: &'a Checker, struct_type: &Type, index: usize) -> &'a Type {
    if let Type::TStruct(struct_index) = *find_underlying(checker, struct_type)
        && let Some(field) = checker.structs[struct_index].fields.get(index)
    {
        return &field.ty;
    }
    &Type::TVoid
}

fn find_variant_field_type<'a>(
    checker: &'a Checker,
    enum_type: &Type,
    variant: i32,
    index: usize,
) -> &'a Type {
    if let Type::TEnum(enum_index) = *find_underlying(checker, enum_type)
        && let Ok(variant_slot) = usize::try_from(variant)
        && let Some(variant_info) = checker.enums[enum_index].variants.get(variant_slot)
        && let Some(field) = variant_info.fields.get(index)
    {
        return &field.ty;
    }
    &Type::TVoid
}

fn find_element_type<'a>(checker: &'a Checker, array_type: &'a Type) -> &'a Type {
    match find_underlying(checker, array_type) {
        Type::TArray(element) => element,
        Type::TFixedArray(pair) => &pair.0,
        _ => &Type::TVoid,
    }
}

const fn read_integer(value: &ConstValue) -> i64 {
    match value {
        ConstValue::Integer(number) => *number,
        ConstValue::Character(character) => *character as i64,
        _ => 0,
    }
}

const fn read_float(value: &ConstValue) -> f64 {
    match value {
        ConstValue::Float(number) => *number,
        _ => 0.0,
    }
}

const fn read_bool(value: &ConstValue) -> bool {
    matches!(value, ConstValue::Boolean(true))
}

const fn read_character(value: &ConstValue) -> char {
    match value {
        ConstValue::Character(character) => *character,
        _ => '\0',
    }
}

fn read_text(value: &ConstValue) -> &str {
    match value {
        ConstValue::Text(text) => text,
        _ => "",
    }
}

fn read_elements(value: &ConstValue) -> &[ConstValue] {
    match value {
        ConstValue::Items(elements) => elements,
        _ => &[],
    }
}

fn read_parts(value: &ConstValue) -> &[ConstValue] {
    match value {
        ConstValue::Fields(values) | ConstValue::Variant(_, values) => values,
        _ => &[],
    }
}

const fn read_tag(value: &ConstValue) -> i32 {
    match value {
        ConstValue::Variant(tag, _) => *tag,
        _ => -1,
    }
}

fn slot_offset(base: usize, local_index: i32) -> Option<usize> {
    usize::try_from(local_index)
        .ok()
        .map(|offset| base + offset)
}

static UNIT_VALUE: ConstValue = ConstValue::Unit;

fn read_local_slot(slots: &[ConstValue], slot: usize) -> &ConstValue {
    slots.get(slot).unwrap_or(&UNIT_VALUE)
}

fn set_local_slot(slots: &mut [ConstValue], slot: usize, value: ConstValue) {
    if let Some(cell) = slots.get_mut(slot) {
        *cell = value;
    }
}

fn take_at(items: &mut [ConstValue], index: usize) -> ConstValue {
    items.get_mut(index).map_or(ConstValue::Unit, |slot| {
        std::mem::replace(slot, ConstValue::Unit)
    })
}

fn take_elements_at(items: &mut [ConstValue], index: usize) -> Vec<ConstValue> {
    if let ConstValue::Items(elements) = &mut take_at(items, index) {
        std::mem::take(Arc::make_mut(elements))
    } else {
        Vec::new()
    }
}

fn take_parts_at(items: &mut [ConstValue], index: usize) -> Vec<ConstValue> {
    if let ConstValue::Fields(values) = &mut take_at(items, index) {
        std::mem::take(Arc::make_mut(values))
    } else {
        Vec::new()
    }
}

struct MapParts {
    keys: Vec<ConstValue>,
    values: Vec<ConstValue>,
    positions: Map<String, usize>,
}

fn take_map_at(items: &mut [ConstValue], index: usize) -> MapParts {
    if let ConstValue::Entries {
        keys,
        values,
        positions,
    } = &mut take_at(items, index)
    {
        MapParts {
            keys: std::mem::take(Arc::make_mut(keys)),
            values: std::mem::take(Arc::make_mut(values)),
            positions: std::mem::take(Arc::make_mut(positions)),
        }
    } else {
        MapParts {
            keys: Vec::new(),
            values: Vec::new(),
            positions: Map::default(),
        }
    }
}

enum KeyWork<'a> {
    Write(&'a ConstValue),
    Piece(String),
}

fn push_key_list<'a>(
    stack: &mut Vec<KeyWork<'a>>,
    open: &str,
    values: &'a [ConstValue],
    close: &str,
) {
    stack.push(KeyWork::Piece(close.to_owned()));
    for (index, value) in values.iter().enumerate().rev() {
        stack.push(KeyWork::Write(value));
        if index > 0 {
            stack.push(KeyWork::Piece(",".to_owned()));
        }
    }
    stack.push(KeyWork::Piece(open.to_owned()));
}

/// Deterministic serialization used for compile-time map keys and scalar equality
#[must_use]
pub fn write_key_text(value: &ConstValue) -> String {
    let mut out = String::new();
    let mut stack = vec![KeyWork::Write(value)];
    while let Some(work) = stack.pop() {
        match work {
            KeyWork::Piece(text) => out.push_str(&text),
            KeyWork::Write(item) => match item {
                ConstValue::Items(elements) => push_key_list(&mut stack, "[", elements, "]"),
                ConstValue::Fields(values) => push_key_list(&mut stack, "{", values, "}"),
                ConstValue::Variant(tag, values) => {
                    push_key_list(&mut stack, &format!("{tag}("), values, ")");
                }
                ConstValue::Entries { keys, values, .. } => {
                    push_key_list(&mut stack, "|", values, ">");
                    push_key_list(&mut stack, "<", keys, "");
                }
                _ => out.push_str(&write_scalar_key_text(item)),
            },
        }
    }
    out
}

fn write_scalar_key_text(value: &ConstValue) -> String {
    match value {
        ConstValue::Integer(number) => format!("i{number}"),
        ConstValue::Float(number) => format!("f{}", f64_to_string(*number)),
        ConstValue::Boolean(flag) => if *flag { "t" } else { "n" }.to_owned(),
        ConstValue::Character(character) => format!("c{}", *character as u32),
        ConstValue::Text(text) => format!("s{}:{text}", text.len()),
        ConstValue::Span { start, end, step } => format!("r{start},{end},{step}"),
        ConstValue::Builder(parts) => format!("b{}", parts.concat()),
        _ => "u".to_owned(),
    }
}

fn push_equal_parts<'a>(
    stack: &mut Vec<(&'a ConstValue, &'a ConstValue)>,
    left: &'a [ConstValue],
    right: &'a [ConstValue],
) -> bool {
    if left.len() != right.len() {
        return false;
    }
    for (lhs, rhs) in left.iter().zip(right.iter()) {
        stack.push((lhs, rhs));
    }
    true
}

/// Structural equality across two `@const` values
#[must_use]
pub fn are_equal(left: &ConstValue, right: &ConstValue) -> bool {
    let mut stack = vec![(left, right)];
    while let Some((lhs, rhs)) = stack.pop() {
        if !compare_pair(&mut stack, lhs, rhs) {
            return false;
        }
    }
    true
}

#[expect(
    clippy::float_cmp,
    reason = "compile-time == compares IEEE 754 float values exact"
)]
fn compare_pair<'a>(
    stack: &mut Vec<(&'a ConstValue, &'a ConstValue)>,
    left: &'a ConstValue,
    right: &'a ConstValue,
) -> bool {
    match left {
        ConstValue::Float(number) => *number == read_float(right),
        ConstValue::Items(elements) => push_equal_parts(stack, elements, read_elements(right)),
        ConstValue::Fields(values) => push_equal_parts(stack, values, read_parts(right)),
        ConstValue::Variant(tag, values) => {
            *tag == read_tag(right) && push_equal_parts(stack, values, read_parts(right))
        }
        ConstValue::Entries { keys, values, .. } => push_equal_entries(stack, keys, values, right),
        _ => write_scalar_key_text(left) == write_scalar_key_text(right),
    }
}

fn push_equal_entries<'a>(
    stack: &mut Vec<(&'a ConstValue, &'a ConstValue)>,
    keys: &'a [ConstValue],
    values: &'a [ConstValue],
    right: &'a ConstValue,
) -> bool {
    let ConstValue::Entries {
        keys: other_keys,
        values: other_values,
        positions: other_positions,
    } = right
    else {
        return false;
    };
    if keys.len() != other_keys.len() {
        return false;
    }
    for (index, key) in keys.iter().enumerate() {
        let Some(&position) = other_positions.get(&write_key_text(key)) else {
            return false;
        };
        stack.push((&values[index], &other_values[position]));
    }
    true
}

fn measure_value_depth(value: &ConstValue) -> i32 {
    let mut stack = vec![(value, 1_i32)];
    let mut deepest = 0;
    while let Some((current, depth)) = stack.pop() {
        deepest = deepest.max(depth);
        let next_depth = depth + 1;
        match current {
            ConstValue::Items(parts)
            | ConstValue::Fields(parts)
            | ConstValue::Variant(_, parts) => {
                for part in parts.iter() {
                    stack.push((part, next_depth));
                }
            }
            ConstValue::Entries { keys, values, .. } => {
                for part in keys.iter().chain(values.iter()) {
                    stack.push((part, next_depth));
                }
            }
            _ => {}
        }
    }
    deepest
}

fn evaluate_distinct_call(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    node_id: NodeId,
    callee: ExprId,
    distinct_index: i32,
    arguments: &[Arg],
) -> ConstValue {
    let value = evaluate_expression(checker, arena, state, arguments[0].value);
    if !state.failed
        && let Expr::FieldExpr { name, .. } = &arena[callee]
        && name == "check"
        && checker.distincts[distinct_index].refined
    {
        let option_type = read_body_type(checker, state.body, node_id);
        let outcome = is_refinement_met(checker, distinct_index, &value).then_some(value);
        return make_option(checker, option_type, outcome);
    }
    value
}

fn is_refinement_met(checker: &Checker, distinct_index: i32, value: &ConstValue) -> bool {
    let info = &checker.distincts[distinct_index];
    let is_wide = info.base == Some(Type::TU64);
    for alternatives in &info.tests {
        let mut met = false;
        for alternative in alternatives {
            match value {
                ConstValue::Text(text) => met = met || text == &alternative.text,
                ConstValue::Integer(number) => {
                    met = met
                        || is_comparison_met(
                            *number,
                            &alternative.operator,
                            alternative.bound,
                            is_wide && *number < 0,
                        );
                }
                _ => {}
            }
        }
        if !met {
            return false;
        }
    }
    true
}

fn is_comparison_met(number: i64, operator: &str, bound: i64, is_above: bool) -> bool {
    if is_above {
        return matches!(operator, ">" | ">=" | "!=");
    }
    match operator {
        "==" => number == bound,
        "!=" => number != bound,
        "<" => number < bound,
        "<=" => number <= bound,
        ">" => number > bound,
        _ => number >= bound,
    }
}

fn make_variant(
    checker: &Checker,
    enum_type: &Type,
    name: &str,
    values: Vec<ConstValue>,
) -> ConstValue {
    ConstValue::Variant(find_variant(checker, enum_type, name), Arc::new(values))
}

fn make_option(checker: &Checker, option_type: &Type, found: Option<ConstValue>) -> ConstValue {
    found.map_or_else(
        || make_variant(checker, option_type, "None", Vec::new()),
        |value| make_variant(checker, option_type, "Some", vec![value]),
    )
}

#[expect(
    clippy::cast_possible_truncation,
    reason = "Narra F32 arithmetic rounds f64 intermediates down to IEEE 754 single precision"
)]
const fn round_float(ty: &Type, value: f64) -> f64 {
    if matches!(ty, Type::TF32) {
        (value as f32) as f64
    } else {
        value
    }
}

fn parse_integer_text(text: &str) -> i64 {
    let bytes = text.as_bytes();
    let (base, slice) = if bytes.len() >= 3
        && bytes[0] == b'0'
        && matches!(bytes[1], b'x' | b'X' | b'b' | b'B' | b'o' | b'O')
    {
        let base = match bytes[1] {
            b'x' | b'X' => 16,
            b'b' | b'B' => 2,
            _ => 8,
        };
        (base, &text[2..])
    } else if bytes.len() >= 2 && bytes[0] == b'0' {
        (8, &text[1..])
    } else {
        (10, text)
    };
    let joined = slice.replace('_', "");
    if joined.is_empty() {
        return 0;
    }
    if let Ok(raw) = parse_int_bits(&joined, base, 64, true, false) {
        return i64::from_ne_bytes(raw.to_ne_bytes());
    }
    let base_u64 = u64::from_ne_bytes(base.to_ne_bytes());
    let mut wrapped: u64 = 0;
    for byte in joined.bytes() {
        let digit = match byte {
            b'0'..=b'9' => Some(u64::from(byte - b'0')),
            b'a'..=b'f' => Some(u64::from(byte - b'a' + 10)),
            b'A'..=b'F' => Some(u64::from(byte - b'A' + 10)),
            _ => None,
        };
        if let Some(digit) = digit
            && digit < base_u64
        {
            wrapped = wrapped.wrapping_mul(base_u64).wrapping_add(digit);
        }
    }
    i64::from_ne_bytes(wrapped.to_ne_bytes())
}

fn parse_float_text(text: &str) -> Option<f64> {
    parse_short_float_text(text).or_else(|| parse_long_float_text(text))
}

fn parse_long_float_text(text: &str) -> Option<f64> {
    let cleaned = text.replace('_', "");
    let (mantissa_text, power) = match cleaned.find(['e', 'E']) {
        Some(marker_index) => {
            let written = cleaned[marker_index + 1..].replace('+', "");
            let parsed = parse_int_bits(&written, 10, 64, true, false)
                .ok()
                .map(|raw| i64::from_ne_bytes(raw.to_ne_bytes()))?;
            (&cleaned[..marker_index], parsed)
        }
        None => (cleaned.as_str(), 0),
    };
    let fraction_digits = mantissa_text.find('.').map_or(0_i64, |dot| {
        i64::try_from(mantissa_text.len() - dot - 1).unwrap_or(i64::MAX)
    });
    let mut digits = mantissa_text.replace('.', "");
    let trimmed = digits.trim_start_matches('0');
    if trimmed.len() != digits.len() {
        digits = trimmed.to_owned();
    }
    if digits.is_empty() {
        return Some(0.0);
    }
    let exp = power.checked_sub(fraction_digits)?;
    let value: f64 = format!("{digits}e{exp}").parse().ok()?;
    value.is_finite().then_some(value)
}

#[expect(
    clippy::cast_precision_loss,
    reason = "mantissa is bounded at <= 2^53 (9_007_199_254_740_992), exact in IEEE 754 f64"
)]
fn parse_short_float_text(text: &str) -> Option<f64> {
    let mut mantissa: i64 = 0;
    let mut digits = 0_i32;
    let mut exponent = 0_i64;
    let mut after_point = false;
    let bytes = text.as_bytes();
    let mut index = 0;
    while index < bytes.len() {
        let byte = bytes[index];
        if byte == b'_' {
            index += 1;
            continue;
        }
        if byte == b'.' {
            after_point = true;
            index += 1;
            continue;
        }
        if matches!(byte, b'e' | b'E') {
            break;
        }
        let digit = i64::from(byte.wrapping_sub(b'0'));
        if mantissa == 0 && digit == 0 {
            if after_point {
                exponent -= 1;
            }
            index += 1;
            continue;
        }
        if digits >= 18 {
            return None;
        }
        mantissa = mantissa * 10 + digit;
        digits += 1;
        if after_point {
            exponent -= 1;
        }
        index += 1;
    }
    if index < bytes.len() {
        let written = text[index + 1..].replace(['_', '+'], "");
        let raw = parse_int_bits(&written, 10, 64, true, false).ok()?;
        exponent = exponent.checked_add(i64::from_ne_bytes(raw.to_ne_bytes()))?;
    }
    if mantissa == 0 {
        return Some(0.0);
    }
    while mantissa % 10 == 0 {
        mantissa /= 10;
        exponent += 1;
    }
    while exponent > 22 && mantissa < 900_719_925_474_099 {
        mantissa *= 10;
        exponent -= 1;
    }
    if mantissa > 9_007_199_254_740_992 || !(-22..=22).contains(&exponent) {
        return None;
    }
    let mut power = 1.0_f64;
    for _ in 0..exponent.unsigned_abs() {
        power *= 10.0;
    }
    Some(if exponent < 0 {
        (mantissa as f64) / power
    } else {
        (mantissa as f64) * power
    })
}

fn is_exact_decimal(text: &str) -> bool {
    let mut mantissa: i64 = 0;
    let mut exponent: i64 = 0;
    let mut after_point = false;
    for (index, byte) in text.bytes().enumerate() {
        if matches!(byte, b'e' | b'E') {
            let written = text[index + 1..].replace(['_', '+'], "");
            let Ok(raw) = parse_int_bits(&written, 10, 64, true, false) else {
                return false;
            };
            exponent += i64::from_ne_bytes(raw.to_ne_bytes());
            break;
        }
        if byte == b'.' {
            after_point = true;
        } else if byte.is_ascii_digit() {
            if mantissa > 900_719_925_474_099 {
                return false;
            }
            mantissa = mantissa * 10 + i64::from(byte - b'0');
            if after_point {
                exponent -= 1;
            }
        }
    }
    while exponent > 0 {
        if mantissa > 900_719_925_474_099 {
            return false;
        }
        mantissa *= 10;
        exponent -= 1;
    }
    while exponent < 0 {
        if mantissa % 5 != 0 {
            return false;
        }
        mantissa /= 5;
        exponent += 1;
    }
    mantissa <= 9_007_199_254_740_992
}

#[expect(
    clippy::cast_possible_truncation,
    reason = "single-tie detection checks half-way points between adjacent f32 values"
)]
#[expect(
    clippy::float_cmp,
    reason = "single-tie detection checks exact IEEE 754 float equality"
)]
fn is_single_tie(value: f64) -> bool {
    let rounded = f64::from(value as f32);
    if rounded == value {
        return false;
    }
    let other = 2.0_f64.mul_add(value, -rounded);
    other != rounded && f64::from(other as f32) == other
}

fn read_constant(checker: &Checker, state: &mut ConstEvaluator, const_index: i32) -> ConstValue {
    if let Some(known) = state.const_results.get(&const_index) {
        return known.clone();
    }
    if state.const_states.contains_key(&const_index) {
        stop_evaluation(
            state,
            Pos::default(),
            "E1057",
            &checker.consts[const_index].name,
        );
        return ConstValue::Unit;
    }
    let body = find_body(checker, &format!("const|{const_index}"));
    if body < 0 {
        stop_evaluation(
            state,
            Pos::default(),
            "E1052",
            "a constant without a checked value",
        );
        return ConstValue::Unit;
    }
    state.const_states.insert(const_index, 1);
    let saved_body = state.body;
    let saved_base = state.base;
    let saved_function = state.function_index;
    let saved_name = std::mem::replace(
        &mut state.running_name,
        checker.consts[const_index].name.as_str().to_owned(),
    );
    state.body = body;
    state.base = state.top;
    state.function_index = -1;
    let decl_value = checker.consts[const_index].declaration.value;
    let arena = Arc::clone(&checker.bodies[body].arena);
    let value = evaluate_expression(checker, &arena, state, decl_value);
    state.body = saved_body;
    state.base = saved_base;
    state.function_index = saved_function;
    state.running_name = saved_name;
    if state.failed {
        return ConstValue::Unit;
    }
    state.const_results.insert(const_index, value.clone());
    value
}

fn evaluate_expression(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    expression: ExprId,
) -> ConstValue {
    let pos = arena[expression].pos();
    if !count_step(state, pos) || !enter_nesting(state, pos) {
        return ConstValue::Unit;
    }
    let value = stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
        evaluate_expression_kind(checker, arena, state, expression)
    });
    state.nesting -= 1;
    value
}

fn evaluate_expression_kind(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    expression: ExprId,
) -> ConstValue {
    match &arena[expression] {
        Expr::IntLit { id, text, .. } => ConstValue::Integer(wrap_integer(
            read_body_type(checker, state.body, *id),
            parse_integer_text(text),
        )),
        Expr::FloatLit { id, pos, text } => evaluate_float_literal(checker, state, *id, *pos, text),
        Expr::StringLit { value, .. } => ConstValue::Text(value.as_str().to_owned()),
        Expr::CharLit { value, .. } => ConstValue::Character(value.chars().next().unwrap_or('\0')),
        Expr::BoolLit { value, .. } => ConstValue::Boolean(*value),
        Expr::TemplateLit { pos, parts, .. } => {
            evaluate_template(checker, arena, state, *pos, parts)
        }
        Expr::TemplateParts { id, pos, parts } => {
            evaluate_template_parts(checker, state, *id, *pos, parts)
        }
        Expr::Ident { id, pos, name } => evaluate_name(checker, state, *id, *pos, name),
        Expr::FieldExpr {
            id,
            pos,
            target,
            name,
        } => evaluate_field(checker, arena, state, *id, *pos, *target, name),
        Expr::IsExpr {
            subject, pattern, ..
        } => evaluate_is(checker, arena, state, *subject, *pattern),
        Expr::IndexExpr {
            id,
            pos,
            target,
            index,
        } => evaluate_index(checker, arena, state, *id, *pos, *target, *index),
        Expr::MapLit { pos, data, .. } => {
            evaluate_map_literal(checker, arena, state, *pos, &data.keys, &data.values)
        }
        Expr::CallExpr { id, pos, data, .. } => evaluate_call(
            checker,
            arena,
            state,
            *id,
            *pos,
            data.callee,
            &data.arguments,
        ),
        Expr::UnaryExpr {
            id,
            pos,
            operator,
            operand,
        } => evaluate_unary(checker, arena, state, *id, *pos, operator, *operand),
        Expr::BinaryExpr {
            pos,
            operator,
            left,
            right,
            ..
        } => evaluate_binary(checker, arena, state, *pos, operator, *left, *right),
        Expr::StructLit { id, pos, data, .. } => {
            evaluate_struct_literal(checker, arena, state, *id, *pos, &data.fields, data.spread)
        }
        Expr::ArrayLit {
            pos,
            elements,
            is_tuple,
            ..
        } => evaluate_array_literal(checker, arena, state, *pos, elements, *is_tuple),
        Expr::MatchExpr { pos, data, .. } => {
            evaluate_match_value(checker, arena, state, *pos, data.subject, &data.arms)
        }
        Expr::BlockExpr { pos, block, .. } => {
            evaluate_block_value(checker, arena, state, *pos, block)
        }
        Expr::ArrowExpr { pos, .. } => report_unsupported(state, *pos, "an arrow function"),
        Expr::AwaitExpr { pos, .. } => report_unsupported(state, *pos, "await"),
        Expr::AsyncExpr { pos, .. } => report_unsupported(state, *pos, "an async task"),
    }
}

fn evaluate_held(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    expression: ExprId,
) -> ConstValue {
    let value = evaluate_expression(checker, arena, state, expression);
    let is_place_read = matches!(
        arena[expression],
        Expr::Ident { .. } | Expr::FieldExpr { .. } | Expr::IndexExpr { .. }
    );
    if is_place_read && !state.failed {
        let _charged = charge(
            state,
            arena[expression].pos(),
            measure_copy(&value),
            "a shared value",
        );
    }
    value
}

fn measure_copy(value: &ConstValue) -> i64 {
    let len = |items: usize| i64::try_from(items).unwrap_or(i64::MAX);
    match value {
        ConstValue::Items(elements) => 16 + 8 * len(elements.len()),
        ConstValue::Builder(parts) => 16 + 8 * len(parts.len()),
        ConstValue::Entries { keys, .. } => 16 + 16 * len(keys.len()),
        ConstValue::Fields(values) => 8 * len(values.len()),
        ConstValue::Variant(_, values) => {
            if values.is_empty() {
                0
            } else {
                16 + 8 * len(values.len())
            }
        }
        _ => 0,
    }
}

fn report_unsupported(state: &mut ConstEvaluator, pos: Pos, what: &str) -> ConstValue {
    stop_evaluation(state, pos, "E1052", &format!("it uses {what}"));
    ConstValue::Unit
}

fn evaluate_float_literal(
    checker: &Checker,
    state: &mut ConstEvaluator,
    node_id: NodeId,
    pos: Pos,
    text: &str,
) -> ConstValue {
    let Some(value) = parse_float_text(text) else {
        return report_unsupported(
            state,
            pos,
            &format!(
                "the float literal {text}, which has more digits or a larger exponent than the compiler reads exactly"
            ),
        );
    };
    let ty = read_body_type(checker, state.body, node_id);
    if *ty == Type::TF32 && is_single_tie(value) && !is_exact_decimal(text) {
        return report_unsupported(
            state,
            pos,
            &format!(
                "the f32 literal {text}, which the compiler cannot round to f32 the way C reads it"
            ),
        );
    }
    ConstValue::Float(round_float(ty, value))
}

fn evaluate_template(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    pos: Pos,
    parts: &[ExprId],
) -> ConstValue {
    let mut texts = Vec::with_capacity(parts.len());
    let mut length = 0_usize;
    for &part in parts {
        let value = evaluate_expression(checker, arena, state, part);
        if state.failed {
            return ConstValue::Unit;
        }
        let text = read_text(&value);
        length = length.saturating_add(text.len());
        texts.push(text.to_owned());
    }
    if !charge(state, pos, count_text_bytes(length), "a template string") {
        return ConstValue::Unit;
    }
    ConstValue::Text(texts.concat())
}

fn evaluate_template_parts(
    checker: &Checker,
    state: &mut ConstEvaluator,
    node_id: NodeId,
    pos: Pos,
    parts: &[TemplatePart],
) -> ConstValue {
    let bytes = 16 + 8 * i64::try_from(parts.len()).unwrap_or(i64::MAX);
    if !charge(state, pos, bytes, "an array literal") {
        return ConstValue::Unit;
    }
    let is_raw = is_raw_parts(checker, read_body_type(checker, state.body, node_id));
    let mut values = Vec::with_capacity(parts.len());
    for part in parts {
        let text = if is_raw {
            part.raw.as_str()
        } else {
            part.decoded.as_deref().unwrap_or(part.raw.as_str())
        };
        values.push(ConstValue::Text(text.to_owned()));
    }
    ConstValue::Items(Arc::new(values))
}

fn evaluate_name(
    checker: &Checker,
    state: &mut ConstEvaluator,
    node_id: NodeId,
    pos: Pos,
    name: &str,
) -> ConstValue {
    match *read_body_ref(checker, state.body, node_id) {
        BodyRef::Local(index) => slot_offset(state.base, index).map_or(ConstValue::Unit, |slot| {
            read_local_slot(&state.slots, slot).clone()
        }),
        BodyRef::Const(const_index) => read_constant(checker, state, const_index),
        BodyRef::Constructor(_, variant) => ConstValue::Variant(variant, Arc::new(Vec::new())),
        BodyRef::ConstantParameter(value, false) => ConstValue::Integer(value),
        _ => report_unsupported(state, pos, &format!("{name} as a value")),
    }
}

fn evaluate_field(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    node_id: NodeId,
    pos: Pos,
    target: ExprId,
    name: &str,
) -> ConstValue {
    match *read_body_ref(checker, state.body, node_id) {
        BodyRef::Const(const_index) => return read_constant(checker, state, const_index),
        BodyRef::Constructor(_, variant) => {
            return ConstValue::Variant(variant, Arc::new(Vec::new()));
        }
        BodyRef::Narrow(enum_index, variant_index) => {
            let value = evaluate_expression(checker, arena, state, target);
            if state.failed {
                return ConstValue::Unit;
            }
            if let Ok(variant_slot) = usize::try_from(variant_index)
                && let Some(variant) = checker.enums[enum_index].variants.get(variant_slot)
                && let Some(field_index) =
                    variant.fields.iter().position(|field| field.name == name)
            {
                return read_parts(&value)
                    .get(field_index)
                    .cloned()
                    .unwrap_or(ConstValue::Unit);
            }
            return report_unsupported(state, pos, &format!("the field {name}"));
        }
        _ => {}
    }
    let target_type = read_body_type(checker, state.body, arena[target].id());
    let Some(field_index) = find_struct_field(checker, target_type, name) else {
        return report_unsupported(state, pos, &format!("the field {name}"));
    };
    let value = evaluate_expression(checker, arena, state, target);
    if state.failed {
        return ConstValue::Unit;
    }
    read_parts(&value)
        .get(field_index)
        .cloned()
        .unwrap_or(ConstValue::Unit)
}

fn evaluate_is(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    subject: ExprId,
    pattern: PatId,
) -> ConstValue {
    let subject_type = read_body_type(checker, state.body, arena[subject].id());
    let value = evaluate_expression(checker, arena, state, subject);
    if state.failed {
        return ConstValue::Unit;
    }
    ConstValue::Boolean(match_pattern(
        checker,
        arena,
        state,
        pattern,
        &value,
        subject_type,
    ))
}

fn evaluate_index(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    node_id: NodeId,
    pos: Pos,
    target: ExprId,
    index: ExprId,
) -> ConstValue {
    let target_type = find_underlying(
        checker,
        read_body_type(checker, state.body, arena[target].id()),
    );
    let value = evaluate_expression(checker, arena, state, target);
    if state.failed {
        return ConstValue::Unit;
    }
    let key = evaluate_expression(checker, arena, state, index);
    if state.failed {
        return ConstValue::Unit;
    }
    if matches!(target_type, Type::TMap(_)) {
        let result_type = read_body_type(checker, state.body, node_id);
        if let ConstValue::Entries {
            values, positions, ..
        } = &value
            && let Some(&position) = positions.get(&write_key_text(&key))
        {
            return make_option(checker, result_type, Some(values[position].clone()));
        }
        return make_option(checker, result_type, None);
    }
    if matches!(target_type, Type::TStruct(_)) {
        return usize::try_from(read_integer(&key))
            .ok()
            .and_then(|slot| read_parts(&value).get(slot))
            .cloned()
            .unwrap_or(ConstValue::Unit);
    }
    let elements = read_elements(&value);
    let position = read_integer(&key);
    let Ok(slot) = usize::try_from(position) else {
        stop_evaluation(
            state,
            pos,
            "E1053",
            &format!(
                "index {position} out of range for length {}",
                elements.len()
            ),
        );
        return ConstValue::Unit;
    };
    let Some(element) = elements.get(slot) else {
        stop_evaluation(
            state,
            pos,
            "E1053",
            &format!(
                "index {position} out of range for length {}",
                elements.len()
            ),
        );
        return ConstValue::Unit;
    };
    element.clone()
}

fn evaluate_map_literal(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    pos: Pos,
    keys: &[ExprId],
    values: &[ExprId],
) -> ConstValue {
    let bytes = 16 + 16 * i64::try_from(keys.len()).unwrap_or(i64::MAX);
    if !charge(state, pos, bytes, "a map literal") {
        return ConstValue::Unit;
    }
    let mut parts = MapParts {
        keys: Vec::new(),
        values: Vec::new(),
        positions: Map::default(),
    };
    for (&key_expr, &value_expr) in keys.iter().zip(values.iter()) {
        let key = evaluate_held(checker, arena, state, key_expr);
        if state.failed {
            return ConstValue::Unit;
        }
        let value = evaluate_held(checker, arena, state, value_expr);
        if state.failed {
            return ConstValue::Unit;
        }
        set_map_entry(&mut parts, key, value);
    }
    ConstValue::Entries {
        keys: Arc::new(parts.keys),
        values: Arc::new(parts.values),
        positions: Arc::new(parts.positions),
    }
}

fn set_map_entry(parts: &mut MapParts, key: ConstValue, value: ConstValue) {
    let key_text = write_key_text(&key);
    if let Some(&position) = parts.positions.get(&key_text) {
        parts.values[position] = value;
        return;
    }
    parts.positions.insert(key_text, parts.keys.len());
    parts.keys.push(key);
    parts.values.push(value);
}

fn remove_map_entry(parts: MapParts, key: &ConstValue) -> MapParts {
    let target = write_key_text(key);
    let mut rebuilt = MapParts {
        keys: Vec::with_capacity(parts.keys.len()),
        values: Vec::with_capacity(parts.values.len()),
        positions: Map::default(),
    };
    for (entry_key, entry_value) in parts.keys.into_iter().zip(parts.values) {
        if write_key_text(&entry_key) != target {
            set_map_entry(&mut rebuilt, entry_key, entry_value);
        }
    }
    rebuilt
}

fn evaluate_unary(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    node_id: NodeId,
    pos: Pos,
    operator: &str,
    operand: ExprId,
) -> ConstValue {
    let operand_type = read_body_type(checker, state.body, node_id);
    let value = evaluate_expression(checker, arena, state, operand);
    if state.failed {
        return ConstValue::Unit;
    }
    if operator == "!" {
        return ConstValue::Boolean(!read_bool(&value));
    }
    if let ConstValue::Float(number) = value
        && operator == "-"
    {
        return ConstValue::Float(-number);
    }
    let number = read_integer(&value);
    if operator == "-" {
        return ConstValue::Integer(wrap_integer(operand_type, number.wrapping_neg()));
    }
    if operator == "~" {
        return ConstValue::Integer(wrap_integer(operand_type, !number));
    }
    report_unsupported(state, pos, &format!("the operator {operator}"))
}

fn evaluate_binary(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    pos: Pos,
    operator: &str,
    left: ExprId,
    right: ExprId,
) -> ConstValue {
    if operator == "&&" || operator == "||" {
        let first = evaluate_expression(checker, arena, state, left);
        if state.failed {
            return ConstValue::Unit;
        }
        if read_bool(&first) == (operator == "||") {
            return first;
        }
        return evaluate_expression(checker, arena, state, right);
    }
    let operand_type = find_underlying(
        checker,
        read_body_type(checker, state.body, arena[left].id()),
    );
    let left_value = evaluate_expression(checker, arena, state, left);
    if state.failed {
        return ConstValue::Unit;
    }
    let right_value = evaluate_expression(checker, arena, state, right);
    if state.failed {
        return ConstValue::Unit;
    }
    if operator == "==" {
        return ConstValue::Boolean(are_equal(&left_value, &right_value));
    }
    if operator == "!=" {
        return ConstValue::Boolean(!are_equal(&left_value, &right_value));
    }
    match &left_value {
        ConstValue::Integer(number) => compute_integer(
            state,
            pos,
            operator,
            operand_type,
            *number,
            read_integer(&right_value),
        ),
        ConstValue::Float(number) => {
            compute_float(operator, operand_type, *number, read_float(&right_value))
        }
        ConstValue::Text(text) => ConstValue::Boolean(compare_ordered(
            operator,
            text.as_str(),
            read_text(&right_value),
        )),
        ConstValue::Character(character) => ConstValue::Boolean(compare_ordered(
            operator,
            &(*character as u32),
            &(read_character(&right_value) as u32),
        )),
        _ => report_unsupported(state, pos, &format!("the operator {operator} on this type")),
    }
}

fn compare_ordered<T: PartialOrd + ?Sized>(operator: &str, left: &T, right: &T) -> bool {
    match operator {
        "<" => left < right,
        "<=" => left <= right,
        ">" => left > right,
        _ => left >= right,
    }
}

fn compute_integer(
    state: &mut ConstEvaluator,
    pos: Pos,
    operator: &str,
    ty: &Type,
    left: i64,
    right: i64,
) -> ConstValue {
    let is_comparison = matches!(operator, "<" | "<=" | ">" | ">=");
    if *ty == Type::TU64 {
        let lhs = u64::from_ne_bytes(left.to_ne_bytes());
        let rhs = u64::from_ne_bytes(right.to_ne_bytes());
        if is_comparison {
            return ConstValue::Boolean(compare_ordered(operator, &lhs, &rhs));
        }
        if matches!(operator, "/" | "%" | ">>") {
            if right == 0 && operator != ">>" {
                stop_evaluation(state, pos, "E1053", "division by zero");
                return ConstValue::Unit;
            }
            return ConstValue::Integer(compute_unsigned(operator, lhs, rhs));
        }
    }
    if is_comparison {
        return ConstValue::Boolean(compare_ordered(operator, &left, &right));
    }
    let result = match operator {
        "+" => left.wrapping_add(right),
        "-" => left.wrapping_sub(right),
        "*" => left.wrapping_mul(right),
        "/" | "%" => {
            if right == 0 {
                stop_evaluation(state, pos, "E1053", "division by zero");
                return ConstValue::Unit;
            }
            if operator == "/" {
                left.wrapping_div(right)
            } else {
                left.wrapping_rem(right)
            }
        }
        "&" => left & right,
        "|" => left | right,
        "^" => left ^ right,
        "<<" | ">>" => {
            let Ok(shift) = u32::try_from(right) else {
                stop_evaluation(state, pos, "E1053", &format!("shift by {right}"));
                return ConstValue::Unit;
            };
            if shift > 63 {
                stop_evaluation(state, pos, "E1053", &format!("shift by {right}"));
                return ConstValue::Unit;
            }
            if operator == "<<" {
                left.wrapping_shl(shift)
            } else {
                left.wrapping_shr(shift)
            }
        }
        _ => {
            stop_evaluation(state, pos, "E1052", &format!("the operator {operator}"));
            return ConstValue::Unit;
        }
    };
    ConstValue::Integer(wrap_integer(ty, result))
}

fn compute_unsigned(operator: &str, left: u64, right: u64) -> i64 {
    let raw = if operator == ">>" {
        u32::try_from(right)
            .ok()
            .filter(|&shift| shift <= 63)
            .map_or(0, |shift| left >> shift)
    } else if operator == "/" {
        left.checked_div(right).unwrap_or(0)
    } else {
        left.checked_rem(right).unwrap_or(0)
    };
    i64::from_ne_bytes(raw.to_ne_bytes())
}

fn compute_float(operator: &str, ty: &Type, left: f64, right: f64) -> ConstValue {
    match operator {
        "+" => ConstValue::Float(round_float(ty, left + right)),
        "-" => ConstValue::Float(round_float(ty, left - right)),
        "*" => ConstValue::Float(round_float(ty, left * right)),
        "/" => ConstValue::Float(round_float(ty, left / right)),
        "%" => ConstValue::Float(round_float(ty, left % right)),
        _ => ConstValue::Boolean(compare_ordered(operator, &left, &right)),
    }
}

fn evaluate_struct_literal(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    node_id: NodeId,
    pos: Pos,
    fields: &[FieldInit],
    spread: Option<ExprId>,
) -> ConstValue {
    let struct_type = find_underlying(checker, read_body_type(checker, state.body, node_id));
    let Type::TStruct(struct_index) = *struct_type else {
        return report_unsupported(state, pos, "this struct literal");
    };
    let declared = &checker.structs[struct_index].fields;
    let bytes = 8 * i64::try_from(declared.len()).unwrap_or(i64::MAX);
    if !charge(state, pos, bytes, "a struct") {
        return ConstValue::Unit;
    }
    let mut values = vec![ConstValue::Unit; declared.len()];
    let mut given = vec![false; declared.len()];
    if let Some(base) = spread {
        let base_value = evaluate_expression(checker, arena, state, base);
        if state.failed {
            return ConstValue::Unit;
        }
        values = read_parts(&base_value).to_vec();
        given.fill(true);
    }
    for field in fields {
        let field_index = find_struct_field(checker, struct_type, &field.name);
        let value = evaluate_held(checker, arena, state, field.value);
        let Some(field_index) = field_index else {
            return ConstValue::Unit;
        };
        if state.failed {
            return ConstValue::Unit;
        }
        if field_index < values.len() {
            values[field_index] = value;
            given[field_index] = true;
        }
    }
    for (index, field) in declared.iter().enumerate() {
        if given[index] {
            continue;
        }
        if let Some((default_arena, default_value)) = field.default.clone() {
            let value = evaluate_default(
                checker,
                &default_arena,
                state,
                struct_index,
                &field.name,
                default_value,
            );
            if state.failed {
                return ConstValue::Unit;
            }
            values[index] = value;
        }
    }
    ConstValue::Fields(Arc::new(values))
}

fn evaluate_default(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    struct_index: i32,
    field: &str,
    default_value: ExprId,
) -> ConstValue {
    let info = &checker.structs[struct_index];
    let qualified = if info.module.is_empty() {
        info.name.as_str().to_owned()
    } else {
        format!("{}.{}", info.module, info.name)
    };
    let body = find_body(checker, &format!("default|{qualified}|{field}"));
    if body < 0 {
        return report_unsupported(
            state,
            arena[default_value].pos(),
            &format!("the default of field {field}"),
        );
    }
    let saved_body = state.body;
    state.body = body;
    let value = evaluate_expression(checker, arena, state, default_value);
    state.body = saved_body;
    value
}

fn evaluate_array_literal(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    pos: Pos,
    elements: &[ExprId],
    is_tuple: bool,
) -> ConstValue {
    let bytes = 16 + 8 * i64::try_from(elements.len()).unwrap_or(i64::MAX);
    if !charge(state, pos, bytes, "an array literal") {
        return ConstValue::Unit;
    }
    let mut values = Vec::with_capacity(elements.len());
    for &element in elements {
        let value = evaluate_held(checker, arena, state, element);
        if state.failed {
            return ConstValue::Unit;
        }
        values.push(value);
    }
    if is_tuple {
        ConstValue::Fields(Arc::new(values))
    } else {
        ConstValue::Items(Arc::new(values))
    }
}

fn evaluate_block_value(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    pos: Pos,
    block: &Block,
) -> ConstValue {
    let flow = execute_block(checker, arena, state, block);
    if flow == Flow::Returning {
        return std::mem::replace(&mut state.return_value, ConstValue::Unit);
    }
    if !state.failed {
        stop_evaluation(
            state,
            pos,
            "E1052",
            "a block expression that ends without a value",
        );
    }
    ConstValue::Unit
}

fn evaluate_match_value(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    pos: Pos,
    subject: ExprId,
    arms: &[MatchArm],
) -> ConstValue {
    let Some(arm) = choose_arm(checker, arena, state, pos, subject, arms) else {
        return ConstValue::Unit;
    };
    if let Some(value) = arms[arm].body {
        return evaluate_expression(checker, arena, state, value);
    }
    if let Some(block) = &arms[arm].block {
        return evaluate_block_value(checker, arena, state, arms[arm].pos, block);
    }
    ConstValue::Unit
}

fn choose_arm(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    pos: Pos,
    subject: ExprId,
    arms: &[MatchArm],
) -> Option<usize> {
    let subject_type = read_body_type(checker, state.body, arena[subject].id());
    let value = evaluate_expression(checker, arena, state, subject);
    if state.failed {
        return None;
    }
    for (index, arm) in arms.iter().enumerate() {
        let alternatives = match &arena[arm.pattern] {
            Pattern::PatOr { alternatives, .. } => alternatives.as_ref(),
            _ => std::slice::from_ref(&arm.pattern),
        };
        for &alternative in alternatives {
            if !match_pattern(checker, arena, state, alternative, &value, subject_type) {
                continue;
            }
            if let Some(guard) = arm.guard {
                let passed = evaluate_expression(checker, arena, state, guard);
                if state.failed {
                    return None;
                }
                if !read_bool(&passed) {
                    continue;
                }
            }
            return Some(index);
        }
    }
    stop_evaluation(state, pos, "E1053", "no arm of the match fits the value");
    None
}

fn bind_local(checker: &Checker, state: &mut ConstEvaluator, node_id: NodeId, value: ConstValue) {
    let local_index = find_body_declared_local(checker, state.body, node_id);
    if let Some(slot) = slot_offset(state.base, local_index) {
        set_local_slot(&mut state.slots, slot, value);
    }
}

fn match_pattern(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    pattern: PatId,
    value: &ConstValue,
    ty: &Type,
) -> bool {
    match &arena[pattern] {
        Pattern::PatWildcard { .. } | Pattern::PatCompare { .. } => true,
        Pattern::PatName { id, .. } => {
            if let BodyRef::Constructor(_, variant) = *read_body_ref(checker, state.body, *id) {
                return read_tag(value) == variant;
            }
            bind_local(checker, state, *id, value.clone());
            true
        }
        Pattern::PatCtor { id, data, .. } => {
            match_constructor(checker, arena, state, *id, &data.arguments, value, ty)
        }
        Pattern::PatStruct { fields, .. } => {
            let parts = read_parts(value);
            for field in fields {
                let Some(field_index) = find_struct_field(checker, ty, &field.name) else {
                    return false;
                };
                let field_type = find_field_type(checker, ty, field_index);
                let Some(part) = parts.get(field_index) else {
                    return false;
                };
                if !match_pattern(checker, arena, state, field.pattern, part, field_type) {
                    return false;
                }
            }
            true
        }
        Pattern::PatTuple { arguments, .. } => {
            let parts = read_parts(value);
            for (index, &argument) in arguments.iter().enumerate() {
                let field_type = find_field_type(checker, ty, index);
                let Some(part) = parts.get(index) else {
                    return false;
                };
                if !match_pattern(checker, arena, state, argument, part, field_type) {
                    return false;
                }
            }
            true
        }
        Pattern::PatArray { elements, rest, .. } => {
            match_array(checker, arena, state, elements, *rest, value, ty)
        }
        Pattern::PatLit { literal, .. } => {
            let expected = evaluate_expression(checker, arena, state, *literal);
            are_equal(value, &expected)
        }
        Pattern::PatOr { alternatives, .. } => alternatives
            .iter()
            .any(|&alternative| match_pattern(checker, arena, state, alternative, value, ty)),
    }
}

fn match_constructor(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    node_id: NodeId,
    arguments: &[PatId],
    value: &ConstValue,
    ty: &Type,
) -> bool {
    let BodyRef::Constructor(_, variant) = *read_body_ref(checker, state.body, node_id) else {
        return false;
    };
    if read_tag(value) != variant {
        return false;
    }
    let parts = read_parts(value);
    for (index, &argument) in arguments.iter().enumerate() {
        let field_type = find_variant_field_type(checker, ty, variant, index);
        let Some(part) = parts.get(index) else {
            return false;
        };
        if !match_pattern(checker, arena, state, argument, part, field_type) {
            return false;
        }
    }
    true
}

fn match_array(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    elements: &[PatId],
    rest: Option<PatId>,
    value: &ConstValue,
    ty: &Type,
) -> bool {
    let items = read_elements(value);
    let count = elements.len();
    if rest.is_none() && items.len() != count {
        return false;
    }
    if items.len() < count {
        return false;
    }
    let element_type = find_element_type(checker, ty);
    for (index, &pattern) in elements.iter().enumerate() {
        if !match_pattern(checker, arena, state, pattern, &items[index], element_type) {
            return false;
        }
    }
    if let Some(rest_pat) = rest
        && let Pattern::PatName { id, .. } = &arena[rest_pat]
    {
        bind_local(
            checker,
            state,
            *id,
            ConstValue::Items(Arc::new(items[count..].to_vec())),
        );
    }
    true
}

fn resolve_place(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    expression: ExprId,
) -> Place {
    match &arena[expression] {
        Expr::Ident { id, pos, .. } => {
            if let BodyRef::Local(index) = *read_body_ref(checker, state.body, *id)
                && let Some(slot_index) = slot_offset(state.base, index)
                && let Ok(slot) = i32::try_from(slot_index)
            {
                return Place {
                    slot,
                    steps: Vec::new(),
                };
            }
            stop_evaluation(
                state,
                *pos,
                "E1052",
                "a write to something that is not a local",
            );
        }
        Expr::FieldExpr {
            pos, target, name, ..
        } => {
            let target_type = read_body_type(checker, state.body, arena[*target].id());
            let mut place = resolve_place(checker, arena, state, *target);
            if let Some(field_index) = find_struct_field(checker, target_type, name) {
                place.steps.push(PlaceStep::Field(field_index));
            } else {
                stop_evaluation(
                    state,
                    *pos,
                    "E1052",
                    &format!("a write to the field {name}"),
                );
            }
            return place;
        }
        Expr::IndexExpr {
            pos, target, index, ..
        } => {
            let target_type = find_underlying(
                checker,
                read_body_type(checker, state.body, arena[*target].id()),
            );
            let mut place = resolve_place(checker, arena, state, *target);
            let key = evaluate_expression(checker, arena, state, *index);
            if state.failed {
                return place;
            }
            if matches!(target_type, Type::TMap(_)) {
                place.steps.push(PlaceStep::Key(key));
                return place;
            }
            if matches!(target_type, Type::TStruct(_)) {
                if let Ok(field_index) = usize::try_from(read_integer(&key)) {
                    place.steps.push(PlaceStep::Field(field_index));
                }
                return place;
            }
            let position = read_integer(&key);
            let length = measure_place(state, &place);
            let Ok(slot) = usize::try_from(position) else {
                stop_evaluation(
                    state,
                    *pos,
                    "E1053",
                    &format!("index {position} out of range for length {length}"),
                );
                return place;
            };
            if slot >= length {
                stop_evaluation(
                    state,
                    *pos,
                    "E1053",
                    &format!("index {position} out of range for length {length}"),
                );
                return place;
            }
            place.steps.push(PlaceStep::Element(slot));
            return place;
        }
        _ => stop_evaluation(
            state,
            arena[expression].pos(),
            "E1052",
            "a write to this expression",
        ),
    }
    Place {
        slot: 0,
        steps: Vec::new(),
    }
}

fn measure_place(state: &ConstEvaluator, place: &Place) -> usize {
    read_elements(&read_place(state, place)).len()
}

fn read_place(state: &ConstEvaluator, place: &Place) -> ConstValue {
    let Ok(slot) = usize::try_from(place.slot) else {
        return ConstValue::Unit;
    };
    let mut current = read_local_slot(&state.slots, slot).clone();
    for step in &place.steps {
        current = match step {
            PlaceStep::Element(index) => read_elements(&current)
                .get(*index)
                .cloned()
                .unwrap_or(ConstValue::Unit),
            PlaceStep::Field(index) => read_parts(&current)
                .get(*index)
                .cloned()
                .unwrap_or(ConstValue::Unit),
            PlaceStep::Key(key) => read_map_value(&current, key),
        };
    }
    current
}

fn read_map_value(map: &ConstValue, key: &ConstValue) -> ConstValue {
    if let ConstValue::Entries {
        values, positions, ..
    } = map
        && let Some(&position) = positions.get(&write_key_text(key))
    {
        return values[position].clone();
    }
    ConstValue::Unit
}

fn store_into_array(
    items: &mut [ConstValue],
    index: usize,
    steps: &[PlaceStep],
    depth: usize,
    value: ConstValue,
) {
    if depth == steps.len() {
        if let Some(cell) = items.get_mut(index) {
            *cell = value;
        }
        return;
    }
    match &steps[depth] {
        PlaceStep::Element(position) => {
            let mut elements = take_elements_at(items, index);
            store_into_array(&mut elements, *position, steps, depth + 1, value);
            set_local_slot(items, index, ConstValue::Items(Arc::new(elements)));
        }
        PlaceStep::Field(position) => {
            let mut parts = take_parts_at(items, index);
            store_into_array(&mut parts, *position, steps, depth + 1, value);
            set_local_slot(items, index, ConstValue::Fields(Arc::new(parts)));
        }
        PlaceStep::Key(key) => {
            let mut map = take_map_at(items, index);
            set_map_entry(&mut map, key.clone(), value);
            set_local_slot(
                items,
                index,
                ConstValue::Entries {
                    keys: Arc::new(map.keys),
                    values: Arc::new(map.values),
                    positions: Arc::new(map.positions),
                },
            );
        }
    }
}

fn take_from_array(
    items: &mut [ConstValue],
    index: usize,
    steps: &[PlaceStep],
    depth: usize,
) -> ConstValue {
    if depth == steps.len() {
        return take_at(items, index);
    }
    let mut taken = ConstValue::Unit;
    match &steps[depth] {
        PlaceStep::Element(position) => {
            let mut elements = take_elements_at(items, index);
            taken = take_from_array(&mut elements, *position, steps, depth + 1);
            set_local_slot(items, index, ConstValue::Items(Arc::new(elements)));
        }
        PlaceStep::Field(position) => {
            let mut parts = take_parts_at(items, index);
            taken = take_from_array(&mut parts, *position, steps, depth + 1);
            set_local_slot(items, index, ConstValue::Fields(Arc::new(parts)));
        }
        PlaceStep::Key(_) => {}
    }
    taken
}

fn write_place(state: &mut ConstEvaluator, place: &Place, value: ConstValue) {
    if let Ok(slot) = usize::try_from(place.slot) {
        store_into_array(&mut state.slots, slot, &place.steps, 0, value);
    }
}

fn take_place(state: &mut ConstEvaluator, place: &Place) -> ConstValue {
    usize::try_from(place.slot).map_or(ConstValue::Unit, |slot| {
        take_from_array(&mut state.slots, slot, &place.steps, 0)
    })
}

fn take_elements_from_place(state: &mut ConstEvaluator, place: &Place) -> Vec<ConstValue> {
    if let ConstValue::Items(elements) = &mut take_place(state, place) {
        std::mem::take(Arc::make_mut(elements))
    } else {
        Vec::new()
    }
}

fn take_map_from_place(state: &mut ConstEvaluator, place: &Place) -> MapParts {
    if let ConstValue::Entries {
        keys,
        values,
        positions,
    } = &mut take_place(state, place)
    {
        MapParts {
            keys: std::mem::take(Arc::make_mut(keys)),
            values: std::mem::take(Arc::make_mut(values)),
            positions: std::mem::take(Arc::make_mut(positions)),
        }
    } else {
        MapParts {
            keys: Vec::new(),
            values: Vec::new(),
            positions: Map::default(),
        }
    }
}

fn take_builder_from_place(state: &mut ConstEvaluator, place: &Place) -> Vec<String> {
    if let ConstValue::Builder(parts) = &mut take_place(state, place) {
        std::mem::take(Arc::make_mut(parts))
    } else {
        Vec::new()
    }
}

fn execute_block(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    block: &Block,
) -> Flow {
    if !enter_nesting(state, block.pos) {
        return Flow::Failing;
    }
    let mut result = Flow::Normal;
    for &statement in &block.statements {
        let flow = execute_statement(checker, arena, state, statement);
        if flow != Flow::Normal {
            result = flow;
            break;
        }
    }
    state.nesting -= 1;
    result
}

fn enter_nesting(state: &mut ConstEvaluator, pos: Pos) -> bool {
    state.nesting += 1;
    if state.nesting > NESTING_LIMIT {
        stop_evaluation(state, pos, "E1056", "nesting");
        return false;
    }
    true
}

const fn make_failing_flow(state: &ConstEvaluator) -> Flow {
    if state.failed {
        Flow::Failing
    } else {
        Flow::Normal
    }
}

fn execute_statement(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    statement: StmtId,
) -> Flow {
    let loop_pos = find_loop_pos(&arena[statement]);
    if let Some(pos) = loop_pos
        && !enter_nesting(state, pos)
    {
        return Flow::Failing;
    }
    let flow = stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
        execute_statement_kind(checker, arena, state, statement)
    });
    if loop_pos.is_some() {
        state.nesting -= 1;
    }
    flow
}

fn find_loop_pos(statement: &Stmt) -> Option<Pos> {
    match statement {
        Stmt::WhileStmt(data) => Some(data.pos),
        Stmt::CForStmt(data) => Some(data.pos),
        Stmt::ForStmt(data) => Some(data.pos),
        _ => None,
    }
}

fn execute_statement_kind(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    statement: StmtId,
) -> Flow {
    match &arena[statement] {
        Stmt::BlockStmt(block) => execute_block(checker, arena, state, block),
        Stmt::VarStmt(data) => execute_var(
            checker,
            arena,
            state,
            data.id,
            data.pos,
            data.pattern,
            data.value,
        ),
        Stmt::AssignStmt { pos, target, value } => {
            execute_assign(checker, arena, state, *pos, *target, *value)
        }
        Stmt::CompoundAssignStmt {
            pos,
            target,
            operator,
            value,
        } => execute_compound(checker, arena, state, *pos, *target, operator, *value),
        Stmt::ExprStmt { pos, expression } => {
            execute_expression_statement(checker, arena, state, *pos, *expression)
        }
        Stmt::ReturnStmt { pos, value } => execute_return(checker, arena, state, *pos, *value),
        Stmt::IfStmt(data) => execute_if(
            checker,
            arena,
            state,
            data.pos,
            data.condition,
            &data.then,
            data.or_else,
        ),
        Stmt::WhileStmt(data) => execute_while(
            checker,
            arena,
            state,
            data.pos,
            &data.label,
            data.condition,
            &data.body,
        ),
        Stmt::CForStmt(data) => execute_c_for(
            checker,
            arena,
            state,
            data.pos,
            &data.label,
            data.init,
            data.condition,
            data.step,
            &data.body,
        ),
        Stmt::ForStmt(data) => execute_for(
            checker,
            arena,
            state,
            data.id,
            data.pos,
            &data.label,
            data.iterable,
            &data.body,
            data.reference.as_ref(),
        ),
        Stmt::YieldStmt(data) => {
            stop_evaluation(state, data.pos, "E1052", "it yields");
            Flow::Failing
        }
        Stmt::BreakStmt { pos, label } => {
            if !count_step(state, *pos) {
                return Flow::Failing;
            }
            label.as_str().clone_into(&mut state.flow_label);
            Flow::Breaking
        }
        Stmt::ContinueStmt { pos, label } => {
            if !count_step(state, *pos) {
                return Flow::Failing;
            }
            label.as_str().clone_into(&mut state.flow_label);
            Flow::Continuing
        }
    }
}

fn execute_var(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    node_id: NodeId,
    pos: Pos,
    pattern: Option<PatId>,
    value: ExprId,
) -> Flow {
    if !count_step(state, pos) {
        return Flow::Failing;
    }
    let value_type = read_body_type(checker, state.body, arena[value].id());
    let result = evaluate_held(checker, arena, state, value);
    if state.failed {
        return Flow::Failing;
    }
    if let Some(written) = pattern {
        let _matched = match_pattern(checker, arena, state, written, &result, value_type);
        return make_failing_flow(state);
    }
    bind_local(checker, state, node_id, result);
    Flow::Normal
}

fn execute_assign(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    pos: Pos,
    target: ExprId,
    value: ExprId,
) -> Flow {
    if !count_step(state, pos) {
        return Flow::Failing;
    }
    let result = evaluate_held(checker, arena, state, value);
    if state.failed {
        return Flow::Failing;
    }
    if let Expr::Ident { id, name, .. } = &arena[target] {
        if name == "_" {
            return Flow::Normal;
        }
        if let BodyRef::Local(index) = *read_body_ref(checker, state.body, *id) {
            if let Some(slot) = slot_offset(state.base, index) {
                set_local_slot(&mut state.slots, slot, result);
            }
            return Flow::Normal;
        }
    }
    let place = resolve_place(checker, arena, state, target);
    if state.failed {
        return Flow::Failing;
    }
    write_place(state, &place, result);
    Flow::Normal
}

fn execute_compound(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    pos: Pos,
    target: ExprId,
    operator: &str,
    value: ExprId,
) -> Flow {
    if !count_step(state, pos) {
        return Flow::Failing;
    }
    let operand_type = find_underlying(
        checker,
        read_body_type(checker, state.body, arena[target].id()),
    );
    let change = evaluate_expression(checker, arena, state, value);
    if state.failed {
        return Flow::Failing;
    }
    let place = resolve_place(checker, arena, state, target);
    if state.failed {
        return Flow::Failing;
    }
    let binary = match operator {
        "--" => "-",
        "++" => "+",
        _ => operator.strip_suffix('=').unwrap_or(operator),
    };
    let current = read_place(state, &place);
    let result = if let ConstValue::Float(number) = current {
        compute_float(binary, operand_type, number, read_float(&change))
    } else {
        compute_integer(
            state,
            pos,
            binary,
            operand_type,
            read_integer(&current),
            read_integer(&change),
        )
    };
    if state.failed {
        return Flow::Failing;
    }
    write_place(state, &place, result);
    Flow::Normal
}

fn execute_expression_statement(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    pos: Pos,
    expression: ExprId,
) -> Flow {
    if !count_step(state, pos) {
        return Flow::Failing;
    }
    if let Expr::MatchExpr {
        pos: match_pos,
        data,
        ..
    } = &arena[expression]
    {
        let Some(arm) = choose_arm(checker, arena, state, *match_pos, data.subject, &data.arms)
        else {
            return Flow::Failing;
        };
        if let Some(block) = &data.arms[arm].block {
            return execute_block(checker, arena, state, block);
        }
        if let Some(value) = data.arms[arm].body {
            let _value = evaluate_expression(checker, arena, state, value);
        }
        return make_failing_flow(state);
    }
    let _value = evaluate_expression(checker, arena, state, expression);
    make_failing_flow(state)
}

fn execute_return(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    pos: Pos,
    value: Option<ExprId>,
) -> Flow {
    if !count_step(state, pos) {
        return Flow::Failing;
    }
    let Some(returned) = value else {
        state.return_value = ConstValue::Unit;
        return Flow::Returning;
    };
    if let Expr::CallExpr { id, data, .. } = &arena[returned]
        && is_tail_call(checker, state, *id, &data.arguments)
    {
        let values = evaluate_arguments(checker, arena, state, *id, &data.arguments);
        if state.failed {
            return Flow::Failing;
        }
        state.tail_arguments = values;
        return Flow::TailCalling;
    }
    let result = evaluate_held(checker, arena, state, returned);
    if state.failed {
        return Flow::Failing;
    }
    state.return_value = result;
    Flow::Returning
}

fn is_tail_call(
    checker: &Checker,
    state: &ConstEvaluator,
    node_id: NodeId,
    arguments: &[Arg],
) -> bool {
    if state.function_index < 0 {
        return false;
    }
    let BodyRef::Function(func_index) = *read_body_ref(checker, state.body, node_id) else {
        return false;
    };
    if func_index != state.function_index
        || !checker.functions[func_index].type_parameters.is_empty()
    {
        return false;
    }
    !arguments.iter().any(|argument| argument.is_mutable)
}

fn execute_if(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    pos: Pos,
    condition: ExprId,
    then: &Block,
    or_else: Option<StmtId>,
) -> Flow {
    if !count_step(state, pos) {
        return Flow::Failing;
    }
    let taken = if let Some(&kept) = checker.folded_conditions.get(&arena[condition].id()) {
        kept
    } else {
        let value = evaluate_expression(checker, arena, state, condition);
        if state.failed {
            return Flow::Failing;
        }
        read_bool(&value)
    };
    if taken {
        return execute_block(checker, arena, state, then);
    }
    or_else.map_or(Flow::Normal, |otherwise| {
        execute_statement(checker, arena, state, otherwise)
    })
}

fn leaves_loop(state: &ConstEvaluator, flow: Flow, label: &str) -> bool {
    if flow == Flow::Breaking || flow == Flow::Continuing {
        !state.flow_label.is_empty() && state.flow_label != label
    } else {
        flow != Flow::Normal
    }
}

fn finish_loop(state: &mut ConstEvaluator, flow: Flow, label: &str) -> Flow {
    if (flow == Flow::Breaking || flow == Flow::Continuing)
        && (state.flow_label.is_empty() || state.flow_label == label)
    {
        state.flow_label.clear();
        return Flow::Normal;
    }
    flow
}

fn execute_while(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    pos: Pos,
    label: &str,
    condition: ExprId,
    body: &Block,
) -> Flow {
    loop {
        if !count_step(state, pos) {
            return Flow::Failing;
        }
        let passed = evaluate_expression(checker, arena, state, condition);
        if state.failed {
            return Flow::Failing;
        }
        if !read_bool(&passed) {
            return Flow::Normal;
        }
        let flow = execute_block(checker, arena, state, body);
        if leaves_loop(state, flow, label) {
            return flow;
        }
        if flow == Flow::Breaking {
            return finish_loop(state, flow, label);
        }
        state.flow_label.clear();
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "C-for loop carries all four AST clauses plus position and label"
)]
fn execute_c_for(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    pos: Pos,
    label: &str,
    init: Option<StmtId>,
    condition: Option<ExprId>,
    step: Option<StmtId>,
    body: &Block,
) -> Flow {
    if let Some(init_statement) = init {
        let flow = execute_statement(checker, arena, state, init_statement);
        if flow != Flow::Normal {
            return flow;
        }
    }
    loop {
        if !count_step(state, pos) {
            return Flow::Failing;
        }
        if let Some(condition_value) = condition {
            let value = evaluate_expression(checker, arena, state, condition_value);
            if state.failed {
                return Flow::Failing;
            }
            if !read_bool(&value) {
                return Flow::Normal;
            }
        }
        let flow = execute_block(checker, arena, state, body);
        if leaves_loop(state, flow, label) {
            return flow;
        }
        if flow == Flow::Breaking {
            return finish_loop(state, flow, label);
        }
        state.flow_label.clear();
        if let Some(step_statement) = step {
            let step_flow = execute_statement(checker, arena, state, step_statement);
            if step_flow != Flow::Normal {
                return step_flow;
            }
        }
    }
}

fn find_builtin_name<'a>(
    checker: &'a Checker,
    arena: &AstArena,
    state: &ConstEvaluator,
    expression: ExprId,
) -> &'a str {
    if let Expr::CallExpr { id, .. } = &arena[expression]
        && let BodyRef::Builtin(index) = *read_body_ref(checker, state.body, *id)
        && let Some(func) = checker.registry.functions.get(index)
    {
        return &func.name;
    }
    ""
}

fn read_first_argument(arena: &AstArena, expression: ExprId) -> ExprId {
    if let Expr::CallExpr { data, .. } = &arena[expression]
        && let Some(first) = data.arguments.first()
    {
        return first.value;
    }
    expression
}

#[expect(
    clippy::too_many_arguments,
    reason = "for-in loop carries AST node, label, source, body, and mutable reference marker"
)]
fn execute_for(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    node_id: NodeId,
    pos: Pos,
    label: &str,
    iterable: ExprId,
    body: &Block,
    reference: Option<&LoopReference>,
) -> Flow {
    if !count_step(state, pos) {
        return Flow::Failing;
    }
    let name = find_builtin_name(checker, arena, state, iterable);
    if let Some(marker) = reference {
        return execute_reference_for(
            checker, arena, state, node_id, pos, label, iterable, body, marker,
        );
    }
    let (source, entries) = if name == "Array.values" || name == "Array.entries" {
        (
            read_first_argument(arena, iterable),
            name == "Array.entries",
        )
    } else {
        (iterable, false)
    };
    let source_type = find_underlying(
        checker,
        read_body_type(checker, state.body, arena[source].id()),
    );
    let value = evaluate_expression(checker, arena, state, source);
    if state.failed {
        return Flow::Failing;
    }
    if let ConstValue::Span { start, end, step } = value {
        return execute_range_for(
            checker, arena, state, node_id, pos, label, body, start, end, step,
        );
    }
    let is_array = matches!(source_type, Type::TArray(_) | Type::TFixedArray(_));
    let is_map_call = name == "Map.keys" || name == "Map.entries";
    if !is_array && !is_map_call {
        stop_evaluation(state, pos, "E1052", "a loop over this value");
        return Flow::Failing;
    }
    let items = read_elements(&value);
    let local_index = find_body_declared_local(checker, state.body, node_id);
    for (index, item) in items.iter().enumerate() {
        if !count_step(state, pos) {
            return Flow::Failing;
        }
        if let Some(slot) = slot_offset(state.base, local_index) {
            let bound = if entries {
                let idx = i64::try_from(index).unwrap_or(i64::MAX);
                ConstValue::Fields(Arc::new(vec![ConstValue::Integer(idx), item.clone()]))
            } else {
                item.clone()
            };
            set_local_slot(&mut state.slots, slot, bound);
        }
        let flow = execute_block(checker, arena, state, body);
        if leaves_loop(state, flow, label) {
            return flow;
        }
        if flow == Flow::Breaking {
            return finish_loop(state, flow, label);
        }
        state.flow_label.clear();
    }
    Flow::Normal
}

#[expect(
    clippy::too_many_arguments,
    reason = "range loop carries start, end, step, AST binding id, label, and body"
)]
fn execute_range_for(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    node_id: NodeId,
    pos: Pos,
    label: &str,
    body: &Block,
    start: i64,
    end: i64,
    step: i64,
) -> Flow {
    let local_index = find_body_declared_local(checker, state.body, node_id);
    let mut current = start;
    while if step > 0 {
        current < end
    } else {
        current > end
    } {
        if !count_step(state, pos) {
            return Flow::Failing;
        }
        if let Some(slot) = slot_offset(state.base, local_index) {
            set_local_slot(&mut state.slots, slot, ConstValue::Integer(current));
        }
        let flow = execute_block(checker, arena, state, body);
        if leaves_loop(state, flow, label) {
            return flow;
        }
        if flow == Flow::Breaking {
            return finish_loop(state, flow, label);
        }
        state.flow_label.clear();
        let next = current.wrapping_add(step);
        if (step > 0 && next < current) || (step < 0 && next > current) {
            return Flow::Normal;
        }
        current = next;
    }
    Flow::Normal
}

#[expect(
    clippy::too_many_arguments,
    reason = "mutable-reference loop carries iterable, binding, index marker, label, and body"
)]
fn execute_reference_for(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    node_id: NodeId,
    pos: Pos,
    label: &str,
    iterable: ExprId,
    body: &Block,
    marker: &LoopReference,
) -> Flow {
    let name = find_builtin_name(checker, arena, state, iterable);
    let source = if name == "Array.values" || name == "Array.entries" {
        read_first_argument(arena, iterable)
    } else {
        iterable
    };
    let place = resolve_place(checker, arena, state, source);
    if state.failed {
        return Flow::Failing;
    }
    let local_index = find_body_declared_local(checker, state.body, node_id);
    let index_local = if marker.index_name.is_empty() {
        -1
    } else {
        find_body_declared_local(checker, state.body, marker.index_id)
    };
    let count = measure_place(state, &place);
    for index in 0..count {
        if !count_step(state, pos) {
            return Flow::Failing;
        }
        let mut element_place = place.clone();
        element_place.steps.push(PlaceStep::Element(index));
        let element = take_place(state, &element_place);
        if let Some(slot) = slot_offset(state.base, local_index) {
            set_local_slot(&mut state.slots, slot, element);
        }
        if let Some(slot) = slot_offset(state.base, index_local) {
            let idx = i64::try_from(index).unwrap_or(i64::MAX);
            set_local_slot(&mut state.slots, slot, ConstValue::Integer(idx));
        }
        let flow = execute_block(checker, arena, state, body);
        let changed = slot_offset(state.base, local_index)
            .map_or(ConstValue::Unit, |slot| take_at(&mut state.slots, slot));
        write_place(state, &element_place, changed);
        if leaves_loop(state, flow, label) {
            return flow;
        }
        if flow == Flow::Breaking {
            return finish_loop(state, flow, label);
        }
        state.flow_label.clear();
    }
    Flow::Normal
}

fn evaluate_arguments(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    node_id: NodeId,
    arguments: &[Arg],
) -> Vec<ConstValue> {
    let mut written = Vec::with_capacity(arguments.len());
    for argument in arguments {
        let value = evaluate_expression(checker, arena, state, argument.value);
        if state.failed {
            return Vec::new();
        }
        written.push(value);
    }
    let Some(order) = checker.argument_orders.get(&node_id) else {
        return written;
    };
    order
        .iter()
        .map(|&index| written.get(index).cloned().unwrap_or(ConstValue::Unit))
        .collect()
}

fn evaluate_call(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    node_id: NodeId,
    pos: Pos,
    callee: ExprId,
    arguments: &[Arg],
) -> ConstValue {
    match *read_body_ref(checker, state.body, node_id) {
        BodyRef::Distinct(distinct_index) => evaluate_distinct_call(
            checker,
            arena,
            state,
            node_id,
            callee,
            distinct_index,
            arguments,
        ),
        BodyRef::Constructor(_, variant) => {
            let values = evaluate_arguments(checker, arena, state, node_id, arguments);
            if state.failed {
                return ConstValue::Unit;
            }
            let bytes = 16 + 8 * i64::try_from(values.len()).unwrap_or(i64::MAX);
            if !charge(state, pos, bytes, "an enum value") {
                return ConstValue::Unit;
            }
            ConstValue::Variant(variant, Arc::new(values))
        }
        BodyRef::Function(func_index) => {
            call_function(checker, arena, state, node_id, pos, func_index, arguments)
        }
        BodyRef::Builtin(index) => {
            call_builtin(checker, arena, state, node_id, pos, index, arguments)
        }
        BodyRef::TraitFunction(trait_index, ref member) => {
            let qualified = format!("{}.{member}", checker.traits[trait_index].name);
            call_trait_function(checker, arena, state, node_id, pos, &qualified, arguments)
        }
        _ => report_unsupported(state, pos, "a call of this kind"),
    }
}

fn find_call_body(
    checker: &Checker,
    state: &ConstEvaluator,
    node_id: NodeId,
    func_index: i32,
) -> i32 {
    if !checker.functions[func_index].type_parameters.is_empty() {
        return checker.bodies[state.body]
            .instance_refs
            .get(&node_id)
            .map_or(-1, |&instance| {
                find_body(checker, &format!("inst|{instance}"))
            });
    }
    find_body(checker, &format!("func|{func_index}"))
}

fn fill_default_values(
    checker: &Checker,
    callee_arena: &AstArena,
    state: &mut ConstEvaluator,
    node_id: NodeId,
    parameters: &[Param],
    arguments: &[Arg],
    passed: &[ConstValue],
) -> Vec<ConstValue> {
    let written = find_written_indexes(parameters, arguments);
    let caller_body = state.body;
    let mut values = Vec::with_capacity(parameters.len());
    let mut next = 0_usize;
    for (index, parameter) in parameters.iter().enumerate() {
        if written[index] >= 0 {
            values.push(passed.get(next).cloned().unwrap_or(ConstValue::Unit));
            next += 1;
        } else if let Some(default_expr) = parameter.default {
            let body = find_call_default_body(checker, caller_body, node_id, index);
            if body < 0 {
                stop_evaluation(
                    state,
                    callee_arena[default_expr].pos(),
                    "E1052",
                    "it uses a parameter default",
                );
                return Vec::new();
            }
            state.body = body;
            let filled = evaluate_expression(checker, callee_arena, state, default_expr);
            state.body = caller_body;
            values.push(filled);
        }
    }
    values
}

fn call_function(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    node_id: NodeId,
    pos: Pos,
    func_index: i32,
    arguments: &[Arg],
) -> ConstValue {
    let body = find_call_body(checker, state, node_id, func_index);
    if body < 0 {
        return report_unsupported(
            state,
            pos,
            &format!("a call of {}", checker.functions[func_index].name),
        );
    }
    let declaration = Arc::clone(&checker.functions[func_index].declaration);
    let callee_arena = Arc::clone(&checker.scopes[checker.functions[func_index].scope].arena);
    let mut values = evaluate_arguments(checker, arena, state, node_id, arguments);
    if state.failed {
        return ConstValue::Unit;
    }
    let ordered = if leaves_out_defaults(&declaration.parameters, arguments) {
        values = fill_default_values(
            checker,
            &callee_arena,
            state,
            node_id,
            &declaration.parameters,
            arguments,
            &values,
        );
        if state.failed {
            return ConstValue::Unit;
        }
        fill_arguments(&callee_arena, &declaration.parameters, arguments)
    } else {
        order_arguments(checker, node_id, arguments)
            .into_iter()
            .cloned()
            .collect()
    };
    let mut places = Vec::with_capacity(ordered.len());
    for (index, argument) in ordered.iter().enumerate() {
        if argument.is_mutable {
            let place = resolve_place(checker, arena, state, argument.value);
            if state.failed {
                return ConstValue::Unit;
            }
            if index < values.len() {
                values[index] = take_place(state, &place);
            }
            places.push(place);
        } else {
            places.push(Place {
                slot: -1,
                steps: Vec::new(),
            });
        }
    }
    if state.depth >= DEPTH_LIMIT {
        stop_evaluation(state, pos, "E1056", "calls");
        return ConstValue::Unit;
    }
    let caller_label = state.running_name.clone();
    let caller_body = state.body;
    let target_name = checker.functions[func_index].name.as_str().to_owned();
    let mut results = stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
        run_function(
            checker,
            &callee_arena,
            state,
            body,
            func_index,
            &declaration,
            values,
        )
    });
    if state.failed {
        state.chain.push(ChainNote {
            file: find_file(checker, caller_body).to_owned(),
            pos,
            text: format!("{caller_label} calls {target_name}"),
        });
        return ConstValue::Unit;
    }
    for (index, place) in places.iter().enumerate() {
        if place.slot >= 0
            && let Some(returned) = results.get_mut(index + 1)
        {
            write_place(state, place, std::mem::replace(returned, ConstValue::Unit));
        }
    }
    results.into_iter().next().unwrap_or(ConstValue::Unit)
}

fn run_function(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    body: i32,
    func_index: i32,
    declaration: &nox_syntax::ast::FuncDecl,
    arguments: Vec<ConstValue>,
) -> Vec<ConstValue> {
    let local_count = usize::try_from(checker.bodies[body].locals.len()).unwrap_or(0);
    let saved_base = state.base;
    let saved_top = state.top;
    let saved_body = state.body;
    let saved_function = state.function_index;
    let saved_name = std::mem::replace(
        &mut state.running_name,
        declaration.name.as_str().to_owned(),
    );
    state.base = state.top;
    state.top += local_count;
    if state.slots.len() < state.top {
        state.slots.resize(state.top, ConstValue::Unit);
    }
    state.body = body;
    state.function_index = func_index;
    state.depth += 1;
    let parameter_locals: Vec<i32> = declaration
        .parameters
        .iter()
        .map(|parameter| find_body_declared_local(checker, state.body, parameter.id))
        .collect();
    for (index, value) in arguments.into_iter().enumerate() {
        if let Some(&local) = parameter_locals.get(index)
            && let Some(slot) = slot_offset(state.base, local)
        {
            set_local_slot(&mut state.slots, slot, value);
        }
    }
    let mut results = Vec::with_capacity(parameter_locals.len() + 1);
    results.push(ConstValue::Unit);
    if let Some(block) = &declaration.body {
        loop {
            let flow = execute_block(checker, arena, state, block);
            if flow == Flow::TailCalling {
                for slot in state.base..state.top {
                    set_local_slot(&mut state.slots, slot, ConstValue::Unit);
                }
                let tail_arguments = std::mem::take(&mut state.tail_arguments);
                for (local, value) in parameter_locals.iter().zip(tail_arguments) {
                    if let Some(slot) = slot_offset(state.base, *local) {
                        set_local_slot(&mut state.slots, slot, value);
                    }
                }
                continue;
            }
            if flow == Flow::Returning {
                results[0] = std::mem::replace(&mut state.return_value, ConstValue::Unit);
            }
            break;
        }
    }
    for &local in &parameter_locals {
        let value = slot_offset(state.base, local)
            .map_or(ConstValue::Unit, |slot| take_at(&mut state.slots, slot));
        results.push(value);
    }
    for slot in state.base..state.top {
        set_local_slot(&mut state.slots, slot, ConstValue::Unit);
    }
    state.depth -= 1;
    state.base = saved_base;
    state.top = saved_top;
    state.body = saved_body;
    state.function_index = saved_function;
    state.running_name = saved_name;
    results
}

fn call_builtin(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    node_id: NodeId,
    pos: Pos,
    builtin_index: i32,
    arguments: &[Arg],
) -> ConstValue {
    let Some(name) = checker
        .registry
        .functions
        .get(builtin_index)
        .map(|func| func.name.as_str())
    else {
        return report_unsupported(state, pos, "this std function");
    };
    let result_type = read_body_type(checker, state.body, node_id);
    if matches!(
        name,
        "Array.push" | "Array.truncate" | "Map.remove" | "Str.append" | "Str.appendChar"
    ) {
        return call_changing_builtin(checker, arena, state, node_id, pos, name, arguments);
    }
    let argument_types: Vec<Type> = order_arguments(checker, node_id, arguments)
        .into_iter()
        .map(|argument| read_body_type(checker, state.body, arena[argument.value].id()).clone())
        .collect();
    let values = evaluate_arguments(checker, arena, state, node_id, arguments);
    if state.failed {
        return ConstValue::Unit;
    }
    if name == "assert" {
        if !read_bool(&values[0]) {
            stop_evaluation(state, pos, "E1053", "assertion failed");
        }
        return ConstValue::Unit;
    }
    if name == "panic" {
        stop_evaluation(state, pos, "E1053", read_text(&values[0]));
        return ConstValue::Unit;
    }
    if name == "copy" {
        if !charge(state, pos, measure_copy(&values[0]), "copy") {
            return ConstValue::Unit;
        }
        return values.into_iter().next().unwrap_or(ConstValue::Unit);
    }
    let outcome = call_std_function(name, &values, &argument_types);
    if outcome != StdOutcome::Unsupported {
        return finish_outcome(checker, state, pos, name, result_type, outcome);
    }
    if name.starts_with("Str.") {
        return call_string_builtin(checker, state, pos, name, &values, result_type);
    }
    if name.starts_with("Int.") {
        return call_int_builtin(
            checker,
            state,
            pos,
            name,
            &values,
            &argument_types,
            result_type,
        );
    }
    if name.starts_with("Float.") {
        return call_float_builtin(
            checker,
            state,
            pos,
            name,
            &values,
            &argument_types,
            result_type,
        );
    }
    if name.starts_with("Array.") {
        return call_array_builtin(checker, state, pos, name, &values, result_type);
    }
    if name.starts_with("Map.") {
        return call_map_builtin(state, pos, name, &values);
    }
    if name.starts_with("Char.") {
        return call_char_builtin(checker, state, pos, name, &values, result_type);
    }
    if name.starts_with("Result.") {
        return call_result_builtin(
            checker,
            state,
            pos,
            name,
            &values,
            &argument_types,
            result_type,
        );
    }
    match name {
        "Range.upTo" => ConstValue::Span {
            start: 0,
            end: read_integer(&values[0]),
            step: 1,
        },
        "Range.between" => ConstValue::Span {
            start: read_integer(&values[0]),
            end: read_integer(&values[1]),
            step: 1,
        },
        "Range.stepped" => {
            let start = read_integer(&values[0]);
            let end = read_integer(&values[1]);
            let step = read_integer(&values[2]);
            ConstValue::Span {
                start,
                end: if step == 0 { start } else { end },
                step: if step == 0 { 1 } else { step },
            }
        }
        _ => report_unsupported(state, pos, &format!("the std function {name}")),
    }
}

fn finish_outcome(
    checker: &Checker,
    state: &mut ConstEvaluator,
    pos: Pos,
    name: &str,
    result_type: &Type,
    outcome: StdOutcome,
) -> ConstValue {
    let inner = match &outcome {
        StdOutcome::Value(value)
        | StdOutcome::Some(value)
        | StdOutcome::Ok(value)
        | StdOutcome::Err(value) => Some(value),
        StdOutcome::Unsupported | StdOutcome::None => None,
    };
    let held = match inner {
        Some(ConstValue::Text(text)) => count_text_bytes(text.len()),
        Some(ConstValue::Items(elements)) => {
            if !count_scan_steps(state, pos, elements.len()) {
                return ConstValue::Unit;
            }
            16 + 8 * i64::try_from(elements.len()).unwrap_or(i64::MAX)
        }
        _ => 0,
    };
    if held > 0 && !charge(state, pos, held, name) {
        return ConstValue::Unit;
    }
    match outcome {
        StdOutcome::Some(value) => make_option(checker, result_type, Some(value)),
        StdOutcome::None => make_option(checker, result_type, None),
        StdOutcome::Ok(value) => make_variant(checker, result_type, "Ok", vec![value]),
        StdOutcome::Err(value) => make_variant(checker, result_type, "Err", vec![value]),
        StdOutcome::Value(value) => value,
        StdOutcome::Unsupported => ConstValue::Unit,
    }
}

fn call_trait_function(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    node_id: NodeId,
    pos: Pos,
    member: &str,
    arguments: &[Arg],
) -> ConstValue {
    let values = evaluate_arguments(checker, arena, state, node_id, arguments);
    if state.failed {
        return ConstValue::Unit;
    }
    if member == "Ordered.compare"
        && let Some(self_type) = checker.bodies[state.body].trait_self.get(&node_id)
    {
        let tag = compare_scalars(find_underlying(checker, self_type), &values[0], &values[1]);
        if let Ok(variant) = i32::try_from(tag)
            && variant >= 0
        {
            return ConstValue::Variant(variant, Arc::new(Vec::new()));
        }
    }
    report_unsupported(state, pos, &format!("the trait function {member}"))
}

fn call_char_builtin(
    checker: &Checker,
    state: &mut ConstEvaluator,
    pos: Pos,
    name: &str,
    values: &[ConstValue],
    result_type: &Type,
) -> ConstValue {
    if name == "Char.code" {
        return ConstValue::Integer(read_integer(&values[0]));
    }
    if name == "Char.fromCode" {
        let character = u32::try_from(read_integer(&values[0]))
            .ok()
            .and_then(char::from_u32)
            .map(ConstValue::Character);
        return make_option(checker, result_type, character);
    }
    report_unsupported(state, pos, &format!("the std function {name}"))
}

fn call_result_builtin(
    checker: &Checker,
    state: &mut ConstEvaluator,
    pos: Pos,
    name: &str,
    values: &[ConstValue],
    argument_types: &[Type],
    result_type: &Type,
) -> ConstValue {
    let is_ok = read_tag(&values[0]) == find_variant(checker, &argument_types[0], "Ok");
    let payload = read_parts(&values[0]);
    if name == "Result.ok" {
        return make_option(
            checker,
            result_type,
            is_ok.then(|| payload.first().cloned().unwrap_or(ConstValue::Unit)),
        );
    }
    if name == "Result.err" {
        return make_option(
            checker,
            result_type,
            (!is_ok).then(|| payload.first().cloned().unwrap_or(ConstValue::Unit)),
        );
    }
    if name == "Result.withDefault" {
        return if is_ok {
            payload.first().cloned().unwrap_or(ConstValue::Unit)
        } else {
            values[1].clone()
        };
    }
    report_unsupported(state, pos, &format!("the std function {name}"))
}

fn call_changing_builtin(
    checker: &Checker,
    arena: &AstArena,
    state: &mut ConstEvaluator,
    node_id: NodeId,
    pos: Pos,
    name: &str,
    arguments: &[Arg],
) -> ConstValue {
    let ordered = order_arguments(checker, node_id, arguments);
    let second = evaluate_held(checker, arena, state, ordered[1].value);
    if state.failed {
        return ConstValue::Unit;
    }
    let place = resolve_place(checker, arena, state, ordered[0].value);
    if state.failed {
        return ConstValue::Unit;
    }
    if name == "Array.push" {
        if !charge(state, pos, 8, "Arrays.push") {
            return ConstValue::Unit;
        }
        let mut elements = take_elements_from_place(state, &place);
        elements.push(second);
        write_place(state, &place, ConstValue::Items(Arc::new(elements)));
        return ConstValue::Unit;
    }
    if name == "Array.truncate" {
        if !charge(state, pos, 8, "Arrays.truncate") {
            return ConstValue::Unit;
        }
        let mut elements = take_elements_from_place(state, &place);
        let length = usize::try_from(read_integer(&second).max(0)).unwrap_or(usize::MAX);
        elements.truncate(length);
        write_place(state, &place, ConstValue::Items(Arc::new(elements)));
        return ConstValue::Unit;
    }
    if name == "Map.remove" {
        let map = take_map_from_place(state, &place);
        if !count_scan_steps(state, pos, map.keys.len()) {
            return ConstValue::Unit;
        }
        let removed = map.positions.contains_key(&write_key_text(&second));
        let rebuilt = remove_map_entry(map, &second);
        write_place(
            state,
            &place,
            ConstValue::Entries {
                keys: Arc::new(rebuilt.keys),
                values: Arc::new(rebuilt.values),
                positions: Arc::new(rebuilt.positions),
            },
        );
        return ConstValue::Boolean(removed);
    }
    let added = match second {
        ConstValue::Character(character) => character.to_string(),
        _ => read_text(&second).to_owned(),
    };
    if !charge(state, pos, count_text_bytes(added.len()), name) {
        return ConstValue::Unit;
    }
    let mut parts = take_builder_from_place(state, &place);
    parts.push(added);
    write_place(state, &place, ConstValue::Builder(Arc::new(parts)));
    ConstValue::Unit
}

fn check_text_position(
    state: &mut ConstEvaluator,
    pos: Pos,
    name: &str,
    text: &str,
    position: i64,
    needs_character: bool,
) -> Option<usize> {
    let length = text.len();
    let Ok(slot) = usize::try_from(position) else {
        stop_evaluation(
            state,
            pos,
            "E1053",
            &format!("{name}: position {position} out of range for length {length}"),
        );
        return None;
    };
    if slot > length {
        stop_evaluation(
            state,
            pos,
            "E1053",
            &format!("{name}: position {position} out of range for length {length}"),
        );
        return None;
    }
    if !text.is_char_boundary(slot) {
        stop_evaluation(
            state,
            pos,
            "E1053",
            &format!("{name}: position {position} is inside a character"),
        );
        return None;
    }
    if needs_character && slot == length {
        stop_evaluation(
            state,
            pos,
            "E1053",
            &format!("{name}: position {position} is at the end of the string"),
        );
        return None;
    }
    Some(slot)
}

fn text_result(state: &mut ConstEvaluator, pos: Pos, name: &str, text: String) -> ConstValue {
    if !charge(state, pos, count_text_bytes(text.len()), name) {
        return ConstValue::Unit;
    }
    ConstValue::Text(text)
}

fn count_scan_steps(state: &mut ConstEvaluator, pos: Pos, units: usize) -> bool {
    let step_cost = i64::try_from(units / 8).unwrap_or(i64::MAX);
    state.steps = state.steps.saturating_add(step_cost);
    if state.steps > STEP_LIMIT {
        stop_evaluation(state, pos, "E1054", "steps");
    }
    !state.failed
}

fn measure_text_arguments(values: &[ConstValue]) -> usize {
    let mut total = 0_usize;
    for value in values {
        match value {
            ConstValue::Text(text) => total = total.saturating_add(text.len()),
            ConstValue::Items(elements) => {
                total = total.saturating_add(elements.len());
                for element in elements.iter() {
                    total = total.saturating_add(read_text(element).len());
                }
            }
            _ => {}
        }
    }
    total
}

fn call_string_builtin(
    checker: &Checker,
    state: &mut ConstEvaluator,
    pos: Pos,
    name: &str,
    values: &[ConstValue],
    result_type: &Type,
) -> ConstValue {
    if name == "Str.builder" {
        return ConstValue::Builder(Arc::new(Vec::new()));
    }
    if name == "Str.build" {
        if let ConstValue::Builder(parts) = &values[0] {
            let total: usize = parts.iter().map(String::len).sum();
            if !count_scan_steps(state, pos, total) {
                return ConstValue::Unit;
            }
            return text_result(state, pos, name, parts.concat());
        }
        return ConstValue::Text(String::new());
    }
    let text = read_text(&values[0]);
    if name == "Str.length" {
        return ConstValue::Integer(i64::try_from(text.len()).unwrap_or(i64::MAX));
    }
    if !matches!(name, "Str.byteAt" | "Str.charAt" | "Str.nextChar")
        && !count_scan_steps(state, pos, measure_text_arguments(values))
    {
        return ConstValue::Unit;
    }
    match name {
        "Str.charCount" => {
            ConstValue::Integer(i64::try_from(text.chars().count()).unwrap_or(i64::MAX))
        }
        "Str.byteAt" => {
            let position = read_integer(&values[1]);
            let Some(byte) = usize::try_from(position)
                .ok()
                .and_then(|slot| text.as_bytes().get(slot))
            else {
                stop_evaluation(
                    state,
                    pos,
                    "E1053",
                    &format!(
                        "Str.byteAt: position {position} out of range for length {}",
                        text.len()
                    ),
                );
                return ConstValue::Unit;
            };
            ConstValue::Integer(i64::from(*byte))
        }
        "Str.charAt" | "Str.nextChar" => {
            let position = read_integer(&values[1]);
            let Some(slot) = check_text_position(state, pos, name, text, position, true) else {
                return ConstValue::Unit;
            };
            let Some(ch) = text[slot..].chars().next() else {
                return ConstValue::Unit;
            };
            if name == "Str.charAt" {
                ConstValue::Character(ch)
            } else {
                let next = i64::try_from(slot + ch.len_utf8()).unwrap_or(i64::MAX);
                ConstValue::Integer(next)
            }
        }
        "Str.sliceFrom" => {
            let position = read_integer(&values[1]);
            let Some(slot) = check_text_position(state, pos, name, text, position, false) else {
                return ConstValue::Unit;
            };
            text_result(state, pos, name, text[slot..].to_owned())
        }
        "Str.slice" => {
            let from = read_integer(&values[1]);
            let to = read_integer(&values[2]);
            let piece = usize::try_from(from)
                .ok()
                .zip(usize::try_from(to).ok())
                .and_then(|(start, end)| text.get(start..end));
            piece.map_or_else(
                || make_option(checker, result_type, None),
                |sliced| {
                    let result = text_result(state, pos, name, sliced.to_owned());
                    make_option(checker, result_type, Some(result))
                },
            )
        }
        "Str.contains" => ConstValue::Boolean(text.contains(read_text(&values[1]))),
        "Str.startsWith" => ConstValue::Boolean(text.starts_with(read_text(&values[1]))),
        "Str.endsWith" => ConstValue::Boolean(text.ends_with(read_text(&values[1]))),
        "Str.indexOf" => {
            let found = text
                .find(read_text(&values[1]))
                .map(|index| ConstValue::Integer(i64::try_from(index).unwrap_or(i64::MAX)));
            make_option(checker, result_type, found)
        }
        "Str.fromChar" => text_result(state, pos, name, read_character(&values[0]).to_string()),
        "Str.concat" => {
            let second = read_text(&values[1]);
            if !charge(
                state,
                pos,
                count_text_bytes(text.len().saturating_add(second.len())),
                name,
            ) {
                return ConstValue::Unit;
            }
            ConstValue::Text(format!("{text}{second}"))
        }
        "Str.trim" => text_result(state, pos, name, trim(text).to_owned()),
        "Str.repeat" => {
            let count = read_integer(&values[1]);
            let Ok(repeat_count) = usize::try_from(count) else {
                return make_option(checker, result_type, None);
            };
            let max_repeat = usize::try_from(MEMORY_LIMIT).unwrap_or(usize::MAX);
            if repeat_count > 0 && text.len() > max_repeat / repeat_count {
                stop_evaluation(state, pos, "E1055", name);
                return ConstValue::Unit;
            }
            let bytes = count_text_bytes(text.len().saturating_mul(repeat_count));
            if !charge(state, pos, bytes, name) {
                return ConstValue::Unit;
            }
            make_option(
                checker,
                result_type,
                Some(ConstValue::Text(text.repeat(repeat_count))),
            )
        }
        "Str.replace" => {
            let old = read_text(&values[1]);
            let replacement = read_text(&values[2]);
            let bound = if old.is_empty() {
                text.len() + replacement.len() * (text.len() + 1)
            } else {
                text.len() + replacement.len() * (text.len() / old.len() + 1)
            };
            if !charge(state, pos, count_text_bytes(bound), name) {
                return ConstValue::Unit;
            }
            let replaced = if old.is_empty() {
                text.to_owned()
            } else {
                text.replace(old, replacement)
            };
            ConstValue::Text(replaced)
        }
        "Str.join" => {
            let separator = read_text(&values[1]);
            let elements = read_elements(&values[0]);
            let mut texts = Vec::with_capacity(elements.len());
            let mut length = 0_usize;
            for part in elements {
                let part_text = read_text(part);
                length = length
                    .saturating_add(part_text.len())
                    .saturating_add(separator.len());
                texts.push(part_text);
            }
            if !charge(state, pos, count_text_bytes(length), name) {
                return ConstValue::Unit;
            }
            ConstValue::Text(texts.join(separator))
        }
        "Str.split" => {
            let separator = read_text(&values[1]);
            if separator.is_empty() {
                return make_option(checker, result_type, None);
            }
            let pieces: Vec<&str> = text.split(separator).collect();
            let piece_bytes = 16
                + 8 * i64::try_from(pieces.len()).unwrap_or(i64::MAX)
                + count_text_bytes(text.len());
            if !charge(state, pos, piece_bytes, name) {
                return ConstValue::Unit;
            }
            let items = pieces
                .into_iter()
                .map(|piece| ConstValue::Text(piece.to_owned()))
                .collect();
            make_option(
                checker,
                result_type,
                Some(ConstValue::Items(Arc::new(items))),
            )
        }
        "Str.chars" => {
            let items: Vec<ConstValue> = text.chars().map(ConstValue::Character).collect();
            let bytes = 16 + 8 * i64::try_from(items.len()).unwrap_or(i64::MAX);
            if !charge(state, pos, bytes, name) {
                return ConstValue::Unit;
            }
            ConstValue::Items(Arc::new(items))
        }
        _ => report_unsupported(state, pos, &format!("the std function {name}")),
    }
}

fn call_int_builtin(
    checker: &Checker,
    state: &mut ConstEvaluator,
    pos: Pos,
    name: &str,
    values: &[ConstValue],
    argument_types: &[Type],
    result_type: &Type,
) -> ConstValue {
    let number = read_integer(&values[0]);
    match name {
        "Int.abs" => ConstValue::Integer(number.wrapping_abs()),
        "Int.toString" => text_result(state, pos, name, number.to_string()),
        "Int.toHex" => text_result(state, pos, name, int_to_hex(number)),
        "Int.parse" => match parse_int_bits(
            read_text(&values[0]),
            read_integer(&values[1]),
            64,
            true,
            false,
        ) {
            Ok(raw) => make_variant(
                checker,
                result_type,
                "Ok",
                vec![ConstValue::Integer(i64::from_ne_bytes(raw.to_ne_bytes()))],
            ),
            Err(message) => {
                make_variant(checker, result_type, "Err", vec![ConstValue::Text(message)])
            }
        },
        "Int.addChecked" | "Int.subChecked" | "Int.mulChecked" => {
            let other = read_integer(&values[1]);
            let outcome = match name {
                "Int.addChecked" => number.checked_add(other),
                "Int.subChecked" => number.checked_sub(other),
                _ => number.checked_mul(other),
            };
            make_option(checker, result_type, outcome.map(ConstValue::Integer))
        }
        "Int.from" | "Int.wrap" => ConstValue::Integer(number),
        "Int.tryFrom" => {
            let is_large_unsigned = argument_types[0] == Type::TU64 && number < 0;
            make_option(
                checker,
                result_type,
                (!is_large_unsigned).then_some(ConstValue::Integer(number)),
            )
        }
        _ => report_unsupported(state, pos, &format!("the std function {name}")),
    }
}

fn int_to_hex(number: i64) -> String {
    let mag = number.unsigned_abs();
    if number < 0 {
        format!("-{mag:x}")
    } else {
        format!("{mag:x}")
    }
}

#[expect(
    clippy::cast_precision_loss,
    reason = "Narra Float.fromInt and Float.from follow C 64-bit integer to double conversion"
)]
fn call_float_builtin(
    checker: &Checker,
    state: &mut ConstEvaluator,
    pos: Pos,
    name: &str,
    values: &[ConstValue],
    argument_types: &[Type],
    result_type: &Type,
) -> ConstValue {
    match name {
        "Float.fromInt" => ConstValue::Float(read_integer(&values[0]) as f64),
        "Float.from" => {
            if let ConstValue::Float(number) = values[0] {
                return ConstValue::Float(number);
            }
            let integer = read_integer(&values[0]);
            if argument_types[0] == Type::TU64 {
                ConstValue::Float(u64::from_ne_bytes(integer.to_ne_bytes()) as f64)
            } else {
                ConstValue::Float(integer as f64)
            }
        }
        "Float.sqrt" => ConstValue::Float(read_float(&values[0]).sqrt()),
        "Float.toString" => text_result(state, pos, name, f64_to_string(read_float(&values[0]))),
        "Float.truncate" => make_option(
            checker,
            result_type,
            float_truncate(read_float(&values[0])).map(ConstValue::Integer),
        ),
        _ => report_unsupported(state, pos, &format!("the std function {name}")),
    }
}

fn call_array_builtin(
    checker: &Checker,
    state: &mut ConstEvaluator,
    pos: Pos,
    name: &str,
    values: &[ConstValue],
    result_type: &Type,
) -> ConstValue {
    match name {
        "Array.length" => {
            ConstValue::Integer(i64::try_from(read_elements(&values[0]).len()).unwrap_or(i64::MAX))
        }
        "Array.withCapacity" => {
            let capacity = read_integer(&values[0]).clamp(0, 1_048_576);
            if !charge(state, pos, 16 + 8 * capacity, name) {
                return ConstValue::Unit;
            }
            ConstValue::Items(Arc::new(Vec::new()))
        }
        "Array.filled" => {
            let count = read_integer(&values[1]);
            let Ok(len) = usize::try_from(count) else {
                return make_option(checker, result_type, None);
            };
            if count > MEMORY_LIMIT / 8 || !charge(state, pos, 16 + 8 * count, name) {
                stop_evaluation(state, pos, "E1055", "Arrays.filled");
                return ConstValue::Unit;
            }
            if !count_scan_steps(state, pos, len) {
                return ConstValue::Unit;
            }
            make_option(
                checker,
                result_type,
                Some(ConstValue::Items(Arc::new(vec![values[0].clone(); len]))),
            )
        }
        _ => report_unsupported(state, pos, &format!("{name} outside a for loop")),
    }
}

fn call_map_builtin(
    state: &mut ConstEvaluator,
    pos: Pos,
    name: &str,
    values: &[ConstValue],
) -> ConstValue {
    if let ConstValue::Entries {
        keys,
        values: entry_values,
        ..
    } = &values[0]
    {
        if name == "Map.size" {
            return ConstValue::Integer(i64::try_from(keys.len()).unwrap_or(i64::MAX));
        }
        if !count_scan_steps(state, pos, keys.len()) {
            return ConstValue::Unit;
        }
        let bytes = 16 + 8 * i64::try_from(keys.len()).unwrap_or(i64::MAX);
        if !charge(state, pos, bytes, name) {
            return ConstValue::Unit;
        }
        if name == "Map.keys" {
            return ConstValue::Items(Arc::clone(keys));
        }
        if name == "Map.entries" {
            let pairs = keys
                .iter()
                .zip(entry_values.iter())
                .map(|(key, value)| ConstValue::Fields(Arc::new(vec![key.clone(), value.clone()])))
                .collect();
            return ConstValue::Items(Arc::new(pairs));
        }
    }
    report_unsupported(state, pos, &format!("the std function {name}"))
}
