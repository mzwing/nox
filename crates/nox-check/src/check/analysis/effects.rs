//! Effect inference, effect polymorphism, and `unsafe` boundary checks (`check/effects.nra`)

use std::sync::Arc;

use nox_project::modules::quote_dump;
use nox_syntax::arena::{AstArena, ExprId, StmtId};
use nox_syntax::ast::{
    Arg, Block, Decl, Expr, FieldInit, FuncDecl, ImplDecl, NodeId, Param, Pos, Stmt, TypeExpr,
    collect_chain, find_attribute, find_chain_child,
};
use nox_syntax::lexer::POSITION_LIMIT;
use smol_str::SmolStr;

use crate::check::analysis::externs::check_extern_functions;
use crate::check::analysis::{find_body_declared_local, find_body_node_type, read_body_ref};
use crate::check::check::{
    BodyRef, BodyRoot, Checker, FunctionStore, contains_type_parameter, describe_type, enter,
    find_body, generator_use_fails, is_heap_enum, lookup_trait, order_arguments, report_error,
    report_error_in, type_string,
};
use crate::check::paramdefaults::{
    fill_arguments, find_call_default_body, find_filled_parameters, leaves_out_defaults,
};
use crate::check::traits::find_trait_func;
use crate::check::typeuses::write_type_effects;
use crate::check::unsafecode::check_trusted;
use crate::collections::{Map, Set};
use crate::types::{FuncType, Type};

/// One effect requirement recorded at a source site, with an optional propagation trail
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Effect {
    /// Effect name (such as `"io"`, `"alloc"`, or `"unsafe"`)
    pub name: SmolStr,
    /// Source position where the effect originates
    pub pos: Pos,
    /// Call-chain label describing how the effect propagated, or empty when direct
    pub via: String,
}

#[derive(Clone, Debug)]
struct Callee {
    declaration: Arc<FuncDecl>,
    arena: Arc<AstArena>,
    key: i64,
    label: String,
}

/// A resolved call site recorded during effect checking for downstream passes
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallEdge {
    /// Index into `Checker.bodies` containing the call
    pub body: i32,
    /// AST node ID of the call expression
    pub call_id: NodeId,
    /// Resolved target of the call
    pub callee: BodyRef,
    /// Source position of the call expression
    pub pos: Pos,
}

/// Fixed-point state and results produced by [`check_effects`]
#[derive(Clone, Debug, Default)]
pub struct EffectState {
    /// Maps each body key to its index in `Checker.bodies`
    pub body_index: Map<i64, i32>,
    /// Inferred effects for each function key
    pub functions: Map<i64, Vec<Effect>>,
    /// Inferred effects carried by local function values, keyed by local key
    pub locals: Map<i64, Vec<Effect>>,
    /// Body key aligned by index with `Checker.bodies`
    pub body_keys: Vec<i64>,
    /// Function key aligned by index with `Checker.functions`
    pub function_keys: Vec<i64>,
    /// Maps a store/value key to its slot in `value_lists`
    pub values_at: Map<i64, usize>,
    /// Candidate expressions stored into each tracked key slot
    pub value_lists: Vec<Vec<ExprId>>,
    /// Marks bodies whose stored value expressions must be retained in `value_lists`
    pub store_bodies: Vec<bool>,
    /// Maps local keys to their latest assigned expression
    pub sources: Map<i64, ExprId>,
    /// Inferred effects for each arrow function AST node ID
    pub arrows: Map<NodeId, Vec<Effect>>,
    /// Function keys corresponding to binary entry points
    pub entries: Set<i64>,
    /// Whether the walker is currently in the diagnostic-reporting pass
    pub report: bool,
    /// Whether the current fixed-point iteration changed any inferred effect
    pub changed: bool,
    /// Index into `Checker.bodies` currently being walked, or `-1` outside a body
    pub body: i32,
    /// Recorded call edges discovered during effect checking
    pub calls: Vec<CallEdge>,
    /// Nesting depth of active `unsafe` blocks in the current body
    pub unsafe_depth: i32,
    /// Whether the current function body contained any `unsafe` block
    pub saw_unsafe_block: bool,
}

#[derive(Clone, Copy)]
struct EffectView<'a> {
    checker: &'a Checker,
    state: &'a EffectState,
    body: i32,
    locals: Option<&'a Map<i64, Vec<Effect>>>,
    sources: Option<&'a Map<i64, ExprId>>,
    arrows: Option<&'a Map<NodeId, Vec<Effect>>>,
}

impl<'a> EffectView<'a> {
    const fn new(checker: &'a Checker, state: &'a EffectState, body: i32) -> Self {
        Self {
            checker,
            state,
            body,
            locals: None,
            sources: None,
            arrows: None,
        }
    }

    fn find_local(self, key: i64) -> Option<&'a Vec<Effect>> {
        self.locals
            .and_then(|map| map.get(&key))
            .or_else(|| self.state.locals.get(&key))
    }

    fn find_source(self, key: i64) -> Option<ExprId> {
        self.sources
            .and_then(|map| map.get(&key).copied())
            .or_else(|| self.state.sources.get(&key).copied())
    }

    fn find_arrow(self, id: NodeId) -> Option<&'a Vec<Effect>> {
        self.arrows
            .and_then(|map| map.get(&id))
            .or_else(|| self.state.arrows.get(&id))
    }
}

struct EffectScratch<'a> {
    state: &'a EffectState,
    body: i32,
    locals: Map<i64, Vec<Effect>>,
    sources: Map<i64, ExprId>,
    arrows: Map<NodeId, Vec<Effect>>,
}

enum EffectWalk<'a> {
    Check {
        checker: &'a mut Checker,
        state: &'a mut EffectState,
    },
    Query {
        checker: &'a Checker,
        scratch: EffectScratch<'a>,
    },
}

impl EffectWalk<'_> {
    const fn view(&self) -> EffectView<'_> {
        match self {
            Self::Check { checker, state } => EffectView::new(checker, state, state.body),
            Self::Query { checker, scratch } => EffectView {
                checker,
                state: scratch.state,
                body: scratch.body,
                locals: Some(&scratch.locals),
                sources: Some(&scratch.sources),
                arrows: Some(&scratch.arrows),
            },
        }
    }

    const fn is_reporting(&self) -> bool {
        matches!(self, Self::Check { state, .. } if state.report)
    }

    const fn unsafe_depth(&self) -> i32 {
        match self {
            Self::Check { state, .. } => state.unsafe_depth,
            Self::Query { .. } => 0,
        }
    }

    const fn set_body(&mut self, body: i32) {
        match self {
            Self::Check { state, .. } => state.body = body,
            Self::Query { scratch, .. } => scratch.body = body,
        }
    }

    const fn enter_unsafe_block(&mut self) {
        if let Self::Check { state, .. } = self {
            state.saw_unsafe_block = true;
            state.unsafe_depth += 1;
        }
    }

    const fn exit_unsafe_block(&mut self) {
        if let Self::Check { state, .. } = self {
            state.unsafe_depth -= 1;
        }
    }

    fn record_value(&mut self, pos: Pos, expression: ExprId) {
        if let Self::Check { state, .. } = self {
            record_value(state, pos, expression);
        }
    }

    fn insert_local(&mut self, key: i64, effects: Vec<Effect>) {
        match self {
            Self::Check { state, .. } => {
                state.locals.insert(key, effects);
            }
            Self::Query { scratch, .. } => {
                scratch.locals.insert(key, effects);
            }
        }
    }

    fn insert_source(&mut self, key: i64, expr: ExprId) {
        match self {
            Self::Check { state, .. } => {
                state.sources.insert(key, expr);
            }
            Self::Query { scratch, .. } => {
                scratch.sources.insert(key, expr);
            }
        }
    }

    fn insert_arrow(&mut self, id: NodeId, effects: Vec<Effect>) {
        match self {
            Self::Check { state, .. } => {
                state.arrows.insert(id, effects);
            }
            Self::Query { scratch, .. } => {
                scratch.arrows.insert(id, effects);
            }
        }
    }

    fn add_arrow_effect(&mut self, id: NodeId, name: &str, pos: Pos, via: &str) {
        let inner = match self {
            Self::Check { state, .. } => state.arrows.get_mut(&id),
            Self::Query { scratch, .. } => scratch.arrows.get_mut(&id),
        };
        if let Some(effects) = inner {
            add_effect(effects, name, pos, via);
        }
    }

    fn push_call(&mut self, edge: CallEdge) {
        if let Self::Check { state, .. } = self
            && state.report
        {
            state.calls.push(edge);
        }
    }

    fn report_error(&mut self, pos: Pos, code: &str, message: &str) {
        if let Self::Check { checker, state } = self
            && state.report
        {
            report_error(checker, pos, code, message);
        }
    }
}

const KNOWN_EFFECTS: [&str; 3] = ["alloc", "io", "unsafe"];
const KEY_STRIDE: i64 = POSITION_LIMIT as i64;

const fn pack_position(owner: i32, pos: Pos) -> i64 {
    (owner as i64 * KEY_STRIDE + pos.line as i64) * KEY_STRIDE + pos.column as i64
}

const fn pack_local(body_index: i32, local_index: i32) -> i64 {
    body_index as i64 * KEY_STRIDE * KEY_STRIDE + local_index as i64
}

fn find_function_key(scope_index: &Map<SmolStr, i32>, module: &str, pos: Pos) -> i64 {
    scope_index.get(module).map_or_else(
        || pack_position(-1, pos),
        |&found| pack_position(found, pos),
    )
}

fn name_generator_key(module: &str, pos: Pos) -> String {
    format!("{module}|{}:{}", pos.line, pos.column)
}

fn contains_name(names: &[SmolStr], target: &str) -> bool {
    names.iter().any(|candidate| candidate == target)
}

fn has_effect(effects: &[Effect], name: &str) -> bool {
    effects.iter().any(|effect| effect.name == name)
}

fn add_effect(out: &mut Vec<Effect>, name: &str, pos: Pos, via: &str) {
    if has_effect(out, name) {
        return;
    }
    out.push(Effect {
        name: SmolStr::new(name),
        pos,
        via: via.to_owned(),
    });
}

fn sort_effect_names(effects: &[Effect]) -> Vec<SmolStr> {
    let mut sorted: Vec<SmolStr> = effects.iter().map(|effect| effect.name.clone()).collect();
    sorted.sort();
    sorted
}

fn find_effect(effects: &[Effect], name: &str) -> Effect {
    effects
        .iter()
        .find(|effect| effect.name == name)
        .cloned()
        .unwrap_or_else(|| Effect {
            name: SmolStr::new(name),
            pos: Pos { line: 0, column: 0 },
            via: String::new(),
        })
}

/// Infers and checks effect annotations across all checked bodies
pub fn check_effects(checker: &mut Checker, interrupt: &dyn Fn()) -> EffectState {
    let mut state = EffectState {
        body: -1,
        store_bodies: vec![false; checker.bodies.0.len()],
        ..EffectState::default()
    };
    for store in &checker.function_stores {
        if let Ok(slot) = usize::try_from(store.body)
            && slot < state.store_bodies.len()
        {
            state.store_bodies[slot] = true;
        }
    }
    let mut scope_index: Map<SmolStr, i32> = Map::default();
    for scope in 0..checker.scopes.len() {
        scope_index.insert(checker.scopes[scope].path.clone(), scope);
    }
    for info in &checker.functions {
        state.function_keys.push(find_function_key(
            &scope_index,
            &info.module,
            info.declaration.pos,
        ));
    }
    for index in 0..checker.bodies.len() {
        let body = &checker.bodies[index];
        let mut body_key = -1_i64;
        if body.type_arguments.is_empty() {
            if let BodyRoot::RootFunc(declaration) = &body.root
                && (body.kind == "func" || body.kind == "impl")
            {
                body_key = find_function_key(&scope_index, &body.module, declaration.pos);
            } else if let BodyRoot::RootBlock(_, block) = &body.root
                && body.kind == "test"
            {
                body_key = find_function_key(&scope_index, &body.module, block.pos);
            }
        }
        if body_key != -1 {
            state.body_index.insert(body_key, index);
        }
        state.body_keys.push(body_key);
    }
    for entry in &checker.entries {
        if let Ok(slot) = usize::try_from(entry.func_index)
            && slot < state.function_keys.len()
        {
            state.entries.insert(state.function_keys[slot]);
        }
    }

    // Signatures first, module by module
    let mut unused_bound = Vec::new();
    for scope in 1..checker.scopes.len() {
        interrupt();
        let saved = enter(checker, scope);
        let decl_len = checker.scopes[scope].declarations.len();
        for decl_idx in 0..decl_len {
            match &checker.scopes[scope].declarations[decl_idx] {
                Decl::Func(func_decl) if func_decl.body.is_some() => {
                    let func_decl = Arc::clone(func_decl);
                    check_signature(checker, &func_decl);
                }
                Decl::Impl(impl_decl) => {
                    let impl_decl = Arc::clone(impl_decl);
                    for func_decl in &impl_decl.functions {
                        if func_decl.body.is_some() {
                            check_signature(checker, func_decl);
                        }
                    }
                }
                _ => {}
            }
        }
        // A struct declares no effect variables, so `uses E` is unknown in a field type
        for decl_idx in 0..decl_len {
            if let Decl::Struct(struct_decl) = &checker.scopes[scope].declarations[decl_idx] {
                let struct_decl = Arc::clone(struct_decl);
                for field in &struct_decl.fields {
                    scan_effects(checker, &[], &mut unused_bound, &field.ty, false);
                }
            }
        }
        enter(checker, saved);
    }
    if !checker.errors.is_empty() {
        return state;
    }

    for _pass in 0..100 {
        state.changed = false;
        walk_all(checker, &mut state, false, interrupt);
        if !state.changed {
            break;
        }
    }
    walk_all(checker, &mut state, true, interrupt);
    interrupt();
    check_generator_uses(checker);
    interrupt();
    check_function_stores(checker, &state);
    interrupt();
    // The C functions of extern blocks, once every name the program generates is known
    check_extern_functions(checker);
    state
}

fn check_generator_uses(checker: &mut Checker) {
    let uses = checker.generator_uses.clone();
    for item in uses {
        if generator_use_fails(checker, &item.want, &item.got) {
            let message = format!(
                "expected {}, found {}",
                describe_type(checker, &item.want, &item.got),
                describe_type(checker, &item.got, &item.want)
            );
            report_error_in(checker, &item.file, item.pos, "E0119", &message);
        }
    }
}

fn check_function_stores(checker: &mut Checker, state: &EffectState) {
    let stores = checker.function_stores.clone();
    for store in stores {
        if !checker.bodies[store.body].type_arguments.is_empty() {
            continue;
        }
        if let Type::TFunc(want_func) = &store.want
            && let Type::TFunc(got_func) = &store.got
        {
            let view = EffectView::new(checker, state, store.body);
            let found =
                find_stored_value(view, &store).unwrap_or_else(|| got_func.effects.to_vec());
            let creates_generator = matches!(
                want_func.result,
                Type::TGenerator(_) | Type::TAsyncGenerator(_)
            );
            let mut extra = false;
            for name in &found {
                if creates_generator && name == "alloc" {
                    continue;
                }
                extra = extra || !contains_name(&want_func.effects, name);
            }
            if extra && !has_error_at_file(checker, &store.file, store.pos) {
                let got_type = Type::TFunc(Arc::new(FuncType {
                    parameters: want_func.parameters.clone(),
                    result: want_func.result.clone(),
                    effects: found.into_boxed_slice(),
                    binder: -1,
                    shared: want_func.shared,
                }));
                let message = format!(
                    "expected {}, found {}",
                    describe_type(checker, &store.want, &got_type),
                    describe_type(checker, &got_type, &store.want)
                );
                report_error_in(checker, &store.file, store.pos, "E0119", &message);
            }
        }
    }
}

fn has_error_at_file(checker: &Checker, file: &str, pos: Pos) -> bool {
    checker
        .errors
        .iter()
        .any(|error| error.file == file && error.pos == pos)
}

fn find_stored_value(view: EffectView<'_>, store: &FunctionStore) -> Option<Vec<SmolStr>> {
    let slot = view
        .state
        .values_at
        .get(&pack_position(store.body, store.pos))?;
    let arena = &view.checker.bodies[store.body].arena;
    for &candidate in &view.state.value_lists[*slot] {
        if find_body_node_type(view.checker, store.body, arena[candidate].id()) == Some(&store.got)
            && let Some(set) = value_effects(view, arena, candidate)
        {
            return Some(sort_effect_names(&set));
        }
    }
    None
}

fn generator_effects(checker: &Checker, state: &EffectState, ty: &Type) -> Vec<SmolStr> {
    let origin = match ty {
        Type::TGenerator(generator) => {
            if generator.origin == -1 {
                return generator.effects.to_vec();
            }
            generator.origin
        }
        Type::TAsyncGenerator(stream) => {
            if stream.origin == -1 {
                return stream.effects.to_vec();
            }
            stream.origin
        }
        _ => return Vec::new(),
    };
    if origin < -1 {
        let slot = -2 - origin;
        return checker
            .bound_generators
            .get(slot)
            .cloned()
            .unwrap_or_default();
    }
    let Ok(origin_usize) = usize::try_from(origin) else {
        return Vec::new();
    };
    let declaration = &checker.functions[origin].declaration;
    let mut names = Vec::new();
    if let Some(found) = state.functions.get(&state.function_keys[origin_usize]) {
        for name in sort_effect_names(found) {
            if !contains_name(&declaration.effect_parameters, &name) {
                names.push(name);
            }
        }
    }
    names
}

fn walk_generator_run(
    ctx: &mut EffectWalk<'_>,
    out: &mut Vec<Effect>,
    arena: &AstArena,
    expression: ExprId,
) {
    let view = ctx.view();
    let Some(found) = find_body_node_type(view.checker, view.body, arena[expression].id()).cloned()
    else {
        return;
    };
    if !matches!(found, Type::TGenerator(_) | Type::TAsyncGenerator(_)) {
        return;
    }
    let via = type_string(view.checker, &found);
    let pos = arena[expression].pos();
    let names = generator_effects(view.checker, view.state, &found);
    for name in &names {
        add_effect(out, name, pos, &via);
    }
    // Running the generator runs its body, so an unsafe body needs a block here
    if ctx.is_reporting() && ctx.unsafe_depth() == 0 && contains_name(&names, "unsafe") {
        let mut generator_name = describe_call_target(arena, expression);
        if generator_name.is_empty() {
            "this generator".clone_into(&mut generator_name);
        }
        ctx.report_error(
            pos,
            "E0996",
            &format!(
                "{generator_name} runs unsafe code; iterate it inside an `unsafe {{ }}` block"
            ),
        );
    }
}

fn describe_call_target(arena: &AstArena, expression: ExprId) -> String {
    let mut current = expression;
    loop {
        match &arena[current] {
            Expr::Ident { name, .. } => return name.as_str().to_owned(),
            Expr::FieldExpr { target, name, .. } => {
                if let Expr::Ident { name: alias, .. } = &arena[*target] {
                    return format!("{alias}.{name}");
                }
                return String::new();
            }
            Expr::CallExpr { data, .. } => current = data.callee,
            _ => return String::new(),
        }
    }
}

fn walk_all(checker: &mut Checker, state: &mut EffectState, report: bool, interrupt: &dyn Fn()) {
    state.report = report;
    for scope in 1..checker.scopes.len() {
        let saved = enter(checker, scope);
        let arena = Arc::clone(&checker.scopes[scope].arena);
        let declarations = Arc::clone(&checker.scopes[scope].declarations);
        for declaration in declarations.iter() {
            interrupt();
            match declaration {
                Decl::Func(func_decl) => analyse_function(checker, state, scope, &arena, func_decl),
                Decl::Impl(impl_decl) => {
                    for func_decl in &impl_decl.functions {
                        analyse_function(checker, state, scope, &arena, func_decl);
                    }
                    if report {
                        check_implementation_effects(checker, state, scope, impl_decl);
                    }
                }
                Decl::Test(test_decl) => walk_test(checker, state, scope, &arena, &test_decl.body),
                _ => {}
            }
        }
        enter(checker, saved);
    }
    walk_constants(checker, state, interrupt);
}

fn check_implementation_effects(
    checker: &mut Checker,
    state: &EffectState,
    scope: i32,
    impl_decl: &ImplDecl,
) {
    let mut trait_index = -1;
    for info in &checker.implementations {
        if info.scope == scope && info.declaration.pos == impl_decl.pos {
            trait_index = info.trait_index;
        }
    }
    if trait_index < 0 {
        return;
    }
    let trait_name = checker.traits[trait_index].name.clone();
    for member in &impl_decl.functions {
        let func_index = find_trait_func(checker, trait_index, &member.name);
        let Ok(func_slot) = usize::try_from(func_index) else {
            continue;
        };
        let trait_function =
            Arc::clone(&checker.traits[trait_index].functions[func_slot].declaration);
        if !trait_function.effect_parameters.is_empty() {
            continue;
        }
        let allowed = &trait_function.effects;
        let label = format!("{trait_name}.{}", member.name);
        for name in &member.effects {
            if name == "unsafe" && !contains_name(allowed, name) {
                report_error(
                    checker,
                    member.pos,
                    "E0800",
                    &format!(
                        "the implementation of `{label}` declares `uses {name}`, but the trait function does not; an implementation may use only the effects its trait function declares"
                    ),
                );
            }
        }
        if let Some(used) = state.functions.get(&pack_position(scope, member.pos)) {
            for name in sort_effect_names(used) {
                if name != "unsafe"
                    || contains_name(allowed, &name)
                    || contains_name(&member.effects, &name)
                {
                    continue;
                }
                let cause = find_effect(used, &name);
                let cause_pos = if cause.pos.line == 0 && cause.pos.column == 0 {
                    member.pos
                } else {
                    cause.pos
                };
                let through = if cause.via.is_empty() {
                    String::new()
                } else {
                    format!(" (through `{}`)", cause.via)
                };
                report_error(
                    checker,
                    cause_pos,
                    "E0800",
                    &format!(
                        "the implementation of `{label}` uses `{name}`{through}, but the trait function does not declare it; an implementation may use only the effects its trait function declares"
                    ),
                );
            }
        }
    }
}

fn walk_constants(checker: &mut Checker, state: &mut EffectState, interrupt: &dyn Fn()) {
    if !state.report {
        return;
    }
    for index in 0..checker.consts.len() {
        interrupt();
        let key = format!("const|{index}");
        let Some(&body_index) = checker.body_keys.get(&key) else {
            continue;
        };
        if let BodyRoot::RootExpr(arena, value) = checker.bodies[body_index].root.clone() {
            let scope = checker.consts[index].scope;
            let saved = enter(checker, scope);
            state.body = body_index;
            let mut ctx = EffectWalk::Check { checker, state };
            let mut out = Vec::new();
            walk_expression(&mut ctx, &mut out, &arena, value);
            enter(checker, saved);
        }
    }
}

fn walk_test(
    checker: &mut Checker,
    state: &mut EffectState,
    scope: i32,
    arena: &AstArena,
    block: &Block,
) {
    let key = pack_position(scope, block.pos);
    if let Some(&body_index) = state.body_index.get(&key) {
        state.body = body_index;
        let mut ctx = EffectWalk::Check { checker, state };
        let mut out = Vec::new();
        walk_block(&mut ctx, &mut out, arena, block);
    }
}

fn analyse_function(
    checker: &mut Checker,
    state: &mut EffectState,
    scope: i32,
    arena: &AstArena,
    declaration: &FuncDecl,
) {
    let Some(block) = &declaration.body else {
        return;
    };
    let key = pack_position(scope, declaration.pos);
    let Some(&body_index) = state.body_index.get(&key) else {
        return;
    };
    state.body = body_index;

    let mut out = Vec::new();
    state.saw_unsafe_block = false;
    walk_block(
        &mut EffectWalk::Check { checker, state },
        &mut out,
        arena,
        block,
    );
    // A `@trusted` function was checked by hand: its callers do not get the unsafe effect
    if let Some(attribute) = find_attribute(declaration, "trusted") {
        if state.report {
            check_trusted(checker, declaration, attribute, state.saw_unsafe_block);
        }
        out = stop_unsafe_effect(out);
    }
    let previous_length = state.functions.get(&key).map_or(0, Vec::len);
    if out.len() != previous_length {
        state.changed = true;
    }
    if declaration.generator && !declaration.exported {
        let mut inferred = Vec::new();
        for name in sort_effect_names(&out) {
            if !contains_name(&declaration.effect_parameters, &name) {
                inferred.push(name);
            }
        }
        let gen_key = name_generator_key(&checker.scopes[scope].path, declaration.pos);
        checker.generator_effects.insert(gen_key, inferred);
    }
    state.functions.insert(key, out.clone());
    if !state.report || state.entries.contains(&key) {
        return;
    }

    let declared: &[SmolStr] = if declaration.generator {
        declaration
            .result
            .as_ref()
            .map_or(&[], |result_type| result_type.effects.as_slice())
    } else {
        declaration.effects.as_slice()
    };
    if !declaration.exported && declared.is_empty() {
        return;
    }
    for name in sort_effect_names(&out) {
        if contains_name(declared, &name) {
            continue;
        }
        let cause = find_effect(&out, &name);
        let cause_pos = if cause.pos.line == 0 && cause.pos.column == 0 {
            declaration.pos
        } else {
            cause.pos
        };
        let through = if cause.via.is_empty() {
            String::new()
        } else {
            format!(" (through `{}`)", cause.via)
        };
        report_error(
            checker,
            cause_pos,
            "E0800",
            &format!(
                "Function `{}` uses `{name}`{through} but its signature does not declare it; write `uses {name}`",
                declaration.name
            ),
        );
    }
}

fn stop_unsafe_effect(effects: Vec<Effect>) -> Vec<Effect> {
    effects
        .into_iter()
        .filter(|effect| effect.name != "unsafe")
        .collect()
}

fn check_signature(checker: &mut Checker, declaration: &FuncDecl) {
    let mut bound = Vec::new();
    for param in &declaration.parameters {
        if let Some(type_expression) = &param.ty {
            scan_effects(
                checker,
                &declaration.effect_parameters,
                &mut bound,
                type_expression,
                true,
            );
        }
    }
    if let Some(result_type) = &declaration.result {
        scan_effects(
            checker,
            &declaration.effect_parameters,
            &mut bound,
            result_type,
            false,
        );
    }
    for name in &declaration.effects {
        if is_known_effect(
            checker,
            declaration.pos,
            &declaration.effect_parameters,
            name,
        ) && contains_name(&declaration.effect_parameters, name)
            && !contains_name(&bound, name)
        {
            report_error(
                checker,
                declaration.pos,
                "E0802",
                &format!(
                    "effect variable `{name}` in the `uses` list of `{}` must appear in the function or generator type of a parameter",
                    declaration.name
                ),
            );
        }
    }
}

fn scan_effects(
    checker: &mut Checker,
    variables: &[SmolStr],
    bound: &mut Vec<SmolStr>,
    type_expression: &TypeExpr,
    top: bool,
) {
    for name in &type_expression.effects {
        if is_known_effect(checker, type_expression.pos, variables, name) && top {
            bound.push(name.clone());
        }
    }
    for argument in &type_expression.arguments {
        scan_effects(checker, variables, bound, argument, false);
    }
    if let Some(boxed) = &type_expression.result {
        scan_effects(checker, variables, bound, boxed, false);
    }
}

fn is_known_effect(checker: &mut Checker, pos: Pos, variables: &[SmolStr], name: &str) -> bool {
    if KNOWN_EFFECTS.contains(&name) || contains_name(variables, name) {
        return true;
    }
    report_error(
        checker,
        pos,
        "E0801",
        &format!(
            "unknown effect `{name}`; the effects are alloc, io and unsafe, or an effect variable declared as `<effect {name}>`"
        ),
    );
    false
}

fn describe_implementation(checker: &Checker, block: i32, index: usize) -> String {
    let implementation = &checker.implementations[block];
    format!(
        "{}.{}.{}",
        type_string(checker, &implementation.for_type),
        checker.traits[implementation.trait_index].name,
        implementation.functions[index].name
    )
}

fn describe_function_label(checker: &Checker, index: i32) -> String {
    let info = &checker.functions[index];
    let name = info.declaration.name.as_str();
    if info.module == "std/coroutine" {
        if name == "resumeGenerator" {
            return "Co.resume".to_owned();
        }
        if name == "resumeCoroutine" {
            return "Co.send".to_owned();
        }
    }
    name.to_owned()
}

fn find_callee(checker: &Checker, state: &EffectState, body_ref: &BodyRef) -> Option<Callee> {
    match *body_ref {
        BodyRef::Function(index) => {
            let slot = usize::try_from(index).ok()?;
            let info = &checker.functions[index];
            Some(Callee {
                declaration: Arc::clone(&info.declaration),
                arena: Arc::clone(&checker.scopes[info.scope].arena),
                key: state.function_keys[slot],
                label: describe_function_label(checker, index),
            })
        }
        BodyRef::Implementation(block, index) => {
            let slot = usize::try_from(index).ok()?;
            let implementation = &checker.implementations[block];
            let declaration = Arc::clone(&implementation.functions[slot].declaration);
            let key = pack_position(implementation.scope, declaration.pos);
            Some(Callee {
                declaration,
                arena: Arc::clone(&checker.scopes[implementation.scope].arena),
                key,
                label: describe_implementation(checker, block, slot),
            })
        }
        _ => None,
    }
}

fn func_effects(state: &EffectState, callee: &Callee) -> Vec<Effect> {
    let mut set = find_body_effects(state, callee);
    if callee.declaration.is_async && !callee.declaration.generator {
        add_effect(&mut set, "alloc", Pos { line: 0, column: 0 }, "");
    }
    set
}

fn find_body_effects(state: &EffectState, callee: &Callee) -> Vec<Effect> {
    let nowhere = Pos { line: 0, column: 0 };
    let mut set = Vec::new();
    if state.entries.contains(&callee.key) {
        for name in KNOWN_EFFECTS {
            add_effect(&mut set, name, nowhere, "");
        }
        return set;
    }
    if callee.declaration.generator {
        add_effect(&mut set, "alloc", nowhere, "");
        return set;
    }
    if callee.declaration.exported || callee.declaration.extern_block.is_some() {
        for name in &callee.declaration.effects {
            add_effect(&mut set, name, nowhere, "");
        }
        return set;
    }
    if let Some(inferred) = state.functions.get(&callee.key) {
        return inferred.clone();
    }
    set
}

fn concrete_effects(state: &EffectState, callee: &Callee) -> Vec<Effect> {
    func_effects(state, callee)
        .into_iter()
        .filter(|effect| !contains_name(&callee.declaration.effect_parameters, &effect.name))
        .collect()
}

fn value_effects(
    view: EffectView<'_>,
    arena: &AstArena,
    expression: ExprId,
) -> Option<Vec<Effect>> {
    let tracked = match &arena[expression] {
        Expr::ArrowExpr { id, .. } => view.find_arrow(*id).cloned(),
        Expr::AsyncExpr { body, .. } => {
            if let Expr::ArrowExpr { id, .. } = &arena[*body] {
                view.find_arrow(*id).cloned()
            } else {
                None
            }
        }
        Expr::Ident { id, .. } => find_named_value(view, *id),
        Expr::FieldExpr { id, .. } => find_function_value(view, *id),
        _ => None,
    };
    if tracked.is_some() {
        return tracked;
    }
    find_type_effects(view, arena, expression)
}

fn find_type_effects(
    view: EffectView<'_>,
    arena: &AstArena,
    expression: ExprId,
) -> Option<Vec<Effect>> {
    let Type::TFunc(func) = find_body_node_type(view.checker, view.body, arena[expression].id())?
    else {
        return None;
    };
    if func.binder < -1 {
        let slot = -2 - func.binder;
        let mut bound = Vec::new();
        for name in &view.checker.bound_generators[slot] {
            add_effect(&mut bound, name, Pos { line: 0, column: 0 }, "");
        }
        return Some(bound);
    }
    let source = if func.binder >= 0 {
        find_source_call(view, arena, expression)
    } else {
        None
    };
    let mut set = Vec::new();
    for name in &func.effects {
        for passed in bind_type_effect(view, arena, source, name) {
            add_effect(&mut set, &passed, Pos { line: 0, column: 0 }, "");
        }
    }
    Some(set)
}

fn bind_type_effect(
    view: EffectView<'_>,
    arena: &AstArena,
    source: Option<ExprId>,
    name: &str,
) -> Vec<SmolStr> {
    if let Some(source_id) = source
        && let Expr::CallExpr {
            id: call_id, data, ..
        } = &arena[source_id]
        && let Some(callee) = find_callee(
            view.checker,
            view.state,
            read_body_ref(view.checker, view.body, *call_id),
        )
        && contains_name(&callee.declaration.effect_parameters, name)
    {
        let ordered = order_arguments(view.checker, *call_id, &data.arguments);
        return find_bound_effects(view, arena, &callee.declaration, &ordered, name);
    }
    vec![SmolStr::new(name)]
}

fn find_source_call(view: EffectView<'_>, arena: &AstArena, expression: ExprId) -> Option<ExprId> {
    let mut current = expression;
    loop {
        match &arena[current] {
            Expr::CallExpr { .. } => return Some(current),
            Expr::IndexExpr { target, .. } | Expr::FieldExpr { target, .. } => current = *target,
            Expr::Ident { id, .. } => return find_local_source(view, *id),
            _ => return None,
        }
    }
}

fn find_local_source(view: EffectView<'_>, node_id: NodeId) -> Option<ExprId> {
    if let BodyRef::Local(local_index) = *read_body_ref(view.checker, view.body, node_id) {
        return view.find_source(pack_local(view.body, local_index));
    }
    None
}

fn find_named_value(view: EffectView<'_>, node_id: NodeId) -> Option<Vec<Effect>> {
    if let BodyRef::Local(local_index) = *read_body_ref(view.checker, view.body, node_id) {
        return view.find_local(pack_local(view.body, local_index)).cloned();
    }
    find_function_value(view, node_id)
}

fn find_function_value(view: EffectView<'_>, node_id: NodeId) -> Option<Vec<Effect>> {
    let body_ref = read_body_ref(view.checker, view.body, node_id);
    if let BodyRef::Builtin(index) = *body_ref {
        let mut set = Vec::new();
        for name in &view.checker.registry.functions[index].effects {
            add_effect(&mut set, name, Pos { line: 0, column: 0 }, "");
        }
        return Some(set);
    }
    find_callee(view.checker, view.state, body_ref)
        .map(|callee| concrete_effects(view.state, &callee))
}

fn walk_block(ctx: &mut EffectWalk<'_>, out: &mut Vec<Effect>, arena: &AstArena, block: &Block) {
    for &statement in &block.statements {
        walk_statement(ctx, out, arena, statement);
    }
}

fn walk_statement(
    ctx: &mut EffectWalk<'_>,
    out: &mut Vec<Effect>,
    arena: &AstArena,
    statement: StmtId,
) {
    match &arena[statement] {
        Stmt::BlockStmt(block) => {
            if block.is_unsafe {
                ctx.enter_unsafe_block();
            }
            walk_block(ctx, out, arena, block);
            if block.is_unsafe {
                ctx.exit_unsafe_block();
            }
        }
        Stmt::VarStmt(data) => {
            walk_expression(ctx, out, arena, data.value);
            let view = ctx.view();
            let local_index = find_body_declared_local(view.checker, view.body, data.id);
            if local_index >= 0 {
                let key = pack_local(view.body, local_index);
                let source = find_source_call(view, arena, data.value);
                let effects = value_effects(view, arena, data.value);
                if let Some(call) = source {
                    ctx.insert_source(key, call);
                }
                if let Some(set) = effects {
                    ctx.insert_local(key, set);
                }
            }
        }
        Stmt::AssignStmt { target, value, .. } => {
            walk_assign_target(ctx, out, arena, *target);
            walk_expression(ctx, out, arena, *value);
            walk_local_assignment(ctx, arena, *target, *value);
        }
        Stmt::CompoundAssignStmt {
            pos, target, value, ..
        } => {
            walk_assign_target(ctx, out, arena, *target);
            walk_expression(ctx, out, arena, *value);
            let view = ctx.view();
            if find_body_node_type(view.checker, view.body, arena[*target].id())
                == Some(&Type::TStr)
            {
                add_effect(out, "alloc", *pos, "string join");
            }
        }
        Stmt::ExprStmt { expression, .. } => walk_expression(ctx, out, arena, *expression),
        Stmt::ReturnStmt {
            value: Some(returned),
            ..
        } => {
            walk_expression(ctx, out, arena, *returned);
        }
        Stmt::ReturnStmt { value: None, .. }
        | Stmt::BreakStmt { .. }
        | Stmt::ContinueStmt { .. } => {}
        Stmt::IfStmt(data) => {
            let mut current = data.as_ref();
            loop {
                walk_expression(ctx, out, arena, current.condition);
                walk_block(ctx, out, arena, &current.then);
                if let Some(other) = current.or_else {
                    if let Stmt::IfStmt(next) = &arena[other] {
                        current = next.as_ref();
                        continue;
                    }
                    walk_statement(ctx, out, arena, other);
                }
                break;
            }
        }
        Stmt::WhileStmt(data) => {
            walk_expression(ctx, out, arena, data.condition);
            walk_block(ctx, out, arena, &data.body);
        }
        Stmt::CForStmt(data) => {
            if let Some(declaration) = data.init {
                walk_statement(ctx, out, arena, declaration);
            }
            if let Some(loop_condition) = data.condition {
                walk_expression(ctx, out, arena, loop_condition);
            }
            walk_block(ctx, out, arena, &data.body);
            if let Some(step_statement) = data.step {
                walk_statement(ctx, out, arena, step_statement);
            }
        }
        Stmt::ForStmt(data) => {
            walk_expression(ctx, out, arena, data.iterable);
            walk_generator_run(ctx, out, arena, data.iterable);
            if let Some(written) = data.await_pos {
                add_effect(out, "alloc", written, "for await");
            }
            walk_block(ctx, out, arena, &data.body);
        }
        Stmt::YieldStmt(data) => {
            walk_expression(ctx, out, arena, data.value);
            if data.delegate {
                walk_generator_run(ctx, out, arena, data.value);
            }
        }
    }
}

fn walk_local_assignment(
    ctx: &mut EffectWalk<'_>,
    arena: &AstArena,
    target: ExprId,
    value: ExprId,
) {
    let Expr::Ident { id: target_id, .. } = &arena[target] else {
        return;
    };
    let view = ctx.view();
    let BodyRef::Local(local_index) = *read_body_ref(view.checker, view.body, *target_id) else {
        return;
    };
    let Some(set) = value_effects(view, arena, value) else {
        return;
    };
    let key = pack_local(view.body, local_index);
    let mut merged = view
        .find_local(key)
        .cloned()
        .or_else(|| find_type_effects(view, arena, target))
        .unwrap_or_default();
    for effect in set {
        if let Some(existing) = merged.iter_mut().find(|item| item.name == effect.name) {
            *existing = effect;
        } else {
            merged.push(effect);
        }
    }
    ctx.insert_local(key, merged);
}

fn walk_assign_target(
    ctx: &mut EffectWalk<'_>,
    out: &mut Vec<Effect>,
    arena: &AstArena,
    target: ExprId,
) {
    if let Expr::IndexExpr {
        pos,
        target: indexed,
        index,
        ..
    } = &arena[target]
    {
        walk_expression(ctx, out, arena, *indexed);
        walk_expression(ctx, out, arena, *index);
        let view = ctx.view();
        if matches!(
            find_body_node_type(view.checker, view.body, arena[*indexed].id()),
            Some(Type::TMap(_))
        ) {
            add_effect(out, "alloc", *pos, "map update");
        }
        return;
    }
    walk_expression(ctx, out, arena, target);
}

fn record_value(state: &mut EffectState, pos: Pos, expression: ExprId) {
    if state.report
        && let Ok(body_slot) = usize::try_from(state.body)
        && body_slot < state.store_bodies.len()
        && state.store_bodies[body_slot]
    {
        let key = pack_position(state.body, pos);
        if let Some(&slot) = state.values_at.get(&key) {
            state.value_lists[slot].push(expression);
        } else {
            let slot = state.value_lists.len();
            state.values_at.insert(key, slot);
            state.value_lists.push(vec![expression]);
        }
    }
}

fn walk_chain(
    ctx: &mut EffectWalk<'_>,
    out: &mut Vec<Effect>,
    arena: &AstArena,
    expression: ExprId,
) {
    let links = collect_chain(arena, expression);
    for &link in &links {
        ctx.record_value(arena[link].pos(), link);
    }
    if let Some(&last) = links.last()
        && let Some(base) = find_chain_child(arena, last)
    {
        walk_expression(ctx, out, arena, base);
    }
    for link in links.into_iter().rev() {
        match &arena[link] {
            Expr::IndexExpr { index, .. } => walk_expression(ctx, out, arena, *index),
            Expr::BinaryExpr {
                id,
                pos,
                operator,
                right,
                ..
            } => {
                walk_expression(ctx, out, arena, *right);
                let view = ctx.view();
                if operator == "+"
                    && find_body_node_type(view.checker, view.body, *id) == Some(&Type::TStr)
                {
                    add_effect(out, "alloc", *pos, "string +");
                }
            }
            Expr::CallExpr { id, pos, data, .. } => {
                walk_call(ctx, out, arena, *id, *pos, data.callee, &data.arguments);
            }
            _ => {}
        }
    }
}

fn walk_expression(
    ctx: &mut EffectWalk<'_>,
    out: &mut Vec<Effect>,
    arena: &AstArena,
    expression: ExprId,
) {
    if find_chain_child(arena, expression).is_some() {
        walk_chain(ctx, out, arena, expression);
        return;
    }
    ctx.record_value(arena[expression].pos(), expression);
    match &arena[expression] {
        Expr::TemplateLit { pos, parts, .. } => {
            for &part in parts {
                walk_expression(ctx, out, arena, part);
            }
            if parts.len() > 1 {
                add_effect(out, "alloc", *pos, "template string");
            }
        }
        Expr::IsExpr { subject, .. } => walk_expression(ctx, out, arena, *subject),
        Expr::MapLit { pos, data, .. } => {
            for (&key, &value) in data.keys.iter().zip(data.values.iter()) {
                walk_expression(ctx, out, arena, key);
                walk_expression(ctx, out, arena, value);
            }
            add_effect(out, "alloc", *pos, "map literal");
        }
        Expr::AsyncExpr { pos, body, .. } => walk_task(ctx, out, arena, *pos, *body),
        Expr::UnaryExpr { operand, .. } | Expr::AwaitExpr { operand, .. } => {
            walk_expression(ctx, out, arena, *operand);
        }
        Expr::StructLit { id, pos, data, .. } => {
            for field in &data.fields {
                walk_expression(ctx, out, arena, field.value);
            }
            if let Some(base) = data.spread {
                walk_expression(ctx, out, arena, base);
            } else {
                walk_left_out_field_defaults(ctx, out, *id, *pos, &data.fields);
            }
        }
        Expr::ArrayLit {
            id,
            pos,
            elements,
            is_tuple,
        } => {
            for &element in elements {
                walk_expression(ctx, out, arena, element);
            }
            let view = ctx.view();
            let is_fixed = matches!(
                find_body_node_type(view.checker, view.body, *id),
                Some(Type::TFixedArray(_))
            );
            if !is_tuple && !is_fixed {
                add_effect(out, "alloc", *pos, "array literal");
            }
        }
        Expr::MatchExpr { data, .. } => {
            walk_expression(ctx, out, arena, data.subject);
            for arm in &data.arms {
                if let Some(guard) = arm.guard {
                    walk_expression(ctx, out, arena, guard);
                }
                if let Some(arm_body) = arm.body {
                    walk_expression(ctx, out, arena, arm_body);
                }
                if let Some(arm_block) = &arm.block {
                    walk_block(ctx, out, arena, arm_block);
                }
            }
        }
        Expr::BlockExpr { block, .. } => walk_block(ctx, out, arena, block),
        Expr::ArrowExpr { id, data, .. } => {
            let mut inner = Vec::new();
            if let Some(body_expression) = data.body {
                walk_expression(ctx, &mut inner, arena, body_expression);
            }
            if let Some(body_block) = &data.block {
                walk_block(ctx, &mut inner, arena, body_block);
            }
            ctx.insert_arrow(*id, inner);
        }
        _ => {}
    }
}

fn walk_task(
    ctx: &mut EffectWalk<'_>,
    out: &mut Vec<Effect>,
    arena: &AstArena,
    pos: Pos,
    body: ExprId,
) {
    walk_expression(ctx, out, arena, body);
    if let Expr::ArrowExpr { id: arrow_id, .. } = &arena[body] {
        ctx.add_arrow_effect(*arrow_id, "alloc", pos, "async arrow");
        return;
    }
    add_effect(out, "alloc", pos, "async block");
}

fn walk_call(
    ctx: &mut EffectWalk<'_>,
    out: &mut Vec<Effect>,
    arena: &AstArena,
    node_id: NodeId,
    pos: Pos,
    callee: ExprId,
    arguments: &[Arg],
) {
    for argument in arguments {
        walk_expression(ctx, out, arena, argument.value);
    }
    if !ctx.is_reporting() || ctx.unsafe_depth() > 0 {
        walk_call_effects(ctx, out, arena, node_id, pos, callee, arguments);
        return;
    }
    let mut own = Vec::new();
    walk_call_effects(ctx, &mut own, arena, node_id, pos, callee, arguments);
    if has_effect(&own, "unsafe") {
        let mut callee_name = describe_call_target(arena, callee);
        if callee_name.is_empty() {
            callee_name = find_effect(&own, "unsafe").via;
        }
        if callee_name.is_empty() {
            "this call".clone_into(&mut callee_name);
        }
        ctx.report_error(
            pos,
            "E0996",
            &format!("{callee_name} is unsafe; call it inside an `unsafe {{ }}` block"),
        );
    }
    for effect in own {
        add_effect(out, &effect.name, effect.pos, &effect.via);
    }
}

fn walk_filled_defaults(
    ctx: &mut EffectWalk<'_>,
    out: &mut Vec<Effect>,
    node_id: NodeId,
    pos: Pos,
    parameters: &[Param],
    arguments: &[Arg],
) {
    let caller_body = ctx.view().body;
    for index in find_filled_parameters(parameters, arguments) {
        let body = find_call_default_body(ctx.view().checker, caller_body, node_id, index);
        if body < 0 {
            continue;
        }
        if let Some(value) = parameters[index].default {
            let default_arena = Arc::clone(&ctx.view().checker.bodies[body].arena);
            let mut inner = Vec::new();
            ctx.set_body(body);
            walk_expression(ctx, &mut inner, &default_arena, value);
            ctx.set_body(caller_body);
            let via = format!("the default of {}", parameters[index].name);
            for effect in inner {
                add_effect(out, &effect.name, pos, &via);
            }
        }
    }
}

fn find_field_default_key(checker: &Checker, struct_index: i32, field: &str) -> String {
    let info = &checker.structs[struct_index];
    if info.generic >= 0 {
        for declared in &checker.generics[info.generic].fields {
            if declared.name == field && contains_type_parameter(checker, &declared.ty) {
                return crate::check::check::instance_default_key(
                    &Type::TStruct(struct_index),
                    field,
                );
            }
        }
    }
    if info.module.is_empty() {
        format!("default|{}|{field}", info.name)
    } else {
        format!("default|{}.{}|{field}", info.module, info.name)
    }
}

fn walk_left_out_field_defaults(
    ctx: &mut EffectWalk<'_>,
    out: &mut Vec<Effect>,
    node_id: NodeId,
    pos: Pos,
    fields: &[FieldInit],
) {
    let view = ctx.view();
    if let Some(&Type::TStruct(struct_index)) =
        find_body_node_type(view.checker, view.body, node_id)
    {
        walk_struct_defaults(ctx, out, struct_index, pos, fields);
    }
}

fn walk_struct_defaults(
    ctx: &mut EffectWalk<'_>,
    out: &mut Vec<Effect>,
    struct_index: i32,
    pos: Pos,
    fields: &[FieldInit],
) {
    let (literal_body, declared_fields) = {
        let view = ctx.view();
        (view.body, view.checker.structs[struct_index].fields.clone())
    };
    for declared in &declared_fields {
        let Some((default_arena, value)) = declared.default.clone() else {
            continue;
        };
        if fields.iter().any(|field| field.name == declared.name) {
            continue;
        }
        let body = {
            let checker = ctx.view().checker;
            find_body(
                checker,
                &find_field_default_key(checker, struct_index, &declared.name),
            )
        };
        if body < 0 {
            continue;
        }
        let mut inner = Vec::new();
        ctx.set_body(body);
        walk_expression(ctx, &mut inner, &default_arena, value);
        ctx.set_body(literal_body);
        let via = format!("the default of {}", declared.name);
        for effect in inner {
            add_effect(out, &effect.name, pos, &via);
        }
    }
}

fn walk_call_effects(
    ctx: &mut EffectWalk<'_>,
    out: &mut Vec<Effect>,
    arena: &AstArena,
    node_id: NodeId,
    pos: Pos,
    callee: ExprId,
    arguments: &[Arg],
) {
    let (caller_body, body_ref, callee_info) = {
        let view = ctx.view();
        let body_ref = read_body_ref(view.checker, view.body, node_id).clone();
        let callee_info = find_callee(view.checker, view.state, &body_ref);
        (view.body, body_ref, callee_info)
    };
    if let Some(callee_info) = callee_info {
        ctx.push_call(CallEdge {
            body: caller_body,
            call_id: node_id,
            callee: body_ref,
            pos: arena[callee].pos(),
        });
        let parameters = &callee_info.declaration.parameters;
        if leaves_out_defaults(parameters, arguments) {
            let filled = fill_arguments(&callee_info.arena, parameters, arguments);
            walk_filled_defaults(ctx, out, node_id, pos, parameters, arguments);
            let ordered: Vec<&Arg> = filled.iter().collect();
            walk_user_call(ctx, out, arena, pos, &callee_info, &ordered);
            bind_result_effects(ctx, arena, node_id, &callee_info, &ordered);
        } else {
            let ordered = order_arguments(ctx.view().checker, node_id, arguments);
            walk_user_call(ctx, out, arena, pos, &callee_info, &ordered);
            bind_result_effects(ctx, arena, node_id, &callee_info, &ordered);
        }
        return;
    }
    let view = ctx.view();
    match body_ref {
        BodyRef::Builtin(index) => {
            let builtin = &view.checker.registry.functions[index];
            for name in &builtin.effects {
                add_effect(out, name, pos, &builtin.name);
            }
            for &position in &builtin.callbacks {
                if let Ok(slot) = usize::try_from(position)
                    && slot < arguments.len()
                    && let Some(set) = value_effects(view, arena, arguments[slot].value)
                {
                    for effect in set {
                        add_effect(out, &effect.name, pos, &effect.via);
                    }
                }
            }
        }
        BodyRef::Value => {
            if let Some(set) = value_effects(view, arena, callee) {
                for effect in set {
                    add_effect(out, &effect.name, pos, &effect.via);
                }
            }
            if let Some(Type::TFunc(func)) =
                find_body_node_type(view.checker, view.body, arena[callee].id())
                && matches!(func.result, Type::TGenerator(_) | Type::TAsyncGenerator(_))
            {
                add_effect(out, "alloc", pos, "");
            }
            add_value_bound_effects(view, arena, out, pos, callee, arguments);
        }
        BodyRef::Constructor(enum_index, variant) => {
            if !arguments.is_empty()
                && is_heap_enum(view.checker, enum_index)
                && let Ok(variant_slot) = usize::try_from(variant)
            {
                add_effect(
                    out,
                    "alloc",
                    pos,
                    &view.checker.enums[enum_index].variants[variant_slot].name,
                );
            }
        }
        BodyRef::Unresolved => add_trait_call_effects(view.checker, arena, out, pos, callee),
        _ => {}
    }
}

fn add_trait_call_effects(
    checker: &Checker,
    arena: &AstArena,
    out: &mut Vec<Effect>,
    pos: Pos,
    callee: ExprId,
) {
    let Expr::FieldExpr { target, name, .. } = &arena[callee] else {
        return;
    };
    let Expr::Ident {
        name: trait_name, ..
    } = &arena[*target]
    else {
        return;
    };
    let trait_index = lookup_trait(checker, trait_name);
    if trait_index < 0 {
        if trait_name == "Dynamic" && name == "of" {
            add_effect(out, "alloc", pos, "Dynamic.of");
        }
        return;
    }
    let func_index = find_trait_func(checker, trait_index, name);
    let Ok(func_slot) = usize::try_from(func_index) else {
        return;
    };
    let declaration = &checker.traits[trait_index].functions[func_slot].declaration;
    let via = format!("{trait_name}.{name}");
    for effect in &declaration.effects {
        if !contains_name(&declaration.effect_parameters, effect) {
            add_effect(out, effect, pos, &via);
        }
    }
}

fn find_parameter_effects(ty: &Type) -> &[SmolStr] {
    match ty {
        Type::TFunc(func) => &func.effects,
        Type::TGenerator(generator) => &generator.effects,
        Type::TAsyncGenerator(stream) => &stream.effects,
        _ => &[],
    }
}

fn find_parameter_binder(ty: &Type) -> i32 {
    match ty {
        Type::TFunc(func) => func.binder,
        Type::TGenerator(generator) => generator.binder,
        Type::TAsyncGenerator(stream) => stream.binder,
        _ => -1,
    }
}

fn add_value_bound_effects(
    view: EffectView<'_>,
    arena: &AstArena,
    out: &mut Vec<Effect>,
    pos: Pos,
    callee: ExprId,
    arguments: &[Arg],
) {
    let Some(Type::TFunc(func)) = find_body_node_type(view.checker, view.body, arena[callee].id())
    else {
        return;
    };
    for (index, parameter) in func.parameters.iter().enumerate() {
        if index >= arguments.len() {
            continue;
        }
        let parameter_effects = find_parameter_effects(parameter);
        let binder = find_parameter_binder(parameter);
        let Ok(binder_slot) = usize::try_from(binder) else {
            continue;
        };
        let declaration = &view.checker.functions[binder].declaration;
        if let Some(&binder_body) = view
            .state
            .body_index
            .get(&view.state.function_keys[binder_slot])
            && binder_body == view.body
        {
            continue;
        }
        for name in parameter_effects {
            if !contains_name(&declaration.effect_parameters, name)
                || !contains_name(&declaration.effects, name)
            {
                continue;
            }
            if matches!(parameter, Type::TFunc(_)) {
                if let Some(set) = value_effects(view, arena, arguments[index].value) {
                    for passed in set {
                        add_effect(out, &passed.name, pos, &passed.via);
                    }
                }
            } else if let Some(argument_type) =
                find_body_node_type(view.checker, view.body, arena[arguments[index].value].id())
            {
                for passed in generator_effects(view.checker, view.state, argument_type) {
                    add_effect(out, &passed, pos, "");
                }
            }
        }
    }
}

fn find_bound_effects(
    view: EffectView<'_>,
    arena: &AstArena,
    declaration: &FuncDecl,
    arguments: &[&Arg],
    name: &str,
) -> Vec<SmolStr> {
    let mut bound = Vec::new();
    let nowhere = Pos { line: 0, column: 0 };
    for (index, parameter) in declaration.parameters.iter().enumerate() {
        if index >= arguments.len() {
            continue;
        }
        let Some(parameter_type) = &parameter.ty else {
            continue;
        };
        if !contains_name(&parameter_type.effects, name) {
            continue;
        }
        if parameter_type.is_func {
            if let Some(set) = value_effects(view, arena, arguments[index].value) {
                for passed in set {
                    add_effect(&mut bound, &passed.name, nowhere, "");
                }
            }
        } else if let Some(argument_type) =
            find_body_node_type(view.checker, view.body, arena[arguments[index].value].id())
        {
            for passed in generator_effects(view.checker, view.state, argument_type) {
                add_effect(&mut bound, &passed, nowhere, "");
            }
        }
    }
    sort_effect_names(&bound)
}

fn bind_result_effects(
    ctx: &mut EffectWalk<'_>,
    arena: &AstArena,
    node_id: NodeId,
    callee: &Callee,
    arguments: &[&Arg],
) {
    let EffectWalk::Check { checker, state } = ctx else {
        return;
    };
    if checker.bound_call_ids.is_empty() {
        return;
    }
    let slots = find_bound_slots(checker, state.body, node_id);
    let declaration = &callee.declaration;
    let nowhere = Pos { line: 0, column: 0 };
    for slot in slots {
        let mut set = Vec::new();
        let view = EffectView::new(checker, state, state.body);
        for name in &checker.bound_names[slot] {
            if !contains_name(&declaration.effect_parameters, name) {
                add_effect(&mut set, name, nowhere, "");
                continue;
            }
            for passed in find_bound_effects(view, arena, declaration, arguments, name) {
                add_effect(&mut set, &passed, nowhere, "");
            }
        }
        checker.bound_generators[slot] = sort_effect_names(&set);
    }
}

fn find_bound_slots(checker: &Checker, body: i32, node_id: NodeId) -> Vec<i32> {
    let mut slots = Vec::new();
    if let Some(result_type) = find_body_node_type(checker, body, node_id) {
        collect_bound_slots(checker, node_id, result_type, &mut slots);
    }
    slots
}

fn collect_bound_slots(checker: &Checker, node_id: NodeId, ty: &Type, slots: &mut Vec<i32>) {
    match ty {
        Type::TGenerator(generator) => {
            if generator.origin < -1 && checker.bound_call_ids[-2 - generator.origin] == node_id {
                slots.push(-2 - generator.origin);
            }
            collect_bound_slots(checker, node_id, &generator.element, slots);
        }
        Type::TAsyncGenerator(stream) => {
            if stream.origin < -1 && checker.bound_call_ids[-2 - stream.origin] == node_id {
                slots.push(-2 - stream.origin);
            }
            collect_bound_slots(checker, node_id, &stream.element, slots);
        }
        Type::TFunc(func) => {
            if func.binder < -1 && checker.bound_call_ids[-2 - func.binder] == node_id {
                slots.push(-2 - func.binder);
            }
        }
        Type::TArray(element) | Type::TBox(element) | Type::TAsync(element) => {
            collect_bound_slots(checker, node_id, element, slots);
        }
        Type::TFixedArray(pair) => collect_bound_slots(checker, node_id, &pair.0, slots),
        Type::TMap(pair) => {
            collect_bound_slots(checker, node_id, &pair.0, slots);
            collect_bound_slots(checker, node_id, &pair.1, slots);
        }
        Type::TStruct(index) => {
            for argument in &checker.structs[*index].arguments {
                collect_bound_slots(checker, node_id, argument, slots);
            }
        }
        Type::TEnum(index) => {
            for argument in &checker.enums[*index].arguments {
                collect_bound_slots(checker, node_id, argument, slots);
            }
        }
        _ => {}
    }
}

fn walk_user_call(
    ctx: &mut EffectWalk<'_>,
    out: &mut Vec<Effect>,
    arena: &AstArena,
    pos: Pos,
    callee: &Callee,
    arguments: &[&Arg],
) {
    let view = ctx.view();
    let declaration = &callee.declaration;
    let variables = &declaration.effect_parameters;
    for effect in func_effects(view.state, callee) {
        if !contains_name(variables, &effect.name) {
            add_effect(out, &effect.name, pos, &callee.label);
            continue;
        }
        for passed in find_bound_effects(view, arena, declaration, arguments, &effect.name) {
            add_effect(out, &passed, pos, &callee.label);
        }
    }

    if !declaration.exported {
        for (index, parameter) in declaration.parameters.iter().enumerate() {
            if index >= arguments.len() {
                continue;
            }
            if let Some(parameter_type) = &parameter.ty
                && parameter_type.is_func
                && parameter_type.effects.is_empty()
                && let Some(set) = value_effects(view, arena, arguments[index].value)
            {
                for passed in set {
                    add_effect(out, &passed.name, pos, &passed.via);
                }
            }
        }
    }
    if !ctx.is_reporting() {
        return;
    }

    let mut errors = Vec::new();
    for (index, param) in declaration.parameters.iter().enumerate() {
        if index >= arguments.len() {
            continue;
        }
        let Some(parameter_type) = &param.ty else {
            continue;
        };
        if !parameter_type.is_func {
            continue;
        }
        let parameter_effects = &parameter_type.effects;
        let has_variable = parameter_effects
            .iter()
            .any(|name| contains_name(variables, name));
        if has_variable || (!declaration.exported && parameter_effects.is_empty()) {
            continue;
        }
        let mut extra = Vec::new();
        if let Some(set) = value_effects(view, arena, arguments[index].value) {
            for name in sort_effect_names(&set) {
                if !contains_name(parameter_effects, &name) {
                    extra.push(name);
                }
            }
        }
        if !extra.is_empty() {
            let argument_pos = arena[arguments[index].value].pos();
            let quoted: Vec<&str> = extra.iter().map(SmolStr::as_str).collect();
            let quoted = quoted.join("`, `");
            let listed = write_type_effects(&extra);
            errors.push((
                argument_pos,
                format!(
                    "the argument for `{}` of `{}` uses `{quoted}`, but its function type does not declare it; write `uses {listed}` in the type, or `uses E` with `<effect E>` on `{}`",
                    param.name, declaration.name, declaration.name
                ),
            ));
        }
    }
    for (argument_pos, message) in errors {
        ctx.report_error(argument_pos, "E0803", &message);
    }
}

/// Returns the sorted effect names inferred for `body_ref`, if known
#[must_use]
pub fn find_ref_effects(
    checker: &Checker,
    state: &EffectState,
    body_ref: &BodyRef,
) -> Option<Vec<SmolStr>> {
    find_callee(checker, state, body_ref)
        .map(|callee| sort_effect_names(&func_effects(state, &callee)))
}

/// Returns the sorted effect names inferred for an arrow function node
#[must_use]
pub fn find_arrow_effects(state: &EffectState, node_id: NodeId) -> Option<Vec<SmolStr>> {
    state
        .arrows
        .get(&node_id)
        .map(|found| sort_effect_names(found))
}

/// Queries the sorted effect names produced by evaluating `expression` inside `body_index`
#[must_use]
pub fn find_expression_effects(
    checker: &Checker,
    state: &EffectState,
    body_index: i32,
    arena: &AstArena,
    expression: ExprId,
) -> Vec<SmolStr> {
    let mut ctx = EffectWalk::Query {
        checker,
        scratch: EffectScratch {
            state,
            body: body_index,
            locals: Map::default(),
            sources: Map::default(),
            arrows: Map::default(),
        },
    };
    let mut out = Vec::new();
    walk_expression(&mut ctx, &mut out, arena, expression);
    sort_effect_names(&out)
}

/// Formats inferred function and impl effects as lines for snapshot dumps
#[must_use]
pub fn dump(checker: &Checker, state: &EffectState) -> String {
    use std::fmt::Write as _;

    let mut out = String::new();
    for index in 0..checker.bodies.len() {
        let body = &checker.bodies[index];
        if !body.type_arguments.is_empty() || (body.kind != "func" && body.kind != "impl") {
            continue;
        }
        if let BodyRoot::RootFunc(declaration) = &body.root
            && let Ok(slot) = usize::try_from(index)
        {
            let callee = Callee {
                declaration: Arc::clone(declaration),
                arena: Arc::clone(&body.arena),
                key: state.body_keys[slot],
                label: declaration.name.as_str().to_owned(),
            };
            let names = sort_effect_names(&func_effects(state, &callee));
            let text = if names.is_empty() {
                "-".to_owned()
            } else {
                let parts: Vec<&str> = names.iter().map(SmolStr::as_str).collect();
                parts.join(",")
            };
            let _ = writeln!(
                out,
                "effects module={} {} {} {text}",
                quote_dump(&body.module),
                body.kind,
                body.name
            );
        }
    }
    out
}
