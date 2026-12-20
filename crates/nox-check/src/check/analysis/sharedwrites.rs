//! Copy-on-write sharing conflict detection and fixes (E0971, E0978) (`check/sharedwrites.nra`)

use std::fmt::Write as _;
use std::sync::Arc;

use nox_syntax::arena::{AstArena, ExprId, PatId, StmtId};
use nox_syntax::ast::{
    Arg, Block, Expr, FieldInit, NodeId, Param, Pos, Stmt, collect_chain, find_chain_child,
};
use nox_syntax::fixes::{Fix, create_fix, insert_at};
use nox_syntax::lexer::POSITION_LIMIT;
use smol_str::SmolStr;

use crate::check::analysis::find_body_declared_local;
use crate::check::analysis::sharedresults::{find_expression_start, find_shared_argument};
use crate::check::check::{
    BodyRef, BodyRoot, Checker, collect_pattern_locals, get_node_type, get_ref, report_error_fix,
};
use crate::check::slotstores::{SlotStore, find_slot_store, is_slot_handle};
use crate::collections::{Map, Set};
use crate::std::stdcopy::{can_share_type, is_copy_call, is_copy_tracked};
use crate::types::Type;

#[derive(Clone, Copy, Debug)]
struct Place {
    root: i32,
    id: usize,
    text: usize,
}

#[derive(Default)]
struct PartTable {
    part_ids: Map<String, usize>,
    field_parts: Map<SmolStr, usize>,
    part_kinds: Vec<u8>,
    part_pieces: Vec<usize>,
    piece_ids: Map<String, usize>,
    piece_texts: Vec<String>,
    index_pieces: Map<String, usize>,
    share_answers: Map<i32, bool>,
}

struct PlaceTable {
    roots: Vec<i32>,
    parents: Vec<i32>,
    parts: Vec<i32>,
    depths: Vec<i32>,
    constant_places: Map<i32, usize>,
    child_places: Map<i64, usize>,
    part_table: PartTable,
    text_parents: Vec<i32>,
    text_pieces: Vec<i32>,
    text_children: Map<i64, usize>,
}

#[derive(Clone, Debug)]
struct ValueShare {
    suffix: String,
    place: Place,
    tracked: bool,
}

#[derive(Clone, Copy, Debug)]
struct SharePair {
    first: Place,
    second: Place,
    origin: i32,
    tracked: bool,
}

#[derive(Clone, Copy, Debug)]
struct PendingWrite {
    site: usize,
    hit: Place,
    other: Place,
    origin: i32,
}

#[derive(Clone)]
struct FlowState {
    pairs: Vec<SharePair>,
    pair_keys: Set<i64>,
    pending: Vec<PendingWrite>,
    reachable: bool,
}

#[derive(Clone)]
struct WriteSite {
    pos: Pos,
    end: Pos,
    kind: u8,
    place: usize,
    operator: SmolStr,
    callee: Option<ExprId>,
    more: bool,
}

#[derive(Clone, Copy)]
enum LiveReason {
    LaterUse(i32),
    ScopeEnd(i32),
    Parameter,
    Captured,
    Cell,
    Constant,
    Loop,
}

#[derive(Clone, Copy)]
struct FoundWrite {
    site: usize,
    hit: Place,
    other: Place,
    reason: LiveReason,
    origin: i32,
}

struct FoundRename {
    pos: Pos,
    fixes: Vec<Fix>,
    message: String,
}

struct WriteWalk {
    places: PlaceTable,
    origins: Vec<ExprId>,
    state: FlowState,
    sites: Vec<WriteSite>,
    site_index: Map<i64, usize>,
    reported: Set<usize>,
    found: Vec<FoundWrite>,
    break_state: FlowState,
    continue_state: FlowState,
    in_block_value: bool,
    block_shares: Vec<ValueShare>,
    block_exit: FlowState,
    arrow_depth: i32,
    local_depths: Map<i32, i32>,
    hidden_loops: Map<i32, Vec<ValueShare>>,
    references: Map<i32, Place>,
    loop_held: Vec<Place>,
    scope_ends: Vec<i32>,
    held_writes: Vec<FoundWrite>,
    renames: Vec<FoundRename>,
    rename_positions: Set<i64>,
    walked_ahead: Map<NodeId, Vec<ValueShare>>,
}

const WRITE_ASSIGN: u8 = 0;
const WRITE_CONTAINER: u8 = 1;
const WRITE_DEEP: u8 = 2;

const SITE_ASSIGN: u8 = 0;
const SITE_COMPOUND: u8 = 1;
const SITE_CALL: u8 = 2;
const SITE_ARROW: u8 = 3;
const SITE_KINDS: i64 = 4;

const PAIR_LIMIT: usize = 4000;

const PART_FIELD: u8 = 0;
const PART_ANY: u8 = 1;
const PART_INDEX: u8 = 2;

const PART_STRIDE: i64 = 1_048_576;
const POSITION_STRIDE: i64 = POSITION_LIMIT as i64;
const PAIR_STRIDE: i64 = 4_294_967_296;

/// Reports writes to shared mutable state across threads, tasks, or aliases
pub fn report_shared_writes(checker: &mut Checker) {
    let saved_body = checker.body;
    let saved_scope = checker.current;
    let mut error_places: Map<String, Vec<Pos>> = Map::default();
    for error in &checker.errors {
        error_places
            .entry(error.file.clone())
            .or_default()
            .push(error.pos);
    }
    let mut walk = create_walk();
    let mut last_module = SmolStr::default();
    let mut last_scope: i32 = -1;
    let mut has_last_module = false;

    for index in 0..checker.bodies.len() {
        let body_info = &checker.bodies[index];
        if !body_info.type_arguments.is_empty() {
            continue;
        }
        let kind = body_info.kind.clone();
        let root = body_info.root.clone();
        let module = body_info.module.clone();
        let arena = Arc::clone(&body_info.arena);
        let (parameters, walked): (&[Param], &Block) = match &root {
            BodyRoot::RootFunc(declaration) if kind == "func" || kind == "impl" => {
                let Some(body) = &declaration.body else {
                    continue;
                };
                (&declaration.parameters, body)
            }
            BodyRoot::RootBlock(_, block) if kind == "test" => (&[], block),
            _ => continue,
        };
        if !can_write_in_block(&arena, walked) {
            continue;
        }
        if !has_last_module || module != last_module {
            last_module = module;
            has_last_module = true;
            last_scope = checker.scope_index.get(&last_module).copied().unwrap_or(-1);
        }
        if last_scope < 0 || !checker.scopes[last_scope].is_source {
            continue;
        }
        checker.body = index;
        checker.current = last_scope;
        start_body(checker, &mut walk);
        for parameter in parameters {
            note_declared(checker, &mut walk, parameter.id);
        }
        walk_block(checker, &arena, &mut walk, walked);
        report_found(checker, &arena, &walk, &error_places);
    }
    checker.body = saved_body;
    checker.current = saved_scope;
}

fn has_error_inside(error_places: &Map<String, Vec<Pos>>, file: &str, site: &WriteSite) -> bool {
    error_places
        .get(file)
        .is_some_and(|positions| positions.iter().any(|&pos| is_inside_site(site, pos)))
}

const fn is_inside_site(site: &WriteSite, pos: Pos) -> bool {
    if pos.line < site.pos.line || (pos.line == site.pos.line && pos.column < site.pos.column) {
        return false;
    }
    pos.line < site.end.line || (pos.line == site.end.line && pos.column <= site.end.column)
}

fn find_place_end(arena: &AstArena, expression: ExprId) -> Pos {
    let mut name_width = 0_i32;
    let mut base = expression;
    while let Expr::FieldExpr { target, name, .. } = &arena[base] {
        name_width += 1 + i32::try_from(name.chars().count()).unwrap_or(0);
        base = *target;
    }
    let base_end = find_base_end(arena, base);
    Pos {
        line: base_end.line,
        column: base_end.column + name_width,
    }
}

fn find_base_end(arena: &AstArena, expression: ExprId) -> Pos {
    match &arena[expression] {
        Expr::Ident { pos, name, .. } => Pos {
            line: pos.line,
            column: pos.column + i32::try_from(name.chars().count()).unwrap_or(0),
        },
        Expr::IntLit { pos, text, .. } => Pos {
            line: pos.line,
            column: pos.column + i32::try_from(text.chars().count()).unwrap_or(0),
        },
        Expr::IndexExpr { index, .. } => {
            let index_end = find_place_end(arena, *index);
            Pos {
                line: index_end.line,
                column: index_end.column + 1,
            }
        }
        _ => find_expression_start(arena, expression),
    }
}

fn create_dead_state() -> FlowState {
    FlowState {
        pairs: Vec::new(),
        pair_keys: Set::default(),
        pending: Vec::new(),
        reachable: false,
    }
}

fn create_live_state() -> FlowState {
    FlowState {
        pairs: Vec::new(),
        pair_keys: Set::default(),
        pending: Vec::new(),
        reachable: true,
    }
}

fn create_walk() -> WriteWalk {
    WriteWalk {
        places: PlaceTable {
            roots: Vec::new(),
            parents: Vec::new(),
            parts: Vec::new(),
            depths: Vec::new(),
            constant_places: Map::default(),
            child_places: Map::default(),
            part_table: PartTable::default(),
            text_parents: Vec::new(),
            text_pieces: Vec::new(),
            text_children: Map::default(),
        },
        origins: Vec::new(),
        state: create_live_state(),
        sites: Vec::new(),
        site_index: Map::default(),
        reported: Set::default(),
        found: Vec::new(),
        break_state: create_dead_state(),
        continue_state: create_dead_state(),
        in_block_value: false,
        block_shares: Vec::new(),
        block_exit: create_dead_state(),
        arrow_depth: 0,
        local_depths: Map::default(),
        hidden_loops: Map::default(),
        references: Map::default(),
        loop_held: Vec::new(),
        scope_ends: Vec::new(),
        held_writes: Vec::new(),
        renames: Vec::new(),
        rename_positions: Set::default(),
        walked_ahead: Map::default(),
    }
}

fn start_body(checker: &Checker, walk: &mut WriteWalk) {
    let local_count = checker.bodies[checker.body].locals.0.len();
    walk.places.roots = (0..i32::try_from(local_count).unwrap_or(0)).collect();
    walk.places.parents = vec![-1; local_count];
    walk.places.parts = vec![-1; local_count];
    walk.places.depths = vec![0; local_count];
    walk.places.text_parents = vec![-1; local_count];
    walk.places.text_pieces = vec![-1; local_count];
    walk.scope_ends = vec![-1; local_count];
    walk.state = create_live_state();
    walk.in_block_value = false;
    walk.arrow_depth = 0;
    walk.places.constant_places.clear();
    walk.places.child_places.clear();
    walk.places.text_children.clear();
    walk.origins.clear();
    walk.sites.clear();
    walk.site_index.clear();
    walk.reported.clear();
    walk.found.clear();
    walk.held_writes.clear();
    walk.renames.clear();
    walk.rename_positions.clear();
    if !is_empty_dead_state(&walk.break_state) {
        walk.break_state = create_dead_state();
    }
    if !is_empty_dead_state(&walk.continue_state) {
        walk.continue_state = create_dead_state();
    }
    if !is_empty_dead_state(&walk.block_exit) {
        walk.block_exit = create_dead_state();
    }
    walk.block_shares.clear();
    walk.local_depths.clear();
    walk.hidden_loops.clear();
    walk.references.clear();
    walk.loop_held.clear();
    walk.walked_ahead.clear();
}

fn is_empty_dead_state(state: &FlowState) -> bool {
    !state.reachable
        && state.pairs.is_empty()
        && state.pending.is_empty()
        && state.pair_keys.is_empty()
}

fn find_part(places: &mut PlaceTable, key: &str) -> usize {
    if let Some(&known) = places.part_table.part_ids.get(key) {
        return known;
    }
    let mut kind = PART_FIELD;
    let mut owned_text = None;
    if key == "[]" {
        kind = PART_ANY;
    } else if let Some(rest) = key.strip_prefix("[=") {
        kind = PART_INDEX;
        owned_text = Some(format!("[{rest}"));
    }
    let text = owned_text.as_deref().unwrap_or(key);
    let part = places.part_table.part_kinds.len();
    let piece = find_piece(places, text);
    places.part_table.part_kinds.push(kind);
    places.part_table.part_pieces.push(piece);
    places.part_table.part_ids.insert(key.to_owned(), part);
    part
}

fn find_field_part(places: &mut PlaceTable, name: &str) -> usize {
    if let Some(&known) = places.part_table.field_parts.get(name) {
        return known;
    }
    let part = find_part(places, &format!(".{name}"));
    places
        .part_table
        .field_parts
        .insert(SmolStr::new(name), part);
    part
}

fn find_constant_place(places: &mut PlaceTable, root: i32) -> usize {
    if let Some(&known) = places.constant_places.get(&root) {
        return known;
    }
    let id = places.roots.len();
    places.roots.push(root);
    places.parents.push(-1);
    places.parts.push(-1);
    places.depths.push(0);
    places.constant_places.insert(root, id);
    id
}

fn find_child_place(places: &mut PlaceTable, parent: usize, part: usize) -> usize {
    let key = i64::try_from(parent).unwrap_or(0) * PART_STRIDE + i64::try_from(part).unwrap_or(0);
    if let Some(&known) = places.child_places.get(&key) {
        return known;
    }
    let id = places.roots.len();
    let root = places.roots[parent];
    let depth = places.depths[parent] + 1;
    places.roots.push(root);
    places.parents.push(i32::try_from(parent).unwrap_or(-1));
    places.parts.push(i32::try_from(part).unwrap_or(-1));
    places.depths.push(depth);
    places.child_places.insert(key, id);
    id
}

fn find_piece(places: &mut PlaceTable, text: &str) -> usize {
    if let Some(&known) = places.part_table.piece_ids.get(text) {
        return known;
    }
    let piece = places.part_table.piece_texts.len();
    places.part_table.piece_texts.push(text.to_owned());
    places.part_table.piece_ids.insert(text.to_owned(), piece);
    piece
}

fn find_text(places: &mut PlaceTable, parent: usize, piece: usize) -> usize {
    let key =
        (i64::try_from(parent).unwrap_or(0) + 1) * PART_STRIDE + i64::try_from(piece).unwrap_or(0);
    if let Some(&known) = places.text_children.get(&key) {
        return known;
    }
    let text = places.text_parents.len();
    places
        .text_parents
        .push(i32::try_from(parent).unwrap_or(-1));
    places.text_pieces.push(i32::try_from(piece).unwrap_or(-1));
    places.text_children.insert(key, text);
    text
}

fn find_name_text(places: &mut PlaceTable, name: &str) -> usize {
    let piece = find_piece(places, name);
    let key = i64::try_from(piece).unwrap_or(0);
    if let Some(&known) = places.text_children.get(&key) {
        return known;
    }
    let text = places.text_parents.len();
    places.text_parents.push(-1);
    places.text_pieces.push(i32::try_from(piece).unwrap_or(-1));
    places.text_children.insert(key, text);
    text
}

fn write_text(checker: &Checker, places: &PlaceTable, text: usize) -> String {
    let mut chain = Vec::new();
    let mut current = i32::try_from(text).unwrap_or(-1);
    while let Ok(slot) = usize::try_from(current)
        && slot < places.text_parents.len()
    {
        chain.push(slot);
        current = places.text_parents[slot];
    }
    let mut out = String::new();
    let locals = &checker.bodies[checker.body].locals.0;
    for slot in chain.into_iter().rev() {
        let piece = places.text_pieces[slot];
        if let Ok(piece_slot) = usize::try_from(piece) {
            out.push_str(&places.part_table.piece_texts[piece_slot]);
        } else {
            out.push_str(&locals[slot].name);
        }
    }
    out
}

fn is_under(places: &PlaceTable, key: usize, base: usize) -> bool {
    if key == base {
        return true;
    }
    if places.roots[key] != places.roots[base] {
        return false;
    }
    let base_depth = places.depths[base];
    if places.depths[key] < base_depth {
        return false;
    }
    let mut key_place = key;
    while places.depths[key_place] > base_depth {
        let Ok(parent) = usize::try_from(places.parents[key_place]) else {
            return false;
        };
        key_place = parent;
    }
    let mut base_place = base;
    while key_place != base_place {
        if !is_same_part(places, places.parts[key_place], places.parts[base_place]) {
            return false;
        }
        let (Ok(kp), Ok(bp)) = (
            usize::try_from(places.parents[key_place]),
            usize::try_from(places.parents[base_place]),
        ) else {
            return false;
        };
        key_place = kp;
        base_place = bp;
    }
    true
}

fn is_strictly_under(places: &PlaceTable, key: usize, base: usize) -> bool {
    places.depths[key] > places.depths[base] && is_under(places, key, base)
}

fn is_same_part(places: &PlaceTable, left: i32, right: i32) -> bool {
    if left == right {
        return true;
    }
    let (Ok(left_slot), Ok(right_slot)) = (usize::try_from(left), usize::try_from(right)) else {
        return false;
    };
    let left_kind = places.part_table.part_kinds[left_slot];
    let right_kind = places.part_table.part_kinds[right_slot];
    if left_kind == PART_ANY {
        return right_kind != PART_FIELD;
    }
    if right_kind == PART_ANY {
        return left_kind != PART_FIELD;
    }
    false
}

fn overlaps(places: &PlaceTable, left: usize, right: usize) -> bool {
    is_under(places, left, right) || is_under(places, right, left)
}

fn extend_by_part(places: &mut PlaceTable, place: Place, part: usize) -> Place {
    let id = find_child_place(places, place.id, part);
    let piece = places.part_table.part_pieces[part];
    let text = find_text(places, place.text, piece);
    Place {
        root: place.root,
        id,
        text,
    }
}

fn extend_place(places: &mut PlaceTable, place: Place, suffix: &str) -> Place {
    if suffix.is_empty() {
        return place;
    }
    let mut extended = place;
    let bytes = suffix.as_bytes();
    let mut start = 0;
    for index in 1..=bytes.len() {
        if index < bytes.len() && bytes[index] != b'.' && bytes[index] != b'[' {
            continue;
        }
        let part = find_part(places, &suffix[start..index]);
        extended = extend_by_part(places, extended, part);
        start = index;
    }
    extended
}

fn extend_place_by_rest(places: &mut PlaceTable, place: Place, key: usize, base: usize) -> Place {
    let mut rest = Vec::new();
    let mut current = key;
    while places.depths[current] > places.depths[base] {
        if let Ok(part) = usize::try_from(places.parts[current]) {
            rest.push(part);
        }
        let Ok(parent) = usize::try_from(places.parents[current]) else {
            break;
        };
        current = parent;
    }
    let mut extended = place;
    for part in rest.into_iter().rev() {
        extended = extend_by_part(places, extended, part);
    }
    extended
}

fn create_local_place(local: i32) -> Place {
    let slot = usize::try_from(local).unwrap_or(0);
    Place {
        root: local,
        id: slot,
        text: slot,
    }
}

fn find_local_ref(checker: &Checker, node_id: NodeId) -> i32 {
    if let BodyRef::Local(local) = *get_ref(checker, node_id) {
        local
    } else {
        -1
    }
}

fn find_named_place(walk: &mut WriteWalk, body_ref: &BodyRef, name: &str) -> Option<Place> {
    match *body_ref {
        BodyRef::Local(local) => {
            if let Some(&element) = walk.references.get(&local) {
                return Some(Place {
                    root: element.root,
                    id: element.id,
                    text: usize::try_from(local).unwrap_or(0),
                });
            }
            if walk.hidden_loops.contains_key(&local) {
                return None;
            }
            Some(create_local_place(local))
        }
        BodyRef::Const(index) => {
            let root = -2 - index;
            let id = find_constant_place(&mut walk.places, root);
            let text = find_name_text(&mut walk.places, name);
            Some(Place { root, id, text })
        }
        _ => None,
    }
}

fn find_place(
    checker: &Checker,
    arena: &AstArena,
    walk: &mut WriteWalk,
    expression: ExprId,
) -> Option<Place> {
    let mut parts = Vec::new();
    let mut current = expression;
    while let Expr::FieldExpr { target, .. } | Expr::IndexExpr { target, .. } = &arena[current] {
        parts.push(current);
        current = *target;
    }
    let Expr::Ident { id, name, .. } = &arena[current] else {
        return None;
    };
    let mut found = find_named_place(walk, get_ref(checker, *id), name)?;
    for part_expr in parts.into_iter().rev() {
        match &arena[part_expr] {
            Expr::FieldExpr { name, .. } => {
                let part = find_field_part(&mut walk.places, name);
                found = extend_by_part(&mut walk.places, found, part);
            }
            Expr::IndexExpr { index, .. } => {
                let part = find_part(&mut walk.places, &write_index_key(arena, *index));
                let piece = find_index_piece(arena, &mut walk.places, *index);
                let id = find_child_place(&mut walk.places, found.id, part);
                let text = find_text(&mut walk.places, found.text, piece);
                found = Place {
                    root: found.root,
                    id,
                    text,
                };
            }
            _ => {}
        }
    }
    Some(found)
}

fn find_index_piece(arena: &AstArena, places: &mut PlaceTable, index: ExprId) -> usize {
    let written = write_index_text(arena, index);
    if let Some(&known) = places.part_table.index_pieces.get(&written) {
        return known;
    }
    let piece = find_piece(places, &format!("[{written}]"));
    places.part_table.index_pieces.insert(written, piece);
    piece
}

fn write_index_key(arena: &AstArena, index: ExprId) -> String {
    if let Expr::IntLit { text, .. } = &arena[index]
        && let Ok(value) = text.parse::<i64>()
    {
        return format!("[={value}]");
    }
    "[]".to_owned()
}

fn write_index_text(arena: &AstArena, index: ExprId) -> String {
    let mut names = Vec::new();
    let mut current = index;
    let mut text = "...".to_owned();
    loop {
        match &arena[current] {
            Expr::Ident { name, .. } => {
                name.as_str().clone_into(&mut text);
                break;
            }
            Expr::IntLit { text: literal, .. } => {
                literal.as_str().clone_into(&mut text);
                break;
            }
            Expr::StringLit { value, .. } => {
                text = format!("\"{value}\"");
                break;
            }
            Expr::FieldExpr { target, name, .. } => {
                names.push(name.as_str());
                current = *target;
            }
            _ => break,
        }
    }
    for name in names.into_iter().rev() {
        let _ = write!(text, ".{name}");
    }
    text
}

fn write_callee_text(arena: &AstArena, callee: ExprId) -> String {
    let mut names = Vec::new();
    let mut current = callee;
    let mut text = "the call".to_owned();
    loop {
        match &arena[current] {
            Expr::Ident { name, .. } => {
                name.as_str().clone_into(&mut text);
                break;
            }
            Expr::FieldExpr { target, name, .. } => {
                names.push(name.as_str());
                current = *target;
            }
            _ => break,
        }
    }
    for name in names.into_iter().rev() {
        let _ = write!(text, ".{name}");
    }
    text
}

fn make_pair_key(first: usize, second: usize) -> i64 {
    let lhs = i64::try_from(first).unwrap_or(i64::MAX);
    let rhs = i64::try_from(second).unwrap_or(i64::MAX);
    if first < second {
        lhs * PAIR_STRIDE + rhs
    } else {
        rhs * PAIR_STRIDE + lhs
    }
}

fn has_pending(pending: &[PendingWrite], site: usize, other: usize) -> bool {
    pending
        .iter()
        .any(|write| write.site == site && write.other.id == other)
}

fn merge_into(into: &mut FlowState, other: &FlowState) {
    if !other.reachable {
        return;
    }
    if !into.reachable {
        into.pairs.clone_from(&other.pairs);
        into.pair_keys.clone_from(&other.pair_keys);
        into.pending.clone_from(&other.pending);
        into.reachable = true;
        return;
    }
    for &pair in &other.pairs {
        if into
            .pair_keys
            .insert(make_pair_key(pair.first.id, pair.second.id))
        {
            into.pairs.push(pair);
        }
    }
    for &write in &other.pending {
        if !has_pending(&into.pending, write.site, write.other.id) {
            into.pending.push(write);
        }
    }
}

const fn measure_state(state: &FlowState) -> usize {
    state.pairs.len() + state.pending.len()
}

fn add_origin(walk: &mut WriteWalk, origin: Option<ExprId>) -> i32 {
    if let Some(value) = origin {
        walk.origins.push(value);
        return i32::try_from(walk.origins.len() - 1).unwrap_or(-1);
    }
    -1
}

fn push_pair(walk: &mut WriteWalk, first: Place, second: Place, origin: i32, tracked: bool) {
    if first.root == second.root || walk.state.pairs.len() >= PAIR_LIMIT {
        return;
    }
    let key = make_pair_key(first.id, second.id);
    if !walk.state.pair_keys.insert(key) {
        return;
    }
    walk.state.pairs.push(SharePair {
        first,
        second,
        origin,
        tracked,
    });
}

fn add_pair(walk: &mut WriteWalk, name: Place, source: Place, origin: i32, tracked: bool) {
    let count = walk.state.pairs.len();
    for index in 0..count {
        let pair = walk.state.pairs[index];
        if pair.first.root != source.root && pair.second.root != source.root {
            continue;
        }
        add_chained(
            walk,
            name,
            source,
            pair.first,
            pair.second,
            origin,
            tracked,
            pair.tracked,
        );
        add_chained(
            walk,
            name,
            source,
            pair.second,
            pair.first,
            origin,
            tracked,
            pair.tracked,
        );
    }
    push_pair(walk, name, source, origin, tracked);
}

#[expect(
    clippy::too_many_arguments,
    reason = "faithful port of addChained parameters"
)]
fn add_chained(
    walk: &mut WriteWalk,
    name: Place,
    source: Place,
    side: Place,
    other: Place,
    origin: i32,
    tracked: bool,
    side_tracked: bool,
) {
    if is_under(&walk.places, source.id, side.id) {
        let extended = extend_place_by_rest(&mut walk.places, other, source.id, side.id);
        push_pair(walk, name, extended, origin, tracked);
    } else if is_strictly_under(&walk.places, side.id, source.id) {
        let extended = extend_place_by_rest(&mut walk.places, name, side.id, source.id);
        push_pair(walk, extended, other, origin, side_tracked);
    }
}

fn has_root_pair(pairs: &[SharePair], root: i32) -> bool {
    pairs
        .iter()
        .any(|pair| pair.first.root == root || pair.second.root == root)
}

fn has_root_pending(pending: &[PendingWrite], root: i32) -> bool {
    pending.iter().any(|write| write.other.root == root)
}

fn forget_root(walk: &mut WriteWalk, local: i32) {
    if has_root_pair(&walk.state.pairs, local) {
        let mut pairs = Vec::with_capacity(walk.state.pairs.len());
        for pair in walk.state.pairs.drain(..) {
            if pair.first.root != local && pair.second.root != local {
                pairs.push(pair);
            } else {
                walk.state
                    .pair_keys
                    .shift_remove(&make_pair_key(pair.first.id, pair.second.id));
            }
        }
        walk.state.pairs = pairs;
    }
    if has_root_pending(&walk.state.pending, local) {
        walk.state.pending.retain(|write| write.other.root != local);
    }
}

fn note_declared(checker: &Checker, walk: &mut WriteWalk, node_id: NodeId) {
    let local = find_body_declared_local(checker, checker.body, node_id);
    if local >= 0 {
        declare_local(walk, local);
    }
}

fn declare_local(walk: &mut WriteWalk, local: i32) {
    walk.local_depths.insert(local, walk.arrow_depth);
    forget_root(walk, local);
}

fn can_hold_shared(checker: &Checker, walk: &mut WriteWalk, ty: &Type) -> bool {
    if matches!(ty, Type::TFunc(_)) {
        return true;
    }
    can_share_known(checker, walk, ty)
}

fn can_share_known(checker: &Checker, walk: &mut WriteWalk, ty: &Type) -> bool {
    if matches!(ty, Type::TDynamic(_)) {
        return true;
    }
    if let Type::TEnum(index) = *ty {
        if let Some(&known) = walk.places.part_table.share_answers.get(&index) {
            return known;
        }
        let answer = can_share_type(checker, ty);
        walk.places.part_table.share_answers.insert(index, answer);
        return answer;
    }
    is_copy_tracked(checker, ty)
}

fn bind_shares(
    checker: &Checker,
    walk: &mut WriteWalk,
    local: i32,
    shares: &[ValueShare],
    origin: Option<ExprId>,
) {
    if shares.is_empty() {
        return;
    }
    let local_type = checker.bodies[checker.body].locals[local]
        .local_type
        .clone();
    if !can_hold_shared(checker, walk, &local_type) {
        return;
    }
    let name = create_local_place(local);
    let origin_index = add_origin(walk, origin);
    let is_tracked = is_copy_tracked(checker, &local_type);
    for share in shares {
        let tracked = if share.suffix.is_empty() {
            is_tracked
        } else {
            share.tracked
        };
        let extended = extend_place(&mut walk.places, name, &share.suffix);
        add_pair(walk, extended, share.place, origin_index, tracked);
    }
}

fn bind_pattern(
    checker: &Checker,
    arena: &AstArena,
    walk: &mut WriteWalk,
    pattern: PatId,
    shares: &[ValueShare],
    origin: Option<ExprId>,
) {
    let mut locals = Vec::new();
    collect_pattern_locals(checker, arena, pattern, &mut locals);
    for local in locals {
        declare_local(walk, local);
        let whole: Vec<ValueShare> = shares
            .iter()
            .map(|share| ValueShare {
                suffix: String::new(),
                place: share.place,
                tracked: true,
            })
            .collect();
        bind_shares(checker, walk, local, &whole, origin);
    }
}

fn is_cell_type(checker: &Checker, ty: &Type) -> bool {
    if let Type::TStruct(index) = ty {
        let info = &checker.structs[*index];
        info.name == "Cell" && info.module == "std/cell"
    } else {
        false
    }
}

fn find_live_reason(checker: &Checker, walk: &WriteWalk, root: i32) -> Option<LiveReason> {
    if root < 0 {
        return Some(LiveReason::Constant);
    }
    let info = &checker.bodies[checker.body].locals[root];
    if info.param {
        return Some(LiveReason::Parameter);
    }
    let depth = walk.local_depths.get(&root).copied().unwrap_or(0);
    if depth < walk.arrow_depth {
        return Some(LiveReason::Captured);
    }
    if is_cell_type(checker, &info.local_type) || is_slot_handle(checker, &info.local_type) {
        return Some(LiveReason::Cell);
    }
    None
}

fn add_site(walk: &mut WriteWalk, site: WriteSite) -> usize {
    let position = i64::from(site.pos.line) * POSITION_STRIDE + i64::from(site.pos.column);
    let key = (position * PART_STRIDE + i64::try_from(site.place).unwrap_or(0)) * SITE_KINDS
        + i64::from(site.kind);
    if let Some(&known) = walk.site_index.get(&key) {
        return known;
    }
    walk.sites.push(site);
    let index = walk.sites.len() - 1;
    walk.site_index.insert(key, index);
    index
}

fn record_found(
    walk: &mut WriteWalk,
    site: usize,
    hit: Place,
    other: Place,
    reason: LiveReason,
    origin: i32,
) {
    if !walk.reported.insert(site) {
        return;
    }
    walk.found.push(FoundWrite {
        site,
        hit,
        other,
        reason,
        origin,
    });
}

fn note_write(
    checker: &Checker,
    arena: &AstArena,
    walk: &mut WriteWalk,
    target: Place,
    mode: u8,
    site: usize,
) {
    if has_root_pair(&walk.state.pairs, target.root) {
        let existing_pairs = std::mem::take(&mut walk.state.pairs);
        let mut kept = Vec::with_capacity(existing_pairs.len());
        for pair in existing_pairs {
            if !is_reached(&walk.places, pair.first, target, mode)
                && !is_reached(&walk.places, pair.second, target, mode)
            {
                kept.push(pair);
                continue;
            }
            walk.state
                .pair_keys
                .shift_remove(&make_pair_key(pair.first.id, pair.second.id));
            check_hit(
                checker,
                arena,
                walk,
                target,
                mode,
                site,
                pair,
                pair.first,
                pair.second,
            );
            check_hit(
                checker,
                arena,
                walk,
                target,
                mode,
                site,
                pair,
                pair.second,
                pair.first,
            );
        }
        walk.state.pairs = kept;
    }
    let loop_held = walk.loop_held.clone();
    for held in loop_held {
        if is_hit(&walk.places, target, mode, true, held) {
            record_found(walk, site, held, held, LiveReason::Loop, -1);
        }
    }
}

fn is_element_target(places: &PlaceTable, target: Place, mode: u8) -> bool {
    mode == WRITE_ASSIGN
        && places.depths[target.id] > 0
        && usize::try_from(places.parts[target.id])
            .is_ok_and(|part| places.part_table.part_kinds[part] != PART_FIELD)
}

fn is_hit(places: &PlaceTable, target: Place, mode: u8, tracked: bool, side: Place) -> bool {
    if mode == WRITE_ASSIGN {
        return is_strictly_under(places, target.id, side.id);
    }
    if mode == WRITE_DEEP && tracked && is_under(places, side.id, target.id) {
        return true;
    }
    is_under(places, target.id, side.id)
}

#[expect(
    clippy::too_many_arguments,
    reason = "faithful port of checkHit parameters"
)]
fn check_hit(
    checker: &Checker,
    arena: &AstArena,
    walk: &mut WriteWalk,
    target: Place,
    mode: u8,
    site: usize,
    pair: SharePair,
    hit_place: Place,
    other: Place,
) {
    if !is_hit(&walk.places, target, mode, pair.tracked, hit_place) {
        return;
    }
    let origin = pair.origin;
    if let Some(reason) = find_live_reason(checker, walk, other.root) {
        record_found(walk, site, hit_place, other, reason, origin);
        return;
    }
    let scope_end = usize::try_from(other.root)
        .ok()
        .and_then(|slot| walk.scope_ends.get(slot).copied())
        .unwrap_or(-1);
    if scope_end >= 0
        && can_write_copy(checker, arena, walk, target, mode, hit_place, other, origin)
    {
        walk.held_writes.push(FoundWrite {
            site,
            hit: hit_place,
            other,
            reason: LiveReason::ScopeEnd(scope_end),
            origin,
        });
    }
    if !has_pending(&walk.state.pending, site, other.id) {
        walk.state.pending.push(PendingWrite {
            site,
            hit: hit_place,
            other,
            origin,
        });
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "faithful port of canWriteCopy parameters"
)]
fn can_write_copy(
    checker: &Checker,
    arena: &AstArena,
    walk: &WriteWalk,
    target: Place,
    mode: u8,
    side: Place,
    other: Place,
    origin: i32,
) -> bool {
    if !can_origin_copy(checker, arena, walk, origin) {
        return false;
    }
    let places = &walk.places;
    if let Some(other_type) = find_place_type(checker, places, other.id)
        && !holds_heap_value(checker, &other_type)
    {
        return false;
    }
    if is_strictly_under(places, target.id, side.id) {
        let mut place = places.parents[target.id];
        while let Ok(place_slot) = usize::try_from(place)
            && places.depths[place_slot] >= places.depths[side.id]
        {
            let Some(place_type) = find_place_type(checker, places, place_slot) else {
                return true;
            };
            if is_heap_object(checker, &place_type) {
                return true;
            }
            place = places.parents[place_slot];
        }
        if mode == WRITE_ASSIGN {
            return false;
        }
        return find_place_type(checker, places, target.id)
            .is_none_or(|target_type| holds_heap_value(checker, &target_type));
    }
    find_place_type(checker, places, side.id)
        .is_none_or(|side_type| holds_heap_value(checker, &side_type))
}

fn find_place_type(checker: &Checker, places: &PlaceTable, place: usize) -> Option<Type> {
    let parent = places.parents[place];
    let locals = &checker.bodies[checker.body].locals.0;
    let Ok(parent_slot) = usize::try_from(parent) else {
        let root = usize::try_from(places.roots[place]).ok()?;
        return locals.get(root).map(|info| info.local_type.clone());
    };
    let parent_type = find_place_type(checker, places, parent_slot)?;
    let part = usize::try_from(places.parts[place]).ok()?;
    if places.part_table.part_kinds[part] == PART_FIELD {
        let text = &places.part_table.piece_texts[places.part_table.part_pieces[part]];
        if let Type::TStruct(index) = parent_type
            && let Some(field_name) = text.strip_prefix('.')
        {
            return checker.structs[index]
                .fields
                .iter()
                .find(|field| field.name == field_name)
                .map(|field| field.ty.clone());
        }
        return None;
    }
    match parent_type {
        Type::TArray(element) => Some((*element).clone()),
        Type::TFixedArray(pair) => Some(pair.0.clone()),
        Type::TMap(pair) => Some(pair.1.clone()),
        _ => None,
    }
}

fn is_heap_object(checker: &Checker, ty: &Type) -> bool {
    if let Type::TDistinct(index) = ty {
        return checker.distincts[*index]
            .base
            .as_ref()
            .is_none_or(|base| is_heap_object(checker, base));
    }
    matches!(
        ty,
        Type::TArray(_)
            | Type::TBox(_)
            | Type::TMap(_)
            | Type::TStringBuilder
            | Type::TGenerator(_)
            | Type::TAsync(_)
            | Type::TAsyncGenerator(_)
            | Type::TParam(_)
    )
}

fn can_origin_copy(checker: &Checker, arena: &AstArena, walk: &WriteWalk, origin: i32) -> bool {
    let Ok(slot) = usize::try_from(origin) else {
        return true;
    };
    get_node_type(checker, arena[walk.origins[slot]].id())
        .is_none_or(|origin_type| holds_heap_value(checker, origin_type))
}

fn holds_heap_value(checker: &Checker, ty: &Type) -> bool {
    let mut visited = Set::default();
    search_heap_value(checker, ty, &mut visited)
}

fn search_heap_value(checker: &Checker, ty: &Type, visited: &mut Set<i32>) -> bool {
    match ty {
        Type::TArray(_)
        | Type::TBox(_)
        | Type::TMap(_)
        | Type::TStringBuilder
        | Type::TGenerator(_)
        | Type::TAsync(_)
        | Type::TAsyncGenerator(_)
        | Type::TParam(_)
        | Type::TDynamic(_) => true,
        Type::TFixedArray(pair) => search_heap_value(checker, &pair.0, visited),
        Type::TDistinct(index) => checker.distincts[*index]
            .base
            .as_ref()
            .is_none_or(|base| search_heap_value(checker, base, visited)),
        Type::TStruct(index) => {
            let info = &checker.structs[*index];
            info.fields
                .iter()
                .any(|field| search_heap_value(checker, &field.ty, visited))
                || info
                    .arguments
                    .iter()
                    .any(|argument| search_heap_value(checker, argument, visited))
        }
        Type::TEnum(index) => {
            if !visited.insert(*index) {
                return false;
            }
            checker.enums[*index].variants.iter().any(|variant| {
                variant
                    .fields
                    .iter()
                    .any(|field| search_heap_value(checker, &field.ty, visited))
            })
        }
        _ => false,
    }
}

fn is_reached(places: &PlaceTable, side: Place, target: Place, mode: u8) -> bool {
    if mode == WRITE_CONTAINER {
        return is_under(places, target.id, side.id);
    }
    if is_element_target(places, target, mode) {
        return is_strictly_under(places, target.id, side.id);
    }
    overlaps(places, side.id, target.id)
}

fn is_used_by(places: &PlaceTable, place: Place, inside: bool, write: PendingWrite) -> bool {
    if inside {
        is_strictly_under(places, place.id, write.other.id)
    } else {
        overlaps(places, place.id, write.other.id)
    }
}

fn is_any_pending_done(walk: &WriteWalk, place: Place, inside: bool) -> bool {
    walk.state.pending.iter().any(|&write| {
        is_used_by(&walk.places, place, inside, write) || walk.reported.contains(&write.site)
    })
}

fn note_use(walk: &mut WriteWalk, place: Place, pos: Pos, inside: bool) {
    if walk.state.pending.is_empty() || !is_any_pending_done(walk, place, inside) {
        return;
    }
    let pending = std::mem::take(&mut walk.state.pending);
    let mut kept = Vec::new();
    for write in pending {
        if is_used_by(&walk.places, place, inside, write) {
            record_found(
                walk,
                write.site,
                write.hit,
                write.other,
                LiveReason::LaterUse(pos.line),
                write.origin,
            );
        } else if !walk.reported.contains(&write.site) {
            kept.push(write);
        }
    }
    walk.state.pending = kept;
}

fn forget_pending_under(walk: &mut WriteWalk, target: Place) {
    let places = &walk.places;
    walk.state
        .pending
        .retain(|write| !is_under(places, write.other.id, target.id));
}

fn can_write_in_block(arena: &AstArena, block: &Block) -> bool {
    block
        .statements
        .iter()
        .any(|&statement| can_write_in_statement(arena, statement))
}

fn can_write_in_statement(arena: &AstArena, statement: StmtId) -> bool {
    match &arena[statement] {
        Stmt::BlockStmt(block) => can_write_in_block(arena, block),
        Stmt::VarStmt(data) => {
            is_name_expression(arena, data.value) || can_write_in_expression(arena, data.value)
        }
        Stmt::AssignStmt { target, value, .. } => {
            is_part_target(arena, *target)
                || is_name_expression(arena, *value)
                || can_write_in_expression(arena, *target)
                || can_write_in_expression(arena, *value)
        }
        Stmt::CompoundAssignStmt { target, value, .. } => {
            is_part_target(arena, *target)
                || can_write_in_expression(arena, *target)
                || can_write_in_expression(arena, *value)
        }
        Stmt::ExprStmt { expression, .. } => can_write_in_expression(arena, *expression),
        Stmt::ReturnStmt { value, .. } => can_write_in_optional_expression(arena, *value),
        Stmt::IfStmt(data) => can_write_in_if(arena, data),
        Stmt::WhileStmt(data) => {
            can_write_in_expression(arena, data.condition) || can_write_in_block(arena, &data.body)
        }
        Stmt::CForStmt(data) => {
            can_write_in_optional_statement(arena, data.init)
                || can_write_in_optional_expression(arena, data.condition)
                || can_write_in_optional_statement(arena, data.step)
                || can_write_in_block(arena, &data.body)
        }
        Stmt::ForStmt(data) => {
            data.reference.is_some()
                || can_write_in_expression(arena, data.iterable)
                || can_write_in_block(arena, &data.body)
        }
        Stmt::YieldStmt(data) => can_write_in_expression(arena, data.value),
        Stmt::BreakStmt { .. } | Stmt::ContinueStmt { .. } => false,
    }
}

fn can_write_in_optional_statement(arena: &AstArena, statement: Option<StmtId>) -> bool {
    statement.is_some_and(|id| can_write_in_statement(arena, id))
}

fn can_write_in_optional_expression(arena: &AstArena, expression: Option<ExprId>) -> bool {
    expression.is_some_and(|id| can_write_in_expression(arena, id))
}

fn is_name_expression(arena: &AstArena, expression: ExprId) -> bool {
    matches!(arena[expression], Expr::Ident { .. })
}

fn is_part_target(arena: &AstArena, target: ExprId) -> bool {
    matches!(
        arena[target],
        Expr::FieldExpr { .. } | Expr::IndexExpr { .. }
    )
}

fn can_write_in_chain(arena: &AstArena, expression: ExprId) -> bool {
    let links = collect_chain(arena, expression);
    if let Some(&last) = links.last()
        && let Some(base) = find_chain_child(arena, last)
        && can_write_in_expression(arena, base)
    {
        return true;
    }
    for link in links {
        match &arena[link] {
            Expr::IndexExpr { index, .. } if can_write_in_expression(arena, *index) => return true,
            Expr::BinaryExpr { right, .. } if can_write_in_expression(arena, *right) => {
                return true;
            }
            Expr::CallExpr { data, .. }
                if data
                    .arguments
                    .iter()
                    .any(|arg| arg.is_mutable || can_write_in_expression(arena, arg.value)) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn can_write_in_if(arena: &AstArena, data: &nox_syntax::ast::IfStmtData) -> bool {
    let mut current = data;
    loop {
        if can_write_in_expression(arena, current.condition)
            || can_write_in_block(arena, &current.then)
        {
            return true;
        }
        if let Some(other) = current.or_else {
            if let Stmt::IfStmt(next) = &arena[other] {
                current = next.as_ref();
                continue;
            }
            return can_write_in_statement(arena, other);
        }
        return false;
    }
}

fn can_write_in_expression(arena: &AstArena, expression: ExprId) -> bool {
    match &arena[expression] {
        Expr::FieldExpr { .. }
        | Expr::IndexExpr { .. }
        | Expr::BinaryExpr { .. }
        | Expr::CallExpr { .. } => can_write_in_chain(arena, expression),
        Expr::TemplateLit { parts, .. } => can_write_in_expressions(arena, parts),
        Expr::IsExpr { subject, .. } => can_write_in_expression(arena, *subject),
        Expr::MapLit { data, .. } => {
            can_write_in_expressions(arena, &data.keys)
                || can_write_in_expressions(arena, &data.values)
        }
        Expr::UnaryExpr { operand, .. } | Expr::AwaitExpr { operand, .. } => {
            can_write_in_expression(arena, *operand)
        }
        Expr::AsyncExpr { body, .. } => can_write_in_expression(arena, *body),
        Expr::StructLit { data, .. } => {
            data.fields
                .iter()
                .any(|field| can_write_in_expression(arena, field.value))
                || can_write_in_optional_expression(arena, data.spread)
        }
        Expr::ArrayLit { elements, .. } => can_write_in_expressions(arena, elements),
        Expr::MatchExpr { data, .. } => {
            can_write_in_expression(arena, data.subject)
                || data.arms.iter().any(|arm| {
                    can_write_in_optional_expression(arena, arm.guard)
                        || can_write_in_optional_expression(arena, arm.body)
                        || arm
                            .block
                            .as_ref()
                            .is_some_and(|block| can_write_in_block(arena, block))
                })
        }
        Expr::BlockExpr { block, .. } => can_write_in_block(arena, block),
        Expr::ArrowExpr { .. } => true,
        _ => false,
    }
}

fn can_write_in_expressions(arena: &AstArena, expressions: &[ExprId]) -> bool {
    expressions
        .iter()
        .any(|&expression| can_write_in_expression(arena, expression))
}

fn walk_block(checker: &Checker, arena: &AstArena, walk: &mut WriteWalk, block: &Block) {
    let mut scoped = Vec::new();
    for &statement in &block.statements {
        walk_statement(checker, arena, walk, statement);
        if matches!(arena[statement], Stmt::VarStmt(_)) {
            let first = scoped.len();
            collect_scoped_locals(checker, arena, statement, &mut scoped);
            for &local in &scoped[first..] {
                if let Ok(slot) = usize::try_from(local)
                    && slot < walk.scope_ends.len()
                {
                    walk.scope_ends[slot] = block.end.line;
                }
            }
        }
    }
    for local in scoped {
        if let Ok(slot) = usize::try_from(local)
            && slot < walk.scope_ends.len()
        {
            walk.scope_ends[slot] = -1;
        }
        forget_root(walk, local);
    }
}

fn collect_condition_locals(
    checker: &Checker,
    arena: &AstArena,
    condition: ExprId,
    locals: &mut Vec<i32>,
) {
    if let Expr::IsExpr {
        subject, pattern, ..
    } = &arena[condition]
    {
        if !is_place_expression(arena, *subject) {
            collect_pattern_locals(checker, arena, *pattern, locals);
        }
    } else if let Expr::BinaryExpr { operator, .. } = &arena[condition]
        && operator == "&&"
    {
        let mut rights = Vec::new();
        let mut innermost = condition;
        while let Expr::BinaryExpr {
            operator: inner_operator,
            left,
            right,
            ..
        } = &arena[innermost]
        {
            if inner_operator == "&&" {
                rights.push(*right);
                innermost = *left;
                continue;
            }
            break;
        }
        collect_condition_locals(checker, arena, innermost, locals);
        for right in rights.into_iter().rev() {
            collect_condition_locals(checker, arena, right, locals);
        }
    }
}

fn is_place_expression(arena: &AstArena, expression: ExprId) -> bool {
    let mut current = expression;
    loop {
        match &arena[current] {
            Expr::Ident { .. } => return true,
            Expr::FieldExpr { target, .. } | Expr::IndexExpr { target, .. } => current = *target,
            _ => return false,
        }
    }
}

fn hold_bindings(walk: &mut WriteWalk, locals: &[i32], line: i32) {
    for &local in locals {
        if let Ok(slot) = usize::try_from(local)
            && slot < walk.scope_ends.len()
        {
            walk.scope_ends[slot] = line;
        }
    }
}

fn release_bindings(walk: &mut WriteWalk, locals: &[i32]) {
    for &local in locals {
        if let Ok(slot) = usize::try_from(local)
            && slot < walk.scope_ends.len()
        {
            walk.scope_ends[slot] = -1;
        }
    }
}

fn collect_scoped_locals(
    checker: &Checker,
    arena: &AstArena,
    statement: StmtId,
    locals: &mut Vec<i32>,
) {
    if let Stmt::VarStmt(data) = &arena[statement] {
        if let Some(bound) = data.pattern {
            collect_pattern_locals(checker, arena, bound, locals);
        } else {
            let local = find_body_declared_local(checker, checker.body, data.id);
            if local >= 0 {
                locals.push(local);
            }
        }
    }
}

fn walk_statement(checker: &Checker, arena: &AstArena, walk: &mut WriteWalk, statement: StmtId) {
    stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
        walk_statement_inner(checker, arena, walk, statement);
    });
}

fn walk_statement_inner(
    checker: &Checker,
    arena: &AstArena,
    walk: &mut WriteWalk,
    statement: StmtId,
) {
    match &arena[statement] {
        Stmt::BlockStmt(block) => walk_block(checker, arena, walk, block),
        Stmt::VarStmt(data) => {
            let mut shares = evaluate_bound(checker, arena, walk, data.value);
            if data.pattern.is_none() && report_rename(checker, arena, walk, &data.name, data.value)
            {
                shares.clear();
            }
            if let Some(bound) = data.pattern {
                bind_pattern(checker, arena, walk, bound, &shares, Some(data.value));
            } else {
                let local = find_body_declared_local(checker, checker.body, data.id);
                if local >= 0 {
                    declare_local(walk, local);
                    bind_shares(checker, walk, local, &shares, Some(data.value));
                }
            }
        }
        Stmt::AssignStmt { target, value, .. } => {
            walk_assign(checker, arena, walk, *target, *value);
        }
        Stmt::CompoundAssignStmt {
            target,
            operator,
            value,
            ..
        } => {
            evaluate_ignored(checker, arena, walk, *value);
            evaluate_place_parts(checker, arena, walk, *target);
            if let Some(place) = find_place(checker, arena, walk, *target) {
                note_use(walk, place, find_expression_start(arena, *target), false);
                let site = add_site(
                    walk,
                    WriteSite {
                        pos: find_expression_start(arena, *target),
                        end: find_place_end(arena, *target),
                        kind: SITE_COMPOUND,
                        place: place.text,
                        operator: operator.clone(),
                        callee: None,
                        more: false,
                    },
                );
                note_write(checker, arena, walk, place, WRITE_ASSIGN, site);
            }
        }
        Stmt::ExprStmt { expression, .. } => evaluate_ignored(checker, arena, walk, *expression),
        Stmt::ReturnStmt { value, .. } => {
            if let Some(returned) = *value {
                let shares = evaluate(checker, arena, walk, returned);
                if walk.in_block_value {
                    walk.block_shares.extend(shares);
                }
            }
            let returning = std::mem::replace(&mut walk.state, create_dead_state());
            if walk.in_block_value {
                merge_into(&mut walk.block_exit, &returning);
            }
        }
        Stmt::IfStmt(data) => {
            let mut after_branches = Vec::new();
            let mut current = data.as_ref();
            loop {
                evaluate_ignored(checker, arena, walk, current.condition);
                let mut bound = Vec::new();
                collect_condition_locals(checker, arena, current.condition, &mut bound);
                hold_bindings(walk, &bound, current.then.end.line);
                let start = walk.state.clone();
                walk_block(checker, arena, walk, &current.then);
                release_bindings(walk, &bound);
                after_branches.push(std::mem::replace(&mut walk.state, start));
                if let Some(other) = current.or_else {
                    if let Stmt::IfStmt(next) = &arena[other] {
                        current = next.as_ref();
                        continue;
                    }
                    walk_statement(checker, arena, walk, other);
                }
                break;
            }
            for mut after_then in after_branches.into_iter().rev() {
                merge_into(&mut after_then, &walk.state);
                walk.state = after_then;
            }
        }
        Stmt::WhileStmt(data) => {
            walk_loop(
                checker,
                arena,
                walk,
                Some(data.condition),
                None,
                &data.body,
                -1,
                &[],
            );
        }
        Stmt::CForStmt(data) => {
            if let Some(first) = data.init {
                walk_statement(checker, arena, walk, first);
            }
            walk_loop(
                checker,
                arena,
                walk,
                data.condition,
                data.step,
                &data.body,
                -1,
                &[],
            );
        }
        Stmt::ForStmt(data) => {
            let shares = evaluate_iterable(checker, arena, walk, data.iterable);
            let local = find_body_declared_local(checker, checker.body, data.id);
            let outer_held = walk.loop_held.clone();
            if data.reference.is_none() {
                let mut held = outer_held.clone();
                for share in &shares {
                    if share.suffix == "[]" {
                        held.push(remove_element(&walk.places, share.place));
                    }
                }
                walk.loop_held = held;
            }
            if local < 0 {
                walk_loop(checker, arena, walk, None, None, &data.body, -1, &[]);
            } else if data.reference.is_some() {
                declare_local(walk, local);
                if let Some(first) = shares.first()
                    && first.suffix == "[]"
                {
                    walk.references.insert(local, first.place);
                }
                walk_loop(checker, arena, walk, None, None, &data.body, -1, &[]);
            } else if data.name.starts_with("__for_") {
                declare_local(walk, local);
                walk.hidden_loops.insert(local, shares);
                walk_loop(checker, arena, walk, None, None, &data.body, -1, &[]);
            } else {
                walk_loop(checker, arena, walk, None, None, &data.body, local, &shares);
            }
            walk.loop_held = outer_held;
        }
        Stmt::YieldStmt(data) => {
            evaluate_ignored(checker, arena, walk, data.value);
            if let Some(input) = &data.binding {
                note_declared(checker, walk, input.id);
            }
        }
        Stmt::BreakStmt { .. } => {
            let leaving = std::mem::replace(&mut walk.state, create_dead_state());
            merge_into(&mut walk.break_state, &leaving);
        }
        Stmt::ContinueStmt { .. } => {
            let continuing = std::mem::replace(&mut walk.state, create_dead_state());
            merge_into(&mut walk.continue_state, &continuing);
        }
    }
}

fn report_rename(
    checker: &Checker,
    arena: &AstArena,
    walk: &mut WriteWalk,
    name: &str,
    value: ExprId,
) -> bool {
    let Expr::Ident {
        id: node_id,
        pos,
        name: source,
    } = &arena[value]
    else {
        return false;
    };
    if name.starts_with("__") || source.starts_with("__") || name == source.as_str() {
        return false;
    }
    let body_ref = get_ref(checker, *node_id);
    if let BodyRef::Local(local) = *body_ref {
        if walk.hidden_loops.contains_key(&local) {
            return false;
        }
    } else if !matches!(body_ref, BodyRef::Const(_)) {
        return false;
    }
    let Some(ty) = get_node_type(checker, *node_id) else {
        return false;
    };
    if !is_copy_tracked(checker, ty) || matches!(ty, Type::TParam(_)) {
        return false;
    }
    let end = Pos {
        line: pos.line,
        column: pos.column + i32::try_from(source.chars().count()).unwrap_or(0),
    };
    let fixes = vec![create_fix(
        "copy the value",
        vec![insert_at(*pos, "copy("), insert_at(end, ")")],
    )];
    let noun = describe_tracked(checker, ty);
    let key = i64::from(pos.line) * POSITION_STRIDE + i64::from(pos.column);
    if walk.rename_positions.insert(key) {
        walk.renames.push(FoundRename {
            pos: *pos,
            fixes,
            message: format!(
                "{name} would be a second name for the {noun} in {source}; use {source}, or copy({source}) for {} {noun} of its own",
                article(noun)
            ),
        });
    }
    true
}

fn describe_tracked(checker: &Checker, ty: &Type) -> &'static str {
    match ty {
        Type::TArray(_) => "array",
        Type::TFixedArray(_) => "fixed array",
        Type::TMap(_) => "map",
        Type::TBox(_) => "box",
        Type::TStringBuilder => "string builder",
        Type::TGenerator(generator) => {
            if generator.input == Type::TVoid {
                "generator"
            } else {
                "coroutine"
            }
        }
        Type::TStruct(index) => {
            if checker.structs[*index].tuple {
                "tuple"
            } else {
                "struct"
            }
        }
        _ => "value",
    }
}

fn article(noun: &str) -> &'static str {
    if noun.starts_with('a') { "an" } else { "a" }
}

fn walk_assign(
    checker: &Checker,
    arena: &AstArena,
    walk: &mut WriteWalk,
    target: ExprId,
    value: ExprId,
) {
    let mut shares = evaluate(checker, arena, walk, value);
    if let Expr::Ident {
        name: target_name, ..
    } = &arena[target]
        && report_rename(checker, arena, walk, target_name, value)
    {
        shares.clear();
    }
    evaluate_place_parts(checker, arena, walk, target);
    if let Some(place) = find_place(checker, arena, walk, target) {
        let start = find_expression_start(arena, target);
        note_use(walk, place, start, true);
        let site = add_site(
            walk,
            WriteSite {
                pos: start,
                end: find_place_end(arena, target),
                kind: SITE_ASSIGN,
                place: place.text,
                operator: SmolStr::default(),
                callee: None,
                more: false,
            },
        );
        note_write(checker, arena, walk, place, WRITE_ASSIGN, site);
        if !is_element_target(&walk.places, place, WRITE_ASSIGN) {
            forget_pending_under(walk, place);
        }
        let value_type = get_node_type(checker, arena[value].id()).cloned();
        if let Some(ref ty) = value_type
            && !can_hold_shared(checker, walk, ty)
        {
            return;
        }
        let is_tracked = value_type
            .as_ref()
            .is_none_or(|ty| is_copy_tracked(checker, ty));
        if shares.is_empty() {
            return;
        }
        let origin_index = add_origin(walk, Some(value));
        for share in shares {
            let tracked = if share.suffix.is_empty() {
                is_tracked
            } else {
                share.tracked
            };
            let extended = extend_place(&mut walk.places, place, &share.suffix);
            add_pair(walk, extended, share.place, origin_index, tracked);
        }
        return;
    }
    evaluate_ignored(checker, arena, walk, target);
}

#[expect(
    clippy::too_many_arguments,
    reason = "loop traversal carries condition, step, body, and loop-bound shares"
)]
fn walk_loop(
    checker: &Checker,
    arena: &AstArena,
    walk: &mut WriteWalk,
    condition: Option<ExprId>,
    step: Option<StmtId>,
    body: &Block,
    local: i32,
    shares: &[ValueShare],
) {
    let outer_break = std::mem::replace(&mut walk.break_state, create_dead_state());
    let outer_continue = std::mem::replace(&mut walk.continue_state, create_dead_state());
    let mut head = walk.state.clone();
    let mut exits = create_dead_state();
    let rounds = checker.bodies[checker.body].locals.0.len() + 1;
    for _round in 0..rounds {
        walk.state = head.clone();
        walk.break_state = create_dead_state();
        walk.continue_state = create_dead_state();
        if let Some(loop_condition) = condition {
            evaluate_ignored(checker, arena, walk, loop_condition);
        }
        merge_into(&mut exits, &walk.state);
        if local >= 0 {
            declare_local(walk, local);
            let elements: Vec<ValueShare> = shares
                .iter()
                .map(|share| ValueShare {
                    suffix: String::new(),
                    place: share.place,
                    tracked: true,
                })
                .collect();
            bind_shares(checker, walk, local, &elements, None);
            if shares.is_empty() {
                hold_bindings(walk, &[local], body.end.line);
            }
        }
        walk_block(checker, arena, walk, body);
        if local >= 0 {
            release_bindings(walk, &[local]);
        }
        let continued = walk.continue_state.clone();
        merge_into(&mut walk.state, &continued);
        if let Some(next) = step {
            walk_statement(checker, arena, walk, next);
        }
        merge_into(&mut exits, &walk.break_state);
        let before = measure_state(&head);
        merge_into(&mut head, &walk.state);
        if measure_state(&head) == before {
            break;
        }
    }
    walk.state = exits;
    walk.break_state = outer_break;
    walk.continue_state = outer_continue;
}

fn evaluate_bound(
    checker: &Checker,
    arena: &AstArena,
    walk: &mut WriteWalk,
    value: ExprId,
) -> Vec<ValueShare> {
    if let Expr::Ident { id, .. } = &arena[value] {
        let local = find_local_ref(checker, *id);
        if local >= 0
            && let Some(shares) = walk.hidden_loops.get(&local)
        {
            return shares.clone();
        }
    }
    evaluate(checker, arena, walk, value)
}

fn evaluate_iterable(
    checker: &Checker,
    arena: &AstArena,
    walk: &mut WriteWalk,
    iterable: ExprId,
) -> Vec<ValueShare> {
    if is_copy_call(checker, arena, iterable) {
        evaluate_ignored(checker, arena, walk, iterable);
        return Vec::new();
    }
    if let Expr::CallExpr { id, data, .. } = &arena[iterable]
        && matches!(get_ref(checker, *id), BodyRef::Builtin(_))
    {
        let mut shares = Vec::new();
        for argument in &data.arguments {
            for share in evaluate(checker, arena, walk, argument.value) {
                if share.suffix.is_empty() {
                    shares.push(ValueShare {
                        suffix: "[]".to_owned(),
                        place: extend_place(&mut walk.places, share.place, "[]"),
                        tracked: true,
                    });
                }
            }
        }
        return shares;
    }
    let walks_elements =
        get_node_type(checker, arena[iterable].id()).is_some_and(|iterable_type| {
            matches!(
                iterable_type,
                Type::TArray(_) | Type::TFixedArray(_) | Type::TMap(_)
            )
        });
    let mut elements = Vec::new();
    for share in evaluate(checker, arena, walk, iterable) {
        if !walks_elements {
            elements.push(ValueShare {
                suffix: String::new(),
                place: share.place,
                tracked: true,
            });
        } else if share.suffix.is_empty() {
            elements.push(ValueShare {
                suffix: "[]".to_owned(),
                place: extend_place(&mut walk.places, share.place, "[]"),
                tracked: true,
            });
        }
    }
    elements
}

fn remove_element(places: &PlaceTable, place: Place) -> Place {
    Place {
        root: place.root,
        id: usize::try_from(places.parents[place.id]).unwrap_or(0),
        text: usize::try_from(places.text_parents[place.text]).unwrap_or(0),
    }
}

fn evaluate_place_parts(
    checker: &Checker,
    arena: &AstArena,
    walk: &mut WriteWalk,
    expression: ExprId,
) {
    let mut indexes = Vec::new();
    let mut current = expression;
    loop {
        match &arena[current] {
            Expr::FieldExpr { target, .. } => current = *target,
            Expr::IndexExpr { target, index, .. } => {
                indexes.push(*index);
                current = *target;
            }
            _ => break,
        }
    }
    for index in indexes.into_iter().rev() {
        evaluate_ignored(checker, arena, walk, index);
    }
}

fn extend_shares(
    places: &mut PlaceTable,
    shares: Vec<ValueShare>,
    suffix: &str,
) -> Vec<ValueShare> {
    shares
        .into_iter()
        .map(|share| {
            let place = if share.suffix.is_empty() {
                extend_place(places, share.place, suffix)
            } else {
                share.place
            };
            ValueShare {
                suffix: String::new(),
                place,
                tracked: true,
            }
        })
        .collect()
}

fn nest_shares(shares: Vec<ValueShare>, suffix: &str) -> Vec<ValueShare> {
    shares
        .into_iter()
        .map(|share| ValueShare {
            suffix: format!("{suffix}{}", share.suffix),
            place: share.place,
            tracked: share.tracked,
        })
        .collect()
}

fn evaluate(
    checker: &Checker,
    arena: &AstArena,
    walk: &mut WriteWalk,
    expression: ExprId,
) -> Vec<ValueShare> {
    stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
        evaluate_inner(checker, arena, walk, expression)
    })
}

fn evaluate_inner(
    checker: &Checker,
    arena: &AstArena,
    walk: &mut WriteWalk,
    expression: ExprId,
) -> Vec<ValueShare> {
    let node_id = arena[expression].id();
    if let Some(done) = walk.walked_ahead.shift_remove(&node_id) {
        return done;
    }
    walk_ahead(checker, arena, walk, expression);
    let shares = evaluate_parts(checker, arena, walk, expression);
    mark_shares(checker, walk, node_id, shares)
}

fn walk_ahead(checker: &Checker, arena: &AstArena, walk: &mut WriteWalk, expression: ExprId) {
    let mut links = Vec::new();
    let mut current = expression;
    loop {
        let child = match &arena[current] {
            Expr::FieldExpr { target, .. } | Expr::IndexExpr { target, .. } => Some(*target),
            Expr::CallExpr { id, data, .. } if matches!(get_ref(checker, *id), BodyRef::Value) => {
                Some(data.callee)
            }
            _ => None,
        };
        let Some(next) = child else {
            break;
        };
        let is_link = matches!(
            arena[next],
            Expr::FieldExpr { .. } | Expr::IndexExpr { .. } | Expr::CallExpr { .. }
        );
        if !is_link
            || find_place(checker, arena, walk, current).is_some()
            || walk.walked_ahead.contains_key(&arena[next].id())
        {
            break;
        }
        links.push(next);
        current = next;
    }
    for link in links.into_iter().rev() {
        if find_place(checker, arena, walk, link).is_some() {
            continue;
        }
        let shares = evaluate(checker, arena, walk, link);
        walk.walked_ahead.insert(arena[link].id(), shares);
    }
}

fn mark_shares(
    checker: &Checker,
    walk: &mut WriteWalk,
    node_id: NodeId,
    shares: Vec<ValueShare>,
) -> Vec<ValueShare> {
    if shares.is_empty() {
        return shares;
    }
    let Some(ty) = get_node_type(checker, node_id).cloned() else {
        return shares;
    };
    if !can_hold_shared(checker, walk, &ty) {
        return Vec::new();
    }
    let tracked = is_copy_tracked(checker, &ty);
    if is_marked(&shares, tracked) {
        return shares;
    }
    shares
        .into_iter()
        .map(|share| {
            if share.suffix.is_empty() {
                ValueShare {
                    suffix: String::new(),
                    place: share.place,
                    tracked,
                }
            } else {
                share
            }
        })
        .collect()
}

fn is_marked(shares: &[ValueShare], tracked: bool) -> bool {
    shares
        .iter()
        .all(|share| !share.suffix.is_empty() || share.tracked == tracked)
}

fn evaluate_ignored(checker: &Checker, arena: &AstArena, walk: &mut WriteWalk, expression: ExprId) {
    stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
        evaluate_ignored_inner(checker, arena, walk, expression);
    });
}

fn evaluate_ignored_inner(
    checker: &Checker,
    arena: &AstArena,
    walk: &mut WriteWalk,
    expression: ExprId,
) {
    if walk
        .walked_ahead
        .shift_remove(&arena[expression].id())
        .is_some()
    {
        return;
    }
    match &arena[expression] {
        Expr::Ident { id, pos, name } => {
            let body_ref = get_ref(checker, *id);
            if let BodyRef::Local(local) = *body_ref
                && walk.hidden_loops.contains_key(&local)
            {
                return;
            }
            if let Some(place) = find_named_place(walk, body_ref, name) {
                note_use(walk, place, *pos, false);
            }
        }
        Expr::FieldExpr { .. } | Expr::IndexExpr { .. } => {
            if let Some(place) = find_place(checker, arena, walk, expression) {
                evaluate_place_parts(checker, arena, walk, expression);
                note_use(walk, place, find_expression_start(arena, expression), false);
            } else {
                drop(evaluate(checker, arena, walk, expression));
            }
        }
        Expr::UnaryExpr { operand, .. } | Expr::AwaitExpr { operand, .. } => {
            evaluate_ignored(checker, arena, walk, *operand);
        }
        Expr::AsyncExpr { body, .. } => evaluate_ignored(checker, arena, walk, *body),
        Expr::BinaryExpr { .. } => {
            let mut rights = Vec::new();
            let mut innermost = expression;
            while let Expr::BinaryExpr { left, right, .. } = &arena[innermost] {
                rights.push(*right);
                innermost = *left;
            }
            evaluate_ignored(checker, arena, walk, innermost);
            for right in rights.into_iter().rev() {
                evaluate_ignored(checker, arena, walk, right);
            }
        }
        _ => {
            drop(evaluate(checker, arena, walk, expression));
        }
    }
}

fn evaluate_parts(
    checker: &Checker,
    arena: &AstArena,
    walk: &mut WriteWalk,
    expression: ExprId,
) -> Vec<ValueShare> {
    match &arena[expression] {
        Expr::Ident { id, pos, name } => {
            let body_ref = get_ref(checker, *id);
            if let BodyRef::Local(local) = *body_ref
                && let Some(elements) = walk.hidden_loops.get(&local)
            {
                return elements.clone();
            }
            if let Some(place) = find_named_place(walk, body_ref, name) {
                note_use(walk, place, *pos, false);
                return vec![ValueShare {
                    suffix: String::new(),
                    place,
                    tracked: true,
                }];
            }
            Vec::new()
        }
        Expr::FieldExpr { target, name, .. } => {
            if let Some(place) = find_place(checker, arena, walk, expression) {
                evaluate_place_parts(checker, arena, walk, expression);
                note_use(walk, place, find_expression_start(arena, expression), false);
                return vec![ValueShare {
                    suffix: String::new(),
                    place,
                    tracked: true,
                }];
            }
            let target_shares = evaluate(checker, arena, walk, *target);
            extend_shares(&mut walk.places, target_shares, &format!(".{name}"))
        }
        Expr::IndexExpr { target, index, .. } => {
            if let Some(place) = find_place(checker, arena, walk, expression) {
                evaluate_place_parts(checker, arena, walk, expression);
                note_use(walk, place, find_expression_start(arena, expression), false);
                return vec![ValueShare {
                    suffix: String::new(),
                    place,
                    tracked: true,
                }];
            }
            let container_shares = evaluate(checker, arena, walk, *target);
            evaluate_ignored(checker, arena, walk, *index);
            extend_shares(&mut walk.places, container_shares, "[]")
        }
        Expr::TemplateLit { parts, .. } => {
            for &part in parts {
                evaluate_ignored(checker, arena, walk, part);
            }
            Vec::new()
        }
        Expr::IsExpr {
            subject, pattern, ..
        } => {
            let subject_shares = evaluate(checker, arena, walk, *subject);
            bind_pattern(
                checker,
                arena,
                walk,
                *pattern,
                &subject_shares,
                Some(*subject),
            );
            Vec::new()
        }
        Expr::MapLit { data, .. } => {
            for &key in &data.keys {
                evaluate_ignored(checker, arena, walk, key);
            }
            let mut shares = Vec::new();
            for &value in &data.values {
                let evaluated = evaluate(checker, arena, walk, value);
                shares.extend(nest_shares(evaluated, "[]"));
            }
            shares
        }
        Expr::CallExpr { id, data, .. } => evaluate_call(
            checker,
            arena,
            walk,
            expression,
            *id,
            data.callee,
            &data.arguments,
        ),
        Expr::UnaryExpr { operand, .. } => evaluate(checker, arena, walk, *operand),
        Expr::AwaitExpr { operand, .. } => {
            if find_shared_argument(checker, arena, expression).is_some()
                && let Expr::CallExpr { id, data, .. } = &arena[*operand]
            {
                return evaluate_call(
                    checker,
                    arena,
                    walk,
                    expression,
                    *id,
                    data.callee,
                    &data.arguments,
                );
            }
            evaluate_ignored(checker, arena, walk, *operand);
            Vec::new()
        }
        Expr::AsyncExpr { id, pos, body } => {
            if let Expr::BlockExpr {
                block: task_block, ..
            } = &arena[*body]
            {
                return walk_arrow(checker, arena, walk, *id, *pos, &[], None, Some(task_block));
            }
            evaluate(checker, arena, walk, *body)
        }
        Expr::BinaryExpr { .. } => evaluate_binary_chain(checker, arena, walk, expression),
        Expr::StructLit { id, data, .. } => {
            let mut shares = Vec::new();
            for field in &data.fields {
                let evaluated = evaluate(checker, arena, walk, field.value);
                shares.extend(nest_shares(evaluated, &format!(".{}", field.name)));
            }
            if let Some(base) = data.spread {
                shares.extend(evaluate_spread(
                    checker,
                    arena,
                    walk,
                    *id,
                    &data.fields,
                    base,
                ));
            }
            shares
        }
        Expr::ArrayLit { elements, .. } => {
            let mut shares = Vec::new();
            for &element in elements {
                let evaluated = evaluate(checker, arena, walk, element);
                shares.extend(nest_shares(evaluated, "[]"));
            }
            shares
        }
        Expr::MatchExpr { data, .. } => {
            let subject_shares = evaluate(checker, arena, walk, data.subject);
            let start = walk.state.clone();
            let mut end = create_dead_state();
            let mut shares = Vec::new();
            for arm in &data.arms {
                walk.state = start.clone();
                bind_pattern(
                    checker,
                    arena,
                    walk,
                    arm.pattern,
                    &subject_shares,
                    Some(data.subject),
                );
                let mut bound = Vec::new();
                if !is_place_expression(arena, data.subject) {
                    collect_pattern_locals(checker, arena, arm.pattern, &mut bound);
                }
                hold_bindings(walk, &bound, arm.next.line);
                if let Some(guard) = arm.guard {
                    evaluate_ignored(checker, arena, walk, guard);
                }
                if let Some(arm_body) = arm.body {
                    shares.extend(evaluate(checker, arena, walk, arm_body));
                }
                if let Some(arm_block) = &arm.block {
                    walk_block(checker, arena, walk, arm_block);
                }
                release_bindings(walk, &bound);
                merge_into(&mut end, &walk.state);
            }
            walk.state = end;
            shares
        }
        Expr::BlockExpr { block, .. } => {
            let outer_inside = walk.in_block_value;
            let outer_shares = std::mem::take(&mut walk.block_shares);
            let outer_exit = std::mem::replace(&mut walk.block_exit, create_dead_state());
            walk.in_block_value = true;
            walk_block(checker, arena, walk, block);
            let exited = std::mem::replace(&mut walk.block_exit, outer_exit);
            merge_into(&mut walk.state, &exited);
            let shares = std::mem::replace(&mut walk.block_shares, outer_shares);
            walk.in_block_value = outer_inside;
            shares
        }
        Expr::ArrowExpr { id, pos, data, .. } => walk_arrow(
            checker,
            arena,
            walk,
            *id,
            *pos,
            &data.parameters,
            data.body,
            data.block.as_ref(),
        ),
        _ => Vec::new(),
    }
}

fn evaluate_binary_chain(
    checker: &Checker,
    arena: &AstArena,
    walk: &mut WriteWalk,
    expression: ExprId,
) -> Vec<ValueShare> {
    let mut links = Vec::new();
    let mut current = expression;
    while let Expr::BinaryExpr { left, .. } = &arena[current] {
        links.push(current);
        current = *left;
    }
    let innermost = links.len() - 1;
    let mut operand_shares = Vec::new();
    for (position, &link) in links.iter().enumerate().rev() {
        let Expr::BinaryExpr {
            id: node_id,
            left,
            right,
            ..
        } = &arena[link]
        else {
            continue;
        };
        let can_hold = get_node_type(checker, *node_id)
            .cloned()
            .is_none_or(|binary_type| can_hold_shared(checker, walk, &binary_type));
        if position == innermost {
            if can_hold {
                operand_shares = evaluate(checker, arena, walk, *left);
            } else {
                evaluate_ignored(checker, arena, walk, *left);
            }
        }
        if can_hold {
            operand_shares.extend(evaluate(checker, arena, walk, *right));
        } else {
            evaluate_ignored(checker, arena, walk, *right);
            operand_shares.clear();
        }
        if position > 0 && can_hold {
            operand_shares = mark_shares(checker, walk, *node_id, operand_shares);
        }
    }
    operand_shares
}

fn evaluate_spread(
    checker: &Checker,
    arena: &AstArena,
    walk: &mut WriteWalk,
    node_id: NodeId,
    fields: &[FieldInit],
    base: ExprId,
) -> Vec<ValueShare> {
    let base_shares = evaluate(checker, arena, walk, base);
    let mut shares = Vec::new();
    if let Some(&Type::TStruct(index)) = get_node_type(checker, node_id) {
        let struct_fields = checker.structs[index].fields.clone();
        for field in &struct_fields {
            if is_field_written(fields, &field.name) || !can_share_known(checker, walk, &field.ty) {
                continue;
            }
            let suffix = format!(".{}", field.name);
            for share in &base_shares {
                if share.suffix.is_empty() {
                    shares.push(ValueShare {
                        suffix: suffix.clone(),
                        place: extend_place(&mut walk.places, share.place, &suffix),
                        tracked: true,
                    });
                }
            }
        }
    }
    shares
}

fn is_field_written(written: &[FieldInit], name: &str) -> bool {
    written.iter().any(|field| field.name == name)
}

fn evaluate_call(
    checker: &Checker,
    arena: &AstArena,
    walk: &mut WriteWalk,
    call: ExprId,
    node_id: NodeId,
    callee: ExprId,
    arguments: &[Arg],
) -> Vec<ValueShare> {
    let body_ref = get_ref(checker, node_id);
    if matches!(body_ref, BodyRef::Value) {
        evaluate_ignored(checker, arena, walk, callee);
    }
    let result_shares = get_node_type(checker, node_id)
        .cloned()
        .is_none_or(|result_type| can_hold_shared(checker, walk, &result_type));
    let slot_store = find_slot_store(checker, node_id);
    let keeps_shares =
        result_shares || matches!(body_ref, BodyRef::Builtin(_)) || slot_store.is_some();

    let mut argument_shares = Vec::new();
    let mut has_written = false;
    for argument in arguments {
        if argument.is_mutable {
            evaluate_place_parts(checker, arena, walk, argument.value);
            if let Some(place) = find_place(checker, arena, walk, argument.value) {
                note_use(walk, place, argument.pos, false);
                has_written = true;
            }
            if keeps_shares {
                argument_shares.push(Vec::new());
            }
        } else if keeps_shares {
            argument_shares.push(evaluate(checker, arena, walk, argument.value));
        } else {
            evaluate_ignored(checker, arena, walk, argument.value);
        }
    }
    if has_written {
        for argument in arguments {
            if !argument.is_mutable {
                continue;
            }
            if let Some(place) = find_place(checker, arena, walk, argument.value) {
                let site = add_site(
                    walk,
                    WriteSite {
                        pos: argument.pos,
                        end: find_place_end(arena, argument.value),
                        kind: SITE_CALL,
                        place: place.text,
                        operator: SmolStr::default(),
                        callee: Some(callee),
                        more: arguments.len() > 1,
                    },
                );
                let is_builtin = matches!(body_ref, BodyRef::Builtin(_));
                let mode = if is_builtin {
                    WRITE_CONTAINER
                } else {
                    WRITE_DEEP
                };
                note_write(checker, arena, walk, place, mode, site);
                if is_builtin {
                    keep_arguments(checker, arena, walk, place, arguments, &argument_shares);
                }
            }
        }
    }
    if let Some(store) = slot_store {
        let stored = keep_stored_value(checker, arena, walk, arguments, &argument_shares, store);
        if store.holder < 0 && result_shares {
            return stored;
        }
    }
    if !result_shares {
        return Vec::new();
    }
    if matches!(body_ref, BodyRef::Builtin(_)) && is_copy_call(checker, arena, call) {
        return Vec::new();
    }
    if matches!(body_ref, BodyRef::Constructor(_, _)) {
        return argument_shares.into_iter().flatten().collect();
    }
    let awaited = matches!(arena[call], Expr::AwaitExpr { .. });
    let handle_result = matches!(
        get_node_type(checker, node_id),
        Some(Type::TAsync(_) | Type::TAsyncGenerator(_))
    );
    if !awaited && handle_result {
        return argument_shares.into_iter().flatten().collect();
    }
    if let Some(shared_argument) = find_shared_argument(checker, arena, call) {
        let shared_id = arena[shared_argument].id();
        for (index, argument) in arguments.iter().enumerate() {
            if arena[argument.value].id() == shared_id {
                return argument_shares[index].clone();
            }
        }
    }
    Vec::new()
}

fn keep_stored_value(
    checker: &Checker,
    arena: &AstArena,
    walk: &mut WriteWalk,
    arguments: &[Arg],
    argument_shares: &[Vec<ValueShare>],
    store: SlotStore,
) -> Vec<ValueShare> {
    let Ok(value_slot) = usize::try_from(store.value) else {
        return Vec::new();
    };
    if value_slot >= argument_shares.len() {
        return Vec::new();
    }
    let stored = argument_shares[value_slot].clone();
    let Ok(holder_slot) = usize::try_from(store.holder) else {
        return stored;
    };
    if holder_slot >= arguments.len() {
        return stored;
    }
    let holder_argument = &arguments[holder_slot];
    let mut holders = Vec::new();
    if holder_argument.is_mutable {
        if let Some(place) = find_place(checker, arena, walk, holder_argument.value) {
            holders.push(place);
        }
    } else {
        for share in &argument_shares[holder_slot] {
            holders.push(share.place);
        }
    }
    let origin = add_origin(walk, Some(arguments[value_slot].value));
    for holder in holders {
        for share in &stored {
            let element = extend_place(&mut walk.places, holder, &format!("[]{}", share.suffix));
            add_pair(walk, element, share.place, origin, share.tracked);
        }
    }
    stored
}

fn keep_arguments(
    checker: &Checker,
    arena: &AstArena,
    walk: &mut WriteWalk,
    container: Place,
    arguments: &[Arg],
    argument_shares: &[Vec<ValueShare>],
) {
    for (index, argument) in arguments.iter().enumerate() {
        if argument.is_mutable {
            continue;
        }
        if let Some(value_type) = get_node_type(checker, arena[argument.value].id()).cloned()
            && !can_share_known(checker, walk, &value_type)
        {
            continue;
        }
        for share in &argument_shares[index] {
            let element = extend_place(&mut walk.places, container, &format!("[]{}", share.suffix));
            add_pair(walk, element, share.place, -1, share.tracked);
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "arrow analysis tracks node id, span, parameters, body, and block"
)]
fn walk_arrow(
    checker: &Checker,
    arena: &AstArena,
    walk: &mut WriteWalk,
    node_id: NodeId,
    pos: Pos,
    parameters: &[Param],
    body: Option<ExprId>,
    block: Option<&Block>,
) -> Vec<ValueShare> {
    let outer_state = std::mem::replace(&mut walk.state, create_live_state());
    let outer_inside = walk.in_block_value;
    walk.in_block_value = false;
    walk.arrow_depth += 1;
    for parameter in parameters {
        note_declared(checker, walk, parameter.id);
    }
    if let Some(value) = body {
        evaluate_ignored(checker, arena, walk, value);
    }
    if let Some(arrow_block) = block {
        walk_block(checker, arena, walk, arrow_block);
    }
    walk.arrow_depth -= 1;
    walk.state = outer_state;
    walk.in_block_value = outer_inside;

    let info = &checker.bodies[checker.body];
    let mut shares = Vec::new();
    if let Some(&closure) = info.closure_index.get(&node_id) {
        let captures = &info.closures[closure].captures;
        let changed = &info.closures[closure].ref_captures;
        for &captured in captures {
            let place = create_local_place(captured);
            note_use(walk, place, pos, false);
            if !changed.contains(&captured) {
                shares.push(ValueShare {
                    suffix: String::new(),
                    place,
                    tracked: true,
                });
            }
        }
        for &captured in changed {
            let place = create_local_place(captured);
            let site = add_site(
                walk,
                WriteSite {
                    pos,
                    end: pos,
                    kind: SITE_ARROW,
                    place: place.text,
                    operator: SmolStr::default(),
                    callee: None,
                    more: false,
                },
            );
            note_write(checker, arena, walk, place, WRITE_DEEP, site);
        }
    }
    shares
}

fn report_found(
    checker: &mut Checker,
    arena: &AstArena,
    walk: &WriteWalk,
    error_places: &Map<String, Vec<Pos>>,
) {
    for rename in &walk.renames {
        report_error_fix(
            checker,
            rename.pos,
            "E0971",
            rename.fixes.clone(),
            &rename.message,
        );
    }
    if walk.found.is_empty() && walk.held_writes.is_empty() {
        return;
    }
    let mut by_site: Map<usize, FoundWrite> = Map::default();
    for &write in &walk.found {
        by_site.insert(write.site, write);
    }
    for &write in &walk.held_writes {
        by_site.entry(write.site).or_insert(write);
    }
    let file = checker.scopes[checker.current].file.as_str().to_owned();
    let check_places = !error_places.is_empty();
    for (index, site) in walk.sites.iter().enumerate() {
        if let Some(&found) = by_site.get(&index) {
            if check_places && has_error_inside(error_places, &file, site) {
                continue;
            }
            report_shared_write(checker, arena, walk, site, found);
        }
    }
}

fn write_site_text(
    checker: &Checker,
    arena: &AstArena,
    places: &PlaceTable,
    site: &WriteSite,
) -> String {
    let text = write_text(checker, places, site.place);
    if site.kind == SITE_COMPOUND {
        if site.operator == "++" || site.operator == "--" {
            return format!("{text}{}", site.operator);
        }
        return format!("{text} {} ...", site.operator);
    }
    if site.kind == SITE_CALL {
        let callee = site.callee.map_or_else(
            || "the call".to_owned(),
            |callee_expr| write_callee_text(arena, callee_expr),
        );
        let more = if site.more { ", ..." } else { "" };
        return format!("{callee}(mutable {text}{more})");
    }
    if site.kind == SITE_ARROW {
        return format!(
            "the arrow function at line {}, which changes {text},",
            site.pos.line
        );
    }
    format!("{text} = ...")
}

fn report_shared_write(
    checker: &mut Checker,
    arena: &AstArena,
    walk: &WriteWalk,
    site: &WriteSite,
    found: FoundWrite,
) {
    let origin = usize::try_from(found.origin)
        .ok()
        .map(|slot| walk.origins[slot]);
    let fixes = build_copy_fix(checker, arena, origin);
    let other = write_text(checker, &walk.places, found.other.text);
    let start = format!(
        "{} may change {}",
        write_site_text(checker, arena, &walk.places, site),
        write_text(checker, &walk.places, found.hit.text)
    );
    let advice = if fixes.is_empty() {
        "; no fix is offered here: copy the value by hand where the sharing starts, or end the sharing before the write"
    } else {
        "; take a copy where it is shared, with copy(...)"
    };
    let message = match found.reason {
        LiveReason::LaterUse(line) => {
            format!("{start}, which {other} still uses at line {line}{advice}")
        }
        LiveReason::ScopeEnd(line) => {
            format!(
                "{start}, which {other} still holds until its block ends at line {line}{advice}"
            )
        }
        LiveReason::Parameter => {
            format!("{start}, which {other} still holds for the caller{advice}")
        }
        LiveReason::Captured => {
            format!("{start}, which captured {other} still holds{advice}")
        }
        LiveReason::Cell => format!("{start}, which the cell {other} still holds{advice}"),
        LiveReason::Constant => {
            format!("{start}, which constant {other} still holds{advice}")
        }
        LiveReason::Loop => {
            format!(
                "{start}, which the loop over {other} still holds; change it after the loop, or loop over a copy(...)"
            )
        }
    };
    report_error_fix(checker, site.pos, "E0978", fixes, &message);
}

fn build_copy_fix(checker: &Checker, arena: &AstArena, origin: Option<ExprId>) -> Vec<Fix> {
    let Some(value) = origin else {
        return Vec::new();
    };
    if is_copy_call(checker, arena, value) {
        return Vec::new();
    }
    let value_id = arena[value].id();
    if let Some(value_type) = get_node_type(checker, value_id)
        && !can_share_type(checker, value_type)
    {
        return Vec::new();
    }
    let scope = &checker.scopes[checker.current];
    if let Some(&end) = scope.facts.value_ends.get(&value_id) {
        let start = find_expression_start(arena, value);
        return vec![create_fix(
            "copy the shared value",
            vec![insert_at(start, "copy("), insert_at(end, ")")],
        )];
    }
    Vec::new()
}
