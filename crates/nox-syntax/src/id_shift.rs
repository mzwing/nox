//! Flat `NodeId` shifting for arena-backed ASTs and `SourceFacts`

use std::sync::Arc;

use rustc_hash::{FxHashMap, FxHashSet};

use crate::ast::{Decl, Expr, File, NodeId, Param, Pattern, SourceFacts, Stmt};
use crate::parser::Parsed;

/// Shifts every AST `NodeId` and `SourceFacts` id entry in `parsed` by `delta`, advancing `next_id`
pub fn shift_parsed_ids(parsed: &mut Parsed, delta: NodeId) {
    if delta == 0 {
        return;
    }
    let file = Arc::make_mut(&mut parsed.file);
    shift_file(file, delta);
    shift_facts(&mut file.facts, delta);
    parsed.next_id += delta;
}

fn shift_file(file: &mut File, delta: NodeId) {
    let arena = Arc::make_mut(&mut file.arena);
    for expression in arena.exprs_mut() {
        shift_expr_ids(expression, delta);
    }
    for statement in arena.stmts_mut() {
        shift_stmt_ids(statement, delta);
    }
    for pattern in arena.patterns_mut() {
        shift_pattern_id(pattern, delta);
    }
    if file.declarations.iter().any(decl_has_params) {
        if let Some(slice) = Arc::get_mut(&mut file.declarations) {
            for declaration in slice {
                shift_decl_params(declaration, delta);
            }
        } else {
            let mut cloned = file.declarations.to_vec();
            for declaration in &mut cloned {
                shift_decl_params(declaration, delta);
            }
            file.declarations = Arc::from(cloned);
        }
    }
}

fn decl_has_params(declaration: &Decl) -> bool {
    match declaration {
        Decl::Func(func) => !func.parameters.is_empty(),
        Decl::Trait(trait_decl) => trait_decl
            .functions
            .iter()
            .any(|func| !func.parameters.is_empty()),
        Decl::Impl(impl_decl) => impl_decl
            .functions
            .iter()
            .any(|func| !func.parameters.is_empty()),
        _ => false,
    }
}

fn shift_decl_params(declaration: &mut Decl, delta: NodeId) {
    match declaration {
        Decl::Func(func) => shift_params(&mut Arc::make_mut(func).parameters, delta),
        Decl::Trait(trait_decl) => {
            for func in &mut Arc::make_mut(trait_decl).functions {
                shift_params(&mut Arc::make_mut(func).parameters, delta);
            }
        }
        Decl::Impl(impl_decl) => {
            for func in &mut Arc::make_mut(impl_decl).functions {
                shift_params(&mut Arc::make_mut(func).parameters, delta);
            }
        }
        Decl::Const(_)
        | Decl::Struct(_)
        | Decl::Enum(_)
        | Decl::Distinct(_)
        | Decl::Alias(_)
        | Decl::Test(_) => {}
    }
}

fn shift_params(parameters: &mut [Param], delta: NodeId) {
    for param in parameters {
        param.id += delta;
    }
}

fn shift_expr_ids(expression: &mut Expr, delta: NodeId) {
    match expression {
        Expr::IntLit { id, .. }
        | Expr::FloatLit { id, .. }
        | Expr::StringLit { id, .. }
        | Expr::CharLit { id, .. }
        | Expr::BoolLit { id, .. }
        | Expr::TemplateLit { id, .. }
        | Expr::TemplateParts { id, .. }
        | Expr::Ident { id, .. }
        | Expr::FieldExpr { id, .. }
        | Expr::IsExpr { id, .. }
        | Expr::IndexExpr { id, .. }
        | Expr::MapLit { id, .. }
        | Expr::CallExpr { id, .. }
        | Expr::UnaryExpr { id, .. }
        | Expr::BinaryExpr { id, .. }
        | Expr::StructLit { id, .. }
        | Expr::ArrayLit { id, .. }
        | Expr::MatchExpr { id, .. }
        | Expr::BlockExpr { id, .. }
        | Expr::AwaitExpr { id, .. }
        | Expr::AsyncExpr { id, .. } => *id += delta,
        Expr::ArrowExpr { id, data, .. } => {
            *id += delta;
            shift_params(&mut data.parameters, delta);
        }
    }
}

fn shift_stmt_ids(statement: &mut Stmt, delta: NodeId) {
    match statement {
        Stmt::VarStmt(data) => data.id += delta,
        Stmt::ForStmt(data) => {
            data.id += delta;
            if let Some(loop_ref) = &mut data.reference
                && !loop_ref.index_name.is_empty()
            {
                loop_ref.index_id += delta;
            }
        }
        Stmt::YieldStmt(data) => {
            if let Some(yield_binding) = &mut data.binding {
                yield_binding.id += delta;
            }
        }
        Stmt::BlockStmt(_)
        | Stmt::AssignStmt { .. }
        | Stmt::CompoundAssignStmt { .. }
        | Stmt::ExprStmt { .. }
        | Stmt::ReturnStmt { .. }
        | Stmt::IfStmt(_)
        | Stmt::WhileStmt(_)
        | Stmt::CForStmt(_)
        | Stmt::BreakStmt { .. }
        | Stmt::ContinueStmt { .. } => {}
    }
}

const fn shift_pattern_id(pattern: &mut Pattern, delta: NodeId) {
    match pattern {
        Pattern::PatWildcard { id, .. }
        | Pattern::PatName { id, .. }
        | Pattern::PatCtor { id, .. }
        | Pattern::PatStruct { id, .. }
        | Pattern::PatTuple { id, .. }
        | Pattern::PatArray { id, .. }
        | Pattern::PatLit { id, .. }
        | Pattern::PatOr { id, .. }
        | Pattern::PatCompare { id, .. } => *id += delta,
    }
}

fn shift_facts(facts: &mut SourceFacts, delta: NodeId) {
    shift_id_map(&mut facts.name_positions, delta);
    shift_id_set(&mut facts.shorthand_ids, delta);
    shift_id_map(&mut facts.call_ends, delta);
    shift_id_set(&mut facts.tagged_calls, delta);
    shift_id_map(&mut facts.value_ends, delta);
    shift_id_map(&mut facts.let_positions, delta);
}

fn shift_id_map<V>(map: &mut FxHashMap<NodeId, V>, delta: NodeId) {
    if map.is_empty() {
        return;
    }
    let old = std::mem::take(map);
    map.reserve(old.len());
    for (id, value) in old {
        map.insert(id + delta, value);
    }
}

fn shift_id_set(set: &mut FxHashSet<NodeId>, delta: NodeId) {
    if set.is_empty() {
        return;
    }
    let old = std::mem::take(set);
    set.reserve(old.len());
    for id in old {
        set.insert(id + delta);
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::shift_parsed_ids;
    use crate::ast::{Decl, DistinctDecl, FuncDecl, NodeId, Stmt};
    use crate::{astdump, idcheck, parser};

    fn find_distinct<'a>(file: &'a crate::ast::File, name: &str) -> &'a DistinctDecl {
        file.declarations
            .iter()
            .find_map(|decl| match decl {
                Decl::Distinct(distinct) if distinct.name == name => Some(distinct.as_ref()),
                _ => None,
            })
            .unwrap_or_else(|| panic!("missing distinct type {name}"))
    }

    fn find_func<'a>(file: &'a crate::ast::File, name: &str) -> &'a FuncDecl {
        file.declarations
            .iter()
            .find_map(|decl| match decl {
                Decl::Func(func) if func.name == name => Some(func.as_ref()),
                _ => None,
            })
            .unwrap_or_else(|| panic!("missing function {name}"))
    }

    fn for_index_ids<'a>(file: &'a crate::ast::File, func: &FuncDecl) -> Vec<(&'a str, NodeId)> {
        let Some(body) = func.body.as_ref() else {
            panic!("expected body on function {}", func.name);
        };
        body.statements
            .iter()
            .filter_map(|&stmt_id| match &file.arena[stmt_id] {
                Stmt::ForStmt(data) => data
                    .reference
                    .as_ref()
                    .map(|loop_ref| (loop_ref.index_name.as_str(), loop_ref.index_id)),
                _ => None,
            })
            .collect()
    }

    fn sorted_map<V: Clone>(map: &rustc_hash::FxHashMap<NodeId, V>) -> BTreeMap<NodeId, V> {
        map.iter().map(|(&id, value)| (id, value.clone())).collect()
    }

    fn sorted_set(set: &rustc_hash::FxHashSet<NodeId>) -> Vec<NodeId> {
        let mut ids: Vec<NodeId> = set.iter().copied().collect();
        ids.sort_unstable();
        ids
    }

    #[test]
    fn shift_parsed_ids_matches_direct_parse_with_offset() {
        let source = "\
struct Point { x: int = 1, y: int = 2 }
enum OptionBox { Empty, Full(value: int) }
distinct type Positive = int
    requires >= 1
const K = 40 + 2
function* gen(xs: Array<int>): Stream<int> uses alloc {
    for (mutable item of xs) {
        yield item
    }
    for (let mutItem of xs) {
        if (mutItem > 0) {
            continue
        }
    }
    for (const #[idx, mutable val] of xs) {
        const bound = yield val + idx
        if (bound > 0) {
            break
        }
    }
}
trait Show {
    function show(self: Point): string
}
implement Show for Point {
    function show(self: Point): string {
        return `p=${self.x}`
    }
}
function tag(parts: Array<string>, vals: Array<int>): string {
    return parts[0]
}
export function run(a: int = 3): int {
    const p = Point { x: a, y: 4 }
    let { x } = p
    const #[u, v] = #[1, 2]
    const arr = [10, 20]
    const m = Map { \"k\": x + u + v }
    const c = (z: int) => z * 2
    const cond = c(1) > 0 ? true : false
    const asyncBlock = async {
        return await compute(arr[0])
    }
    const tagged = tag`hello ${x}`
    const matched = match (arr) {
        [first, ...rest] if (first > 0) => first
        [_, _] | [] => 0
    }
    while (cond) {
        x = matched
        break
    }
    for (let i = 0; i < 1; i++) {
        continue
    }
    unsafe {
        const _n = K
    }
    return m[\"k\"] + (cond is true ? 1 : 0)
}
function compute(n: int): int { return n }
test \"ids\" {
    const _v = run()
}
";
        let delta = 1337;
        let mut shifted =
            parser::parse(source, 0).unwrap_or_else(|err| panic!("parse(0): {}", err.message));
        let initial_next_id = shifted.next_id;
        shift_parsed_ids(&mut shifted, 0);
        assert_eq!(shifted.next_id, initial_next_id, "delta 0 must be a no-op");
        shift_parsed_ids(&mut shifted, delta);

        let direct = parser::parse(source, delta)
            .unwrap_or_else(|err| panic!("parse({delta}): {}", err.message));

        assert_eq!(shifted.next_id, direct.next_id, "next_id must match");
        assert_eq!(
            astdump::dump(&shifted.file),
            astdump::dump(&direct.file),
            "AST dump must remain identical"
        );
        let shifted_ids = idcheck::collect_ids(&shifted.file);
        let direct_ids = idcheck::collect_ids(&direct.file);
        assert_eq!(shifted_ids, direct_ids, "collected AST NodeIds must match");
        assert_eq!(
            idcheck::check_id_list(&shifted_ids, delta, shifted.next_id),
            Ok(direct_ids.len()),
            "shifted ids must fill [delta, next_id) cleanly"
        );

        assert_eq!(
            sorted_map(&shifted.file.facts.name_positions),
            sorted_map(&direct.file.facts.name_positions),
            "name_positions mismatch"
        );
        assert_eq!(
            sorted_set(&shifted.file.facts.shorthand_ids),
            sorted_set(&direct.file.facts.shorthand_ids),
            "shorthand_ids mismatch"
        );
        assert_eq!(
            sorted_map(&shifted.file.facts.call_ends),
            sorted_map(&direct.file.facts.call_ends),
            "call_ends mismatch"
        );
        assert_eq!(
            sorted_set(&shifted.file.facts.tagged_calls),
            sorted_set(&direct.file.facts.tagged_calls),
            "tagged_calls mismatch"
        );
        assert_eq!(
            sorted_map(&shifted.file.facts.value_ends),
            sorted_map(&direct.file.facts.value_ends),
            "value_ends mismatch"
        );
        assert_eq!(
            sorted_map(&shifted.file.facts.let_positions),
            sorted_map(&direct.file.facts.let_positions),
            "let_positions mismatch"
        );

        let shifted_dist = find_distinct(&shifted.file, "Positive");
        let direct_dist = find_distinct(&direct.file, "Positive");
        assert_eq!(
            shifted.file.arena[shifted_dist.refinement[0]].id(),
            direct.file.arena[direct_dist.refinement[0]].id(),
            "DistinctDecl.refinement pattern NodeId mismatch"
        );
        let shifted_run = find_func(&shifted.file, "run");
        let direct_run = find_func(&direct.file, "run");
        assert_eq!(
            shifted_run.parameters[0]
                .default
                .map(|id| shifted.file.arena[id].id()),
            direct_run.parameters[0]
                .default
                .map(|id| direct.file.arena[id].id()),
            "Param.default Expr NodeId mismatch"
        );
        let shifted_for_indices = for_index_ids(&shifted.file, find_func(&shifted.file, "gen"));
        let direct_for_indices = for_index_ids(&direct.file, find_func(&direct.file, "gen"));
        assert_eq!(
            shifted_for_indices, direct_for_indices,
            "ForStmt LoopReference index_id mismatch"
        );
        assert_eq!(
            shifted_for_indices.len(),
            2,
            "expected 2 LoopReference entries"
        );
        assert_eq!(
            shifted_for_indices[0],
            ("", -1),
            "unindexed ForStmt sentinel -1 must stay unshifted"
        );
        assert_eq!(
            shifted_for_indices[1].0, "idx",
            "expected indexed ForStmt entry"
        );
        assert!(
            shifted_for_indices[1].1 >= delta,
            "indexed ForStmt NodeId must shift by delta"
        );
    }

    #[test]
    fn shift_parsed_ids_survives_deep_ast_on_2mib_thread() {
        let mut source = String::from("function chain(x: int): int {\n    return ");
        for _ in 0..2200 {
            source.push_str("1 + ");
        }
        source.push_str("x\n}\n");
        let parsed =
            parser::parse(&source, 0).unwrap_or_else(|err| panic!("parse: {}", err.message));
        let expected =
            parser::parse(&source, 500).unwrap_or_else(|err| panic!("parse: {}", err.message));
        let handle = std::thread::Builder::new()
            .stack_size(2 * 1024 * 1024)
            .spawn(move || {
                let mut shifted = parsed;
                shift_parsed_ids(&mut shifted, 500);
                shifted
            })
            .unwrap_or_else(|err| panic!("spawn failed: {err}"));
        let shifted = handle
            .join()
            .unwrap_or_else(|_| panic!("deep shift_parsed_ids overflowed stack"));
        assert_eq!(shifted.next_id, expected.next_id, "deep next_id mismatch");
        assert_eq!(
            idcheck::collect_ids(&shifted.file),
            idcheck::collect_ids(&expected.file),
            "deep shifted NodeIds mismatch"
        );
    }
}
