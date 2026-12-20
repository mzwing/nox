//! Package query model (`def`, `interface`, `refs`, `callers`, `recursion`) ported from `tools/query.nra`

use std::borrow::Cow;
use std::sync::Arc;
use std::thread;

use nox_check::check::analysis::effects::EffectState;
use nox_check::check::check::{self, BodyRef, BodyRoot, Checker};
use nox_check::check::genericimpl;
use nox_check::types::Type;
use nox_db::CheckedProgram;
use nox_project::modules::{Package, SourceModule};
use nox_syntax::ast::{Decl, FuncDecl, NodeId, Pos};
use nox_syntax::line_index::LineIndex;
use rustc_hash::{FxBuildHasher, FxHashMap};
use smol_str::SmolStr;

use crate::query_json::{self, InterfaceEntry, Location};
use crate::sites::{self, Site, SiteKind};
use crate::{query_graph, query_std, signature};

const PARALLEL_VIEW_THRESHOLD: usize = 8;

#[derive(Debug)]
pub(crate) struct ModuleView<'a> {
    pub(crate) module: &'a SourceModule,
    pub(crate) sites: Cow<'a, [Site]>,
    pub(crate) line_index: Cow<'a, LineIndex>,
    pub(crate) bodies: Cow<'a, [i32]>,
    pub(crate) body_intervals: Cow<'a, [(NodeId, NodeId, i32)]>,
}

/// Reverse index mapping symbol targets to sorted, deduplicated uses
#[derive(Debug, Default)]
pub(crate) struct ReverseRefIndex {
    functions: FxHashMap<i32, Vec<Use>>,
    consts: FxHashMap<i32, Vec<Use>>,
    variants: FxHashMap<(SmolStr, SmolStr, i32), Vec<Use>>,
}

impl ReverseRefIndex {
    /// Returns sorted, deduplicated reference sites for `target`
    #[must_use]
    pub(crate) fn uses_for(&self, target: &Target) -> &[Use] {
        match target {
            Target::Function(index) => self.functions.get(index).map_or(&[], Vec::as_slice),
            Target::Const(index) => self.consts.get(index).map_or(&[], Vec::as_slice),
            Target::Variant {
                module,
                enum_name,
                variant,
            } => i32::try_from(*variant)
                .ok()
                .and_then(|v| {
                    self.variants
                        .get(&(SmolStr::new(module), SmolStr::new(enum_name), v))
                })
                .map_or(&[], Vec::as_slice),
        }
    }
}

/// Precomputed navigation site index, declarations, and reverse refs cached on [`CheckedProgram`]
#[derive(Debug)]
pub(crate) struct CachedPackageViews {
    order: Vec<usize>,
    sites: Vec<Vec<Site>>,
    bodies: Vec<Vec<i32>>,
    body_intervals: Vec<Vec<(NodeId, NodeId, i32)>>,
    pub(crate) declared: Vec<Declared>,
    pub(crate) file_to_view: FxHashMap<String, usize>,
    source_to_view: FxHashMap<String, usize>,
    pub(crate) declared_by_qualified: FxHashMap<String, usize>,
    reverse_refs: ReverseRefIndex,
}

impl CachedPackageViews {
    fn view_at<'a>(&'a self, program: &'a CheckedProgram, index: usize) -> ModuleView<'a> {
        let module = &program.package.modules[self.order[index]];
        ModuleView {
            module,
            sites: Cow::Borrowed(&self.sites[index]),
            line_index: Cow::Borrowed(module.parsed.line_index()),
            bodies: Cow::Borrowed(&self.bodies[index]),
            body_intervals: Cow::Borrowed(&self.body_intervals[index]),
        }
    }

    /// Borrows `ModuleView` slices referencing `program`'s ASTs and cached indices
    #[must_use]
    pub(crate) fn views<'a>(&'a self, program: &'a CheckedProgram) -> Vec<ModuleView<'a>> {
        (0..self.order.len())
            .map(|index| self.view_at(program, index))
            .collect()
    }

    /// Returns the view index matching `file`, if present
    #[must_use]
    pub(crate) fn view_index_for_file(&self, file: &str) -> Option<usize> {
        self.file_to_view.get(file).copied()
    }

    /// Returns the view index matching `source` path, if present
    #[must_use]
    pub(crate) fn view_index_for_source(&self, source: &str) -> Option<usize> {
        self.source_to_view.get(source).copied()
    }

    /// Borrows a single `ModuleView` matching package-relative `file`, if present
    #[must_use]
    pub(crate) fn view_for_file<'a>(
        &'a self,
        program: &'a CheckedProgram,
        file: &str,
    ) -> Option<ModuleView<'a>> {
        self.view_index_for_file(file)
            .map(|index| self.view_at(program, index))
    }

    /// Borrows a single `ModuleView` matching filesystem `source` path, if present
    #[must_use]
    pub(crate) fn view_for_source<'a>(
        &'a self,
        program: &'a CheckedProgram,
        source: &str,
    ) -> Option<ModuleView<'a>> {
        self.view_index_for_source(source)
            .map(|index| self.view_at(program, index))
    }

    /// Returns the first declaration matching `qualified`, if present
    #[must_use]
    #[cfg(test)]
    pub(crate) fn declared_by_qualified(&self, qualified: &str) -> Option<&Declared> {
        self.declared_by_qualified
            .get(qualified)
            .map(|&index| &self.declared[index])
    }

    /// Returns precomputed reference sites for `target`
    #[must_use]
    pub(crate) fn uses_for(&self, target: &Target) -> &[Use] {
        self.reverse_refs.uses_for(target)
    }
}

/// Returns the shared [`CachedPackageViews`] for `program`, initializing once on demand
///
/// # Panics
/// Panics only if `program.ide_views` was pre-populated with an unexpected type
#[must_use]
pub(crate) fn cached_package_views_for<'a>(
    program: &'a CheckedProgram,
    is_cancelled: &(dyn Fn() -> bool + Sync),
    interrupt: &(dyn Fn() + Sync),
) -> &'a CachedPackageViews {
    let any = program.ide_views.get_or_init(|| {
        let order = non_std_module_order(&program.package);
        let views = build_views_for_order(
            Some(&program.checker),
            &program.package,
            &order,
            is_cancelled,
            interrupt,
        );
        let declared = list_declarations(&views);
        let reverse_refs = build_reverse_ref_index(&program.checker, &views);
        let mut file_to_view = FxHashMap::with_capacity_and_hasher(views.len(), FxBuildHasher);
        let mut source_to_view = FxHashMap::with_capacity_and_hasher(views.len(), FxBuildHasher);
        let mut sites = Vec::with_capacity(views.len());
        let mut bodies = Vec::with_capacity(views.len());
        let mut body_intervals = Vec::with_capacity(views.len());
        for (index, view) in views.into_iter().enumerate() {
            file_to_view
                .entry(view.module.file.clone())
                .or_insert(index);
            source_to_view
                .entry(view.module.source.clone())
                .or_insert(index);
            sites.push(view.sites.into_owned());
            bodies.push(view.bodies.into_owned());
            body_intervals.push(view.body_intervals.into_owned());
        }
        let mut declared_by_qualified =
            FxHashMap::with_capacity_and_hasher(declared.len(), FxBuildHasher);
        for (index, entry) in declared.iter().enumerate() {
            declared_by_qualified
                .entry(entry.qualified.clone())
                .or_insert(index);
        }
        Arc::new(CachedPackageViews {
            order,
            sites,
            bodies,
            body_intervals,
            declared,
            file_to_view,
            source_to_view,
            declared_by_qualified,
            reverse_refs,
        })
    });
    let any_ref: &(dyn std::any::Any + Send + Sync) = &**any;
    any_ref
        .downcast_ref::<CachedPackageViews>()
        .expect("CheckedProgram.ide_views holds CachedPackageViews")
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Declared {
    pub(crate) qualified: String,
    pub(crate) kind: String,
    pub(crate) names: Vec<String>,
    pub(crate) location: Location,
    pub(crate) view: usize,
    pub(crate) declaration: usize,
    pub(crate) member: isize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Target {
    Function(i32),
    Const(i32),
    Variant {
        module: String,
        enum_name: String,
        variant: isize,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Use {
    pub(crate) view: usize,
    pub(crate) location: Location,
    pub(crate) name: String,
}

#[cfg(test)]
#[must_use]
pub(crate) fn build_views_for<'a>(
    checker: Option<&Checker>,
    package: &'a Package,
    interrupt: &(dyn Fn() + Sync),
) -> Vec<ModuleView<'a>> {
    let order = non_std_module_order(package);
    build_views_for_order(checker, package, &order, &|| false, interrupt)
}

fn non_std_module_order(package: &Package) -> Vec<usize> {
    let mut order: Vec<usize> = package
        .modules
        .iter()
        .enumerate()
        .filter(|(_, module)| !module.path.starts_with("std/"))
        .map(|(index, _)| index)
        .collect();
    order.sort_by(|&left, &right| package.modules[left].file.cmp(&package.modules[right].file));
    order
}

fn build_views_for_order<'a>(
    checker: Option<&Checker>,
    package: &'a Package,
    order: &[usize],
    is_cancelled: &(dyn Fn() -> bool + Sync),
    interrupt: &(dyn Fn() + Sync),
) -> Vec<ModuleView<'a>> {
    let mut bodies_by_module = checker.map(group_bodies_by_module);
    let workers = if order.len() >= PARALLEL_VIEW_THRESHOLD {
        thread::available_parallelism()
            .map_or(1, std::num::NonZeroUsize::get)
            .min(order.len())
    } else {
        1
    };
    if workers < 2 {
        let mut views = Vec::with_capacity(order.len());
        for &module_index in order {
            interrupt();
            let module = &package.modules[module_index];
            let bodies = bodies_by_module
                .as_mut()
                .and_then(|map| map.remove(module.path.as_str()))
                .unwrap_or_default();
            views.push(build_module_view_with_bodies(checker, module, bodies));
        }
        return views;
    }

    let mut pairs: Vec<(usize, Vec<i32>)> = order
        .iter()
        .map(|&module_index| {
            let path = package.modules[module_index].path.as_str();
            let bodies = bodies_by_module
                .as_mut()
                .and_then(|map| map.remove(path))
                .unwrap_or_default();
            (module_index, bodies)
        })
        .collect();
    let mut slots: Vec<Option<ModuleView<'a>>> = (0..pairs.len()).map(|_| None).collect();
    let chunk_len = pairs.len().div_ceil(workers);
    // Scoped worker threads return early on cancel so caller interrupt() raises Cancelled
    thread::scope(|scope| {
        for (slot_chunk, pair_chunk) in slots.chunks_mut(chunk_len).zip(pairs.chunks_mut(chunk_len))
        {
            scope.spawn(move || {
                for (slot, (module_index, bodies)) in
                    slot_chunk.iter_mut().zip(pair_chunk.iter_mut())
                {
                    if is_cancelled() {
                        return;
                    }
                    let module = &package.modules[*module_index];
                    *slot = Some(build_module_view_with_bodies(
                        checker,
                        module,
                        std::mem::take(bodies),
                    ));
                }
            });
        }
    });
    interrupt();
    slots.into_iter().flatten().collect()
}

fn group_bodies_by_module(checker: &Checker) -> FxHashMap<&str, Vec<i32>> {
    let mut by_module: FxHashMap<&str, Vec<i32>> = FxHashMap::default();
    for (body_index, body) in checker.bodies.iter().enumerate() {
        if body.type_arguments.is_empty()
            && let Ok(index) = i32::try_from(body_index)
        {
            by_module
                .entry(body.module.as_str())
                .or_default()
                .push(index);
        }
    }
    by_module
}

fn build_module_view_with_bodies<'a>(
    checker: Option<&Checker>,
    module: &'a SourceModule,
    bodies: Vec<i32>,
) -> ModuleView<'a> {
    let sites = sites::collect_sites(&module.parsed.ast, &module.parsed.tokens);
    let line_index = module.parsed.line_index();
    let body_intervals =
        checker.map_or_else(Vec::new, |checker| build_body_intervals(checker, &bodies));
    ModuleView {
        module,
        sites: Cow::Owned(sites),
        line_index: Cow::Borrowed(line_index),
        bodies: Cow::Owned(bodies),
        body_intervals: Cow::Owned(body_intervals),
    }
}

fn build_body_intervals(checker: &Checker, bodies: &[i32]) -> Vec<(NodeId, NodeId, i32)> {
    let mut disjoint: Vec<(NodeId, NodeId, i32)> = Vec::with_capacity(bodies.len());
    for &body_index in bodies {
        let body = &checker.bodies[body_index];
        let len = body.types.len();
        if len <= 0 {
            continue;
        }
        let start = body.first;
        let end = body.first + len - 1;
        if disjoint
            .last()
            .is_none_or(|&(_, prev_end, _)| prev_end < start)
        {
            disjoint.push((start, end, body_index));
            continue;
        }
        let pos = disjoint.partition_point(|&(_, prev_end, _)| prev_end < start);
        let mut additions = Vec::new();
        let mut gap_start = start;
        let mut insert_at = pos;
        let mut exhausted = false;
        for &(ex_start, ex_end, _) in &disjoint[pos..] {
            if ex_start > end {
                break;
            }
            if gap_start < ex_start {
                additions.push((insert_at, (gap_start, ex_start - 1, body_index)));
                insert_at += 1;
            }
            insert_at += 1;
            if ex_end >= end {
                exhausted = true;
                break;
            }
            gap_start = ex_end + 1;
        }
        if !exhausted && gap_start <= end {
            additions.push((insert_at, (gap_start, end, body_index)));
        }
        for (idx, interval) in additions {
            disjoint.insert(idx, interval);
        }
    }
    disjoint
}

#[must_use]
pub(crate) fn find_node_body(view: &ModuleView<'_>, node_id: NodeId) -> Option<i32> {
    let intervals = &view.body_intervals;
    let pos = intervals.partition_point(|&(start, ..)| start <= node_id);
    pos.checked_sub(1).and_then(|idx| {
        let (_, end, body_index) = intervals[idx];
        (node_id <= end).then_some(body_index)
    })
}

fn site_body_and_ref<'a>(
    checker: &'a Checker,
    view: &ModuleView<'_>,
    site: &Site,
) -> Option<(i32, &'a BodyRef)> {
    let body_index = find_node_body(view, site.node_id)?;
    let body = &checker.bodies[body_index];
    let slot = check::find_body_slot(body, site.node_id);
    (slot >= 0).then(|| (body_index, &body.refs[slot]))
}

#[must_use]
pub(crate) fn find_site_ref<'a>(
    checker: &'a Checker,
    view: &ModuleView<'_>,
    site: &Site,
) -> &'a BodyRef {
    site_body_and_ref(checker, view, site).map_or(&BodyRef::Unresolved, |(_, body_ref)| body_ref)
}

#[must_use]
pub(crate) fn site_location(view: &ModuleView<'_>, site: &Site) -> Location {
    Location {
        file: view.module.file.clone(),
        start: site.start,
        end: site.end,
    }
}

#[must_use]
pub(crate) fn list_declarations(views: &[ModuleView<'_>]) -> Vec<Declared> {
    let mut declared = Vec::new();
    for (view_index, view) in views.iter().enumerate() {
        for site in view.sites.iter() {
            if site.kind != SiteKind::DeclarationSite {
                continue;
            }
            let Ok(decl_index) = usize::try_from(site.declaration) else {
                continue;
            };
            let declaration = &view.module.parsed.ast.declarations[decl_index];
            let (kind, mut names) = if let Decl::Enum(enum_decl) = declaration
                && site.member >= 0
            {
                (
                    "variant",
                    vec![
                        format!("{}.{}", enum_decl.name, site.name),
                        site.name.to_string(),
                    ],
                )
            } else {
                (
                    signature::describe_declaration_kind(declaration),
                    vec![site.name.to_string()],
                )
            };
            let qualified = format!("{}.{}", view.module.path, names[0]);
            names.push(qualified.clone());
            declared.push(Declared {
                qualified,
                kind: kind.to_owned(),
                names,
                location: site_location(view, site),
                view: view_index,
                declaration: decl_index,
                member: site.member,
            });
        }
    }
    declared
}

#[must_use]
pub(crate) fn find_declared(views: &[ModuleView<'_>], name: &str) -> Vec<Declared> {
    find_declared_in(&list_declarations(views), name)
}

fn find_declared_in(declared: &[Declared], name: &str) -> Vec<Declared> {
    declared
        .iter()
        .filter(|candidate| candidate.names.iter().any(|spelling| spelling == name))
        .cloned()
        .collect()
}

#[must_use]
pub(crate) fn find_function_index(checker: &Checker, module: &str, pos: Pos) -> Option<i32> {
    for (index, info) in checker.functions.iter().enumerate() {
        if info.module == module && info.declaration.pos == pos {
            return i32::try_from(index).ok();
        }
    }
    None
}

#[must_use]
pub(crate) fn find_const_index(checker: &Checker, module: &str, pos: Pos) -> Option<i32> {
    for (index, info) in checker.consts.iter().enumerate() {
        if info.module == module && info.declaration.pos == pos {
            return i32::try_from(index).ok();
        }
    }
    None
}

#[must_use]
pub(crate) fn find_const_type(checker: &Checker, index: i32) -> String {
    let info = &checker.consts[index];
    if let Some(value_type) = &info.value_type {
        return check::type_string(checker, value_type);
    }
    if let Some(declared_type) = &info.declared_type {
        return check::type_string(checker, declared_type);
    }
    "void".to_owned()
}

fn find_signature(checker: Option<&Checker>, view: &ModuleView<'_>, declaration: &Decl) -> String {
    let const_type = match declaration {
        Decl::Const(const_decl) => {
            if let Some(checker) = checker
                && let Some(index) = find_const_index(checker, &view.module.path, const_decl.pos)
            {
                find_const_type(checker, index)
            } else if const_decl.ty.is_none() {
                "void".to_owned()
            } else {
                String::new()
            }
        }
        _ => String::new(),
    };
    signature::write_declaration(&view.module.parsed.ast.arena, declaration, &const_type)
}

/// Formats `def <name>` matches as text or JSON
///
/// # Errors
/// Returns an error message when no declaration matches `name`
pub(crate) fn query_def(
    views: &[ModuleView<'_>],
    json: bool,
    name: &str,
) -> Result<String, String> {
    let matches = find_declared(views, name);
    if matches.is_empty() {
        return Err(format!("unknown name \"{name}\""));
    }
    let lines: Vec<String> = matches
        .iter()
        .map(|found| {
            if json {
                format!(
                    "{{\"name\": {}, \"kind\": {}, \"location\": {}}}",
                    query_json::quote_json(&found.qualified),
                    query_json::quote_json(&found.kind),
                    query_json::write_location(&found.location),
                )
            } else {
                format!(
                    "{} {} {}\n",
                    found.qualified,
                    found.kind,
                    query_json::write_location_text(&found.location),
                )
            }
        })
        .collect();
    if json {
        Ok(format!(
            "{{\"query\": \"def\", \"matches\": [{}]}}\n",
            lines.join(", ")
        ))
    } else {
        Ok(lines.concat())
    }
}

/// Formats the exported interface of `path` (workspace or `std/*` module)
///
/// # Errors
/// Returns an error message when `path` names no module
pub(crate) fn query_interface(
    checker: Option<&Checker>,
    views: &[ModuleView<'_>],
    json: bool,
    path: &str,
) -> Result<String, String> {
    if query_std::is_std_module_path(path) {
        return query_std::query_std_interface(json, path);
    }
    let Some((view_index, view)) = views
        .iter()
        .enumerate()
        .find(|(_, candidate)| candidate.module.path == path)
    else {
        return Err(format!("unknown module \"{path}\""));
    };
    let declared = list_declarations(views);
    let lines = query_json::split_lines(&view.module.parsed.text);
    let mut entries = Vec::new();
    for entry in declared {
        if entry.view != view_index || entry.member >= 0 {
            continue;
        }
        let declaration = &view.module.parsed.ast.declarations[entry.declaration];
        let signature = find_signature(checker, view, declaration);
        if signature.is_empty() {
            continue;
        }
        entries.push(InterfaceEntry {
            name: entry.names[0].clone(),
            kind: entry.kind,
            signature,
            doc: query_json::find_doc_comment(&lines, entry.location.start.line),
            location: Some(entry.location),
            functions: Vec::new(),
        });
    }
    Ok(query_json::write_interface(json, path, &entries))
}

/// Resolves `declared` to a `Function`, `Const`, or `Variant` target for `refs` queries
///
/// # Errors
/// Returns an error message when `declared` is a non-referencable declaration kind
pub(crate) fn find_target(
    checker: &Checker,
    views: &[ModuleView<'_>],
    declared: &Declared,
) -> Result<Target, String> {
    let view = &views[declared.view];
    match &view.module.parsed.ast.declarations[declared.declaration] {
        Decl::Func(func_decl) => {
            if let Some(index) = find_function_index(checker, &view.module.path, func_decl.pos) {
                return Ok(Target::Function(index));
            }
        }
        Decl::Const(const_decl) => {
            if let Some(index) = find_const_index(checker, &view.module.path, const_decl.pos) {
                return Ok(Target::Const(index));
            }
        }
        Decl::Enum(enum_decl) if declared.member >= 0 => {
            return Ok(Target::Variant {
                module: view.module.path.clone(),
                enum_name: enum_decl.name.to_string(),
                variant: declared.member,
            });
        }
        _ => {}
    }
    Err(format!(
        "refs finds uses of functions, constants and enum variants; {} is a {}",
        declared.qualified, declared.kind
    ))
}

/// Resolves `name` to a unique declaration or reports ambiguity/missing
///
/// # Errors
/// Returns an error message when 0 or >1 declarations match `name`
pub(crate) fn find_one_declared(views: &[ModuleView<'_>], name: &str) -> Result<Declared, String> {
    find_one_declared_in(&list_declarations(views), name)
}

fn find_one_declared_in(declared: &[Declared], name: &str) -> Result<Declared, String> {
    let matches = find_declared_in(declared, name);
    if matches.is_empty() {
        return Err(format!("unknown name \"{name}\""));
    }
    if matches.len() > 1 {
        let names: Vec<&str> = matches.iter().map(|c| c.qualified.as_str()).collect();
        return Err(format!(
            "\"{name}\" names {}; write a qualified name",
            names.join(", ")
        ));
    }
    Ok(matches.into_iter().next().unwrap_or_else(|| unreachable!()))
}

#[must_use]
pub(crate) fn describe_function(checker: &Checker, func_index: i32) -> String {
    let info = &checker.functions[func_index];
    if info.self_type.is_some() {
        genericimpl::describe_implement_member(checker, func_index)
    } else {
        format!("{}.{}", info.module, info.name)
    }
}

#[must_use]
pub(crate) fn describe_type(checker: &Checker, ty: &Type) -> String {
    match ty {
        Type::TStruct(index) => {
            let info = &checker.structs[*index];
            format!("{}.{}", info.module, info.name)
        }
        Type::TEnum(index) => {
            let info = &checker.enums[*index];
            format!("{}.{}", info.module, info.name)
        }
        Type::TDistinct(index) => {
            let info = &checker.distincts[*index];
            format!("{}.{}", info.module, info.name)
        }
        _ => String::new(),
    }
}

#[must_use]
pub(crate) fn describe_ref(checker: &Checker, body_ref: &BodyRef) -> String {
    match body_ref {
        BodyRef::Function(index) => describe_function(checker, *index),
        BodyRef::Const(index) => {
            let info = &checker.consts[*index];
            format!("{}.{}", info.module, info.name)
        }
        BodyRef::Distinct(index) => {
            let info = &checker.distincts[*index];
            format!("{}.{}", info.module, info.name)
        }
        BodyRef::Constructor(enum_index, variant) => {
            let info = &checker.enums[*enum_index];
            let enum_name = if info.generic >= 0 {
                checker.generics[info.generic].name.as_str()
            } else {
                info.name.as_str()
            };
            let variant_name = &info.variants[usize::try_from(*variant).unwrap_or(0)].name;
            format!("{}.{enum_name}.{variant_name}", info.module)
        }
        _ => String::new(),
    }
}

fn describe_implementation(checker: &Checker, module: &str, declaration: &FuncDecl) -> String {
    for implementation in &checker.implementations {
        if checker.scopes[implementation.scope].path != module {
            continue;
        }
        for impl_func in &implementation.functions {
            if impl_func.declaration.pos == declaration.pos {
                return format!(
                    "{}.{}.{}",
                    check::type_string(checker, &implementation.for_type),
                    checker.traits[implementation.trait_index].name,
                    impl_func.name,
                );
            }
        }
    }
    declaration.name.to_string()
}

fn describe_body(checker: &Checker, body_index: i32) -> String {
    let body = &checker.bodies[body_index];
    if body.kind == "impl"
        && let BodyRoot::RootFunc(declaration) = &body.root
    {
        return format!(
            "{}.{}",
            body.module,
            describe_implementation(checker, &body.module, declaration)
        );
    }
    if body.kind == "test" {
        return format!("{}.test {}", body.module, body.name);
    }
    if body.kind == "default" {
        return body.name.clone();
    }
    format!("{}.{}", body.module, body.name)
}

fn is_target_ref(checker: &Checker, body_ref: &BodyRef, target: &Target) -> bool {
    match target {
        Target::Function(wanted) => matches!(body_ref, BodyRef::Function(index) if index == wanted),
        Target::Const(wanted) => matches!(body_ref, BodyRef::Const(index) if index == wanted),
        Target::Variant {
            module,
            enum_name,
            variant,
        } => {
            if let BodyRef::Constructor(enum_index, found) = body_ref {
                let info = &checker.enums[*enum_index];
                info.module == *module
                    && info.name == *enum_name
                    && isize::try_from(*found).ok() == Some(*variant)
            } else {
                false
            }
        }
    }
}

fn is_use_before(left: &Use, right: &Use) -> bool {
    left.view < right.view
        || (left.view == right.view && sites::is_before(left.location.start, right.location.start))
}

fn insert_use(places: &mut Vec<Use>, item: Use) {
    if places
        .iter()
        .any(|other| other.view == item.view && other.location.start == item.location.start)
    {
        return;
    }
    places.push(item);
    let mut index = places.len() - 1;
    while index > 0 && is_use_before(&places[index], &places[index - 1]) {
        places.swap(index, index - 1);
        index -= 1;
    }
}

fn site_body_name(checker: &Checker, view: &ModuleView<'_>, node_id: NodeId) -> String {
    find_node_body(view, node_id)
        .map_or_else(String::new, |body_index| describe_body(checker, body_index))
}

fn is_ref_site(site: &Site) -> bool {
    let is_name = site.kind == SiteKind::ExpressionSite && !site.name.is_empty() && !site.is_callee;
    is_name
        || matches!(
            site.kind,
            SiteKind::CalleeSite | SiteKind::VariantPatternSite
        )
}

fn normalize_use_lists<K>(buckets: &mut FxHashMap<K, Vec<Use>>) {
    for places in buckets.values_mut() {
        places.sort_by(|left, right| {
            left.view
                .cmp(&right.view)
                .then(left.location.start.cmp(&right.location.start))
        });
        places.dedup_by(|next, kept| {
            kept.view == next.view && kept.location.start == next.location.start
        });
    }
}

fn build_reverse_ref_index(checker: &Checker, views: &[ModuleView<'_>]) -> ReverseRefIndex {
    let mut index = ReverseRefIndex::default();
    for (view_index, view) in views.iter().enumerate() {
        for site in view.sites.iter() {
            if !is_ref_site(site) {
                continue;
            }
            let Some((body_index, body_ref)) = site_body_and_ref(checker, view, site) else {
                continue;
            };
            let item = || Use {
                view: view_index,
                location: site_location(view, site),
                name: describe_body(checker, body_index),
            };
            match body_ref {
                BodyRef::Function(func_idx) => {
                    index.functions.entry(*func_idx).or_default().push(item());
                }
                BodyRef::Const(const_idx) => {
                    index.consts.entry(*const_idx).or_default().push(item());
                }
                BodyRef::Constructor(enum_idx, variant) => {
                    let info = &checker.enums[*enum_idx];
                    index
                        .variants
                        .entry((info.module.clone(), info.name.clone(), *variant))
                        .or_default()
                        .push(item());
                }
                _ => {}
            }
        }
    }
    normalize_use_lists(&mut index.functions);
    normalize_use_lists(&mut index.consts);
    normalize_use_lists(&mut index.variants);
    index
}

#[must_use]
pub(crate) fn find_uses(checker: &Checker, views: &[ModuleView<'_>], target: &Target) -> Vec<Use> {
    let mut places = Vec::new();
    for (view_index, view) in views.iter().enumerate() {
        for site in view.sites.iter() {
            if !is_ref_site(site) {
                continue;
            }
            let Some((body_index, body_ref)) = site_body_and_ref(checker, view, site) else {
                continue;
            };
            if !is_target_ref(checker, body_ref, target) {
                continue;
            }
            insert_use(
                &mut places,
                Use {
                    view: view_index,
                    location: site_location(view, site),
                    name: describe_body(checker, body_index),
                },
            );
        }
    }
    places
}

fn write_uses(json: bool, places: &[Use], name_first: bool) -> String {
    let parts: Vec<String> = places
        .iter()
        .map(|use_item| {
            if json && name_first {
                format!(
                    "{{\"name\": {}, \"location\": {}}}",
                    query_json::quote_json(&use_item.name),
                    query_json::write_location(&use_item.location)
                )
            } else if json {
                format!(
                    "{{\"location\": {}, \"in\": {}}}",
                    query_json::write_location(&use_item.location),
                    query_json::quote_json(&use_item.name)
                )
            } else {
                format!(
                    "{} {}\n",
                    query_json::write_location_text(&use_item.location),
                    use_item.name
                )
            }
        })
        .collect();
    if json {
        format!("[{}]", parts.join(", "))
    } else if parts.is_empty() {
        "(none)\n".to_owned()
    } else {
        parts.concat()
    }
}

fn query_parameter_refs(
    checker: &Checker,
    views: &[ModuleView<'_>],
    declared_list: &[Declared],
    json: bool,
    function_name: &str,
    parameter_name: &str,
) -> Result<String, String> {
    let declared = find_one_declared_in(declared_list, function_name)?;
    let Target::Function(wanted) = find_target(checker, views, &declared)? else {
        return Err(format!(
            "{} is a {}, not a function",
            declared.qualified, declared.kind
        ));
    };
    let has_parameter = checker.functions[wanted]
        .declaration
        .parameters
        .iter()
        .any(|p| p.name == parameter_name);
    if !has_parameter {
        return Err(format!(
            "{} has no parameter \"{parameter_name}\"",
            declared.qualified
        ));
    }
    let mut places = Vec::new();
    for (view_index, view) in views.iter().enumerate() {
        for site in view.sites.iter() {
            if site.kind != SiteKind::LabelSite || site.name != parameter_name {
                continue;
            }
            if !matches!(find_site_ref(checker, view, site), BodyRef::Function(i) if *i == wanted) {
                continue;
            }
            insert_use(
                &mut places,
                Use {
                    view: view_index,
                    location: site_location(view, site),
                    name: site_body_name(checker, view, site.node_id),
                },
            );
        }
    }
    if json {
        let qualified_parameter = format!("{}.{parameter_name}", declared.qualified);
        Ok(format!(
            "{{\"query\": \"refs\", \"name\": {}, \"uses\": {}}}\n",
            query_json::quote_json(&qualified_parameter),
            write_uses(json, &places, false),
        ))
    } else {
        Ok(write_uses(json, &places, false))
    }
}

/// Formats `narrac query refs <name>`, reusing precomputed declarations and reverse-ref cache when available
///
/// # Errors
/// Returns an error message when `name` is unknown, ambiguous, or non-referencable
pub(crate) fn query_refs_cached(
    checker: &Checker,
    views: &[ModuleView<'_>],
    cached: &CachedPackageViews,
    json: bool,
    name: &str,
) -> Result<String, String> {
    query_refs_with_cache(checker, views, Some(cached), json, name)
}

fn query_refs_with_cache(
    checker: &Checker,
    views: &[ModuleView<'_>],
    cached: Option<&CachedPackageViews>,
    json: bool,
    name: &str,
) -> Result<String, String> {
    let owned_declared;
    let declared_list = if let Some(cache) = cached {
        cache.declared.as_slice()
    } else {
        owned_declared = list_declarations(views);
        &owned_declared
    };
    if find_declared_in(declared_list, name).is_empty()
        && let Some((function_name, parameter_name)) = name.rsplit_once('.')
        && !find_declared_in(declared_list, function_name).is_empty()
    {
        return query_parameter_refs(
            checker,
            views,
            declared_list,
            json,
            function_name,
            parameter_name,
        );
    }
    let declared = find_one_declared_in(declared_list, name)?;
    let target = find_target(checker, views, &declared)?;
    let places = cached.map_or_else(
        || Cow::Owned(find_uses(checker, views, &target)),
        |cache| Cow::Borrowed(cache.uses_for(&target)),
    );
    if json {
        Ok(format!(
            "{{\"query\": \"refs\", \"name\": {}, \"uses\": {}}}\n",
            query_json::quote_json(&declared.qualified),
            write_uses(json, &places, false),
        ))
    } else {
        Ok(write_uses(json, &places, false))
    }
}

/// Formats `narrac query callers <name>`
///
/// # Errors
/// Returns an error message when `name` is unknown, ambiguous, or not a function
pub(crate) fn query_callers(
    checker: &Checker,
    effects: &EffectState,
    views: &[ModuleView<'_>],
    json: bool,
    name: &str,
) -> Result<String, String> {
    let declared = find_one_declared(views, name)?;
    let Target::Function(wanted) = find_target(checker, views, &declared)? else {
        return Err(format!(
            "{} is a {}, not a function",
            declared.qualified, declared.kind
        ));
    };
    let function_name_len =
        i32::try_from(checker.functions[wanted].declaration.name.chars().count()).unwrap_or(1);
    let mut places = Vec::new();
    for call in &effects.calls {
        if !matches!(call.callee, BodyRef::Function(i) if i == wanted) {
            continue;
        }
        let body_module = checker.bodies[call.body].module.as_str();
        let Some(view_index) = views.iter().position(|v| v.module.path == body_module) else {
            continue;
        };
        let view = &views[view_index];
        let location = view
            .sites
            .iter()
            .find(|site| site.kind == SiteKind::CalleeSite && site.node_id == call.call_id)
            .map_or_else(
                || Location {
                    file: view.module.file.clone(),
                    start: call.pos,
                    end: Pos {
                        line: call.pos.line,
                        column: call.pos.column + function_name_len,
                    },
                },
                |site| site_location(view, site),
            );
        insert_use(
            &mut places,
            Use {
                view: view_index,
                location,
                name: describe_body(checker, call.body),
            },
        );
    }
    if json {
        Ok(format!(
            "{{\"query\": \"callers\", \"name\": {}, \"callers\": {}}}\n",
            query_json::quote_json(&declared.qualified),
            write_uses(json, &places, true),
        ))
    } else {
        Ok(format!(
            "{}note: calls through function values are not counted\n",
            write_uses(json, &places, true),
        ))
    }
}

fn find_callee_declaration<'a>(checker: &'a Checker, body_ref: &BodyRef) -> Option<(&'a str, Pos)> {
    match body_ref {
        BodyRef::Function(index) => {
            let info = &checker.functions[*index];
            Some((&info.module, info.declaration.pos))
        }
        BodyRef::Implementation(block, index) => {
            let implementation = &checker.implementations[*block];
            Some((
                &checker.scopes[implementation.scope].path,
                implementation.functions[usize::try_from(*index).unwrap_or(0)]
                    .declaration
                    .pos,
            ))
        }
        _ => None,
    }
}

/// Formats `narrac query recursion <module>`
///
/// # Errors
/// Returns an error message when `path` names no module
pub(crate) fn query_recursion(
    checker: &Checker,
    effects: &EffectState,
    views: &[ModuleView<'_>],
    json: bool,
    path: &str,
) -> Result<String, String> {
    let Some(view) = views.iter().find(|v| v.module.path == path) else {
        return Err(format!("unknown module \"{path}\""));
    };
    let mut node_names = Vec::new();
    let mut node_index: FxHashMap<Pos, usize> = FxHashMap::default();
    let mut body_nodes: FxHashMap<i32, usize> = FxHashMap::default();
    for &body_index in view.bodies.iter() {
        let body = &checker.bodies[body_index];
        if body.kind != "func" && body.kind != "impl" {
            continue;
        }
        if let BodyRoot::RootFunc(declaration) = &body.root {
            let idx = node_names.len();
            body_nodes.insert(body_index, idx);
            node_index.insert(declaration.pos, idx);
            node_names.push(describe_body(checker, body_index));
        }
    }
    let mut edges = vec![Vec::new(); node_names.len()];
    for call in &effects.calls {
        if let Some(&caller) = body_nodes.get(&call.body)
            && let Some((module, pos)) = find_callee_declaration(checker, &call.callee)
            && module == path
            && let Some(&target) = node_index.get(&pos)
        {
            edges[caller].push(target);
        }
    }
    let mut groups: Vec<Vec<String>> = query_graph::find_cycles(&edges)
        .into_iter()
        .map(|cycle| {
            let mut names: Vec<String> = cycle.into_iter().map(|n| node_names[n].clone()).collect();
            names.sort();
            names
        })
        .collect();
    groups.sort_by(|left, right| left[0].cmp(&right[0]));
    if json {
        let parts: Vec<String> = groups
            .iter()
            .map(|g| query_json::write_string_list(g))
            .collect();
        Ok(format!(
            "{{\"query\": \"recursion\", \"module\": {}, \"groups\": [{}]}}\n",
            query_json::quote_json(path),
            parts.join(", "),
        ))
    } else if groups.is_empty() {
        Ok("(none)\n".to_owned())
    } else {
        let lines: Vec<String> = groups
            .iter()
            .map(|group| format!("{}\n", group.join(", ")))
            .collect();
        Ok(lines.concat())
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use nox_check::check::analysis::effects::{CallEdge, EffectState};
    use nox_check::check::check::{BodyInfo, BodyRef, BodyRoot, DeclaredPackage};
    use nox_check::collections::{Map, Table};
    use nox_db::AnalysisHost;
    use nox_syntax::ast::Decl;

    use super::{
        ModuleView, build_body_intervals, build_views_for, cached_package_views_for,
        find_function_index, find_node_body, find_one_declared, find_target, find_uses,
        query_callers, query_recursion,
    };

    #[test]
    fn formats_callers_and_recursion_groups_from_body_and_call_edges() {
        let narra_src = std::env::var("NARRA_SRC").expect("NARRA_SRC");
        let pkg_dir = format!("{narra_src}/testdata/query/recursion");
        let mut host = AnalysisHost::new();
        let snap = host.snapshot();
        let package = snap.load_package(&pkg_dir).expect("ok").expect("pkg");
        let DeclaredPackage { checker, .. } =
            (*snap.declare_package(&pkg_dir).expect("ok").expect("decl")).clone();
        let mut checker = (*checker).clone();

        let rec_mod = package
            .modules
            .iter()
            .find(|m| m.path == "app/walk")
            .expect("app/walk");
        let mut countdown_decl = None;
        let mut countdown_idx = -1;
        for decl in rec_mod.parsed.ast.declarations.iter() {
            if let Decl::Func(f) = decl
                && f.name == "countdown"
                && let Some(idx) = find_function_index(&checker, "app/walk", f.pos)
            {
                countdown_decl = Some(Arc::clone(f));
                countdown_idx = idx;
                break;
            }
        }
        let countdown_decl = countdown_decl.expect("countdown decl");
        let body_idx = checker.bodies.push(BodyInfo {
            module: rec_mod.path.as_str().into(),
            kind: "func".into(),
            name: "countdown".to_owned(),
            type_arguments: Vec::new(),
            arena: Arc::clone(&rec_mod.parsed.ast.arena),
            root: BodyRoot::RootFunc(Arc::clone(&countdown_decl)),
            first: rec_mod.first_id(),
            types: Table::new(),
            refs: Table::new(),
            declared: Table::new(),
            locals: Table::new(),
            error_count: 0,
            closures: Table::new(),
            closure_index: Map::default(),
            arrows: Vec::new(),
            arrow_depth: 0,
            allowed_id: -1,
            instance_refs: Map::default(),
            trait_self: Map::default(),
            tuple_indexes: Map::default(),
        });
        let mut effects = EffectState::default();
        effects.calls.push(CallEdge {
            body: body_idx,
            call_id: -1,
            callee: BodyRef::Function(countdown_idx),
            pos: countdown_decl.pos,
        });

        let interrupt = || ();
        let views = build_views_for(Some(&checker), &package, &interrupt);

        let callers =
            query_callers(&checker, &effects, &views, false, "countdown").expect("callers ok");
        assert!(
            callers.contains("app/walk.countdown"),
            "callers lists self call: {callers}"
        );
        let recursion =
            query_recursion(&checker, &effects, &views, false, "app/walk").expect("recursion ok");
        assert_eq!(recursion, "app/walk.countdown\n");
    }

    #[test]
    fn body_intervals_and_cached_reverse_refs_match_linear_scans() {
        let narra_src = std::env::var("NARRA_SRC").expect("NARRA_SRC");
        let pkg_dir = format!("{narra_src}/testdata/lsp/nav_definition");
        let mut host = AnalysisHost::new();
        let snap = host.snapshot();
        let program = snap
            .program_for_package(&pkg_dir)
            .expect("ok")
            .expect("prog");
        let interrupt = || ();
        let cached = cached_package_views_for(&program, &|| false, &interrupt);
        let views = cached.views(&program);

        for (index, view) in views.iter().enumerate() {
            assert_eq!(
                cached.view_index_for_file(&view.module.file),
                Some(index),
                "file_to_view matches slice index"
            );
            assert_eq!(
                cached
                    .view_for_file(&program, &view.module.file)
                    .map(|found| found.module.file.as_str()),
                Some(view.module.file.as_str()),
                "view_for_file borrows matching module"
            );
            assert_eq!(
                cached
                    .view_for_source(&program, &view.module.source)
                    .map(|found| found.module.file.as_str()),
                Some(view.module.file.as_str()),
                "view_for_source borrows matching module"
            );
        }
        for entry in &cached.declared {
            assert_eq!(
                cached.declared_by_qualified(&entry.qualified),
                Some(entry),
                "declared_by_qualified matches entry"
            );
        }

        for name in ["helper", "Point", "Shape"] {
            if let Ok(decl) = find_one_declared(&views, name)
                && let Ok(target) = find_target(&program.checker, &views, &decl)
            {
                assert_eq!(
                    cached.uses_for(&target),
                    find_uses(&program.checker, &views, &target).as_slice(),
                    "reverse ref index matches linear find_uses for {name}"
                );
            }
        }
        let variant_decl = find_one_declared(&views, "Circle").expect("variant decl");
        let variant_target = find_target(&program.checker, &views, &variant_decl).expect("target");
        assert_eq!(
            cached.uses_for(&variant_target),
            find_uses(&program.checker, &views, &variant_target).as_slice(),
            "reverse ref index matches variant find_uses"
        );

        let mut checker = program.checker.clone();
        checker.bodies.0.clear();
        let main_mod = program
            .package
            .modules
            .iter()
            .find(|m| !m.path.starts_with("std/"))
            .expect("user module");
        let Some(Decl::Func(func_decl)) = main_mod
            .parsed
            .ast
            .declarations
            .iter()
            .find(|d| matches!(d, Decl::Func(_)))
        else {
            panic!("expected function decl");
        };
        let make_body = |first: i32, len: i32, kind: &str| BodyInfo {
            module: main_mod.path.as_str().into(),
            kind: kind.into(),
            name: kind.to_owned(),
            type_arguments: Vec::new(),
            arena: Arc::clone(&main_mod.parsed.ast.arena),
            root: BodyRoot::RootFunc(Arc::clone(func_decl)),
            first,
            types: Table::filled(None, len),
            refs: Table::new(),
            declared: Table::new(),
            locals: Table::new(),
            error_count: 0,
            closures: Table::new(),
            closure_index: Map::default(),
            arrows: Vec::new(),
            arrow_depth: 0,
            allowed_id: -1,
            instance_refs: Map::default(),
            trait_self: Map::default(),
            tuple_indexes: Map::default(),
        };
        // Earlier default body [5, 7] nested inside outer func body [1, 20], plus separate [25, 30]
        let default_idx = checker.bodies.push(make_body(5, 3, "default"));
        let outer_idx = checker.bodies.push(make_body(1, 20, "func"));
        let tail_idx = checker.bodies.push(make_body(25, 6, "func"));
        let bodies = [default_idx, outer_idx, tail_idx];
        let intervals = build_body_intervals(&checker, &bodies);
        let synth_view = ModuleView {
            module: main_mod,
            sites: std::borrow::Cow::Borrowed(&[]),
            line_index: std::borrow::Cow::Borrowed(main_mod.parsed.line_index()),
            bodies: std::borrow::Cow::Borrowed(&bodies),
            body_intervals: std::borrow::Cow::Owned(intervals),
        };
        assert_eq!(find_node_body(&synth_view, 0), None);
        assert_eq!(find_node_body(&synth_view, 1), Some(outer_idx));
        assert_eq!(find_node_body(&synth_view, 4), Some(outer_idx));
        assert_eq!(find_node_body(&synth_view, 5), Some(default_idx));
        assert_eq!(find_node_body(&synth_view, 7), Some(default_idx));
        assert_eq!(find_node_body(&synth_view, 8), Some(outer_idx));
        assert_eq!(find_node_body(&synth_view, 20), Some(outer_idx));
        assert_eq!(find_node_body(&synth_view, 22), None);
        assert_eq!(find_node_body(&synth_view, 25), Some(tail_idx));
        assert_eq!(find_node_body(&synth_view, 30), Some(tail_idx));
        assert_eq!(find_node_body(&synth_view, 31), None);
    }
}
