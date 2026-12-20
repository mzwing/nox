//! Package loading, module discovery, import ordering, `std` resolution and `pkg` dumps

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::nonpoison::Mutex;
use std::sync::{Arc, OnceLock};

use nox_syntax::ast::{Decl, File, ImportDecl, NodeId};
use nox_syntax::id_shift;
use nox_syntax::lexer::{self, Token};
use nox_syntax::line_index::LineIndex;
use nox_syntax::parser::{self, Diagnostic, Parsed};
use nox_syntax::trivia::Comment;
use rustc_hash::{FxHashMap, FxHashSet};
use smol_str::SmolStr;

use crate::csources::{self, PackageC};
use crate::exports::{self, ExportTable};
use crate::manifest::{self, Binary, CTable, LoadError};
use crate::{depload, depresolve, deriveshape, hash, stdtext, textops};

/// Source read overlay (`open documents win over disk`)
pub trait SourceOverlay {
    /// Whether `path` is backed by an in-memory entry instead of disk
    fn has_overlay(&self, path: &str) -> bool;
    /// Reads source text for `path`
    ///
    /// # Errors
    ///
    /// Returns a human-readable error message when `path` is missing or unreadable
    fn read_source(&self, path: &str) -> Result<Arc<str>, String>;
}

/// In-memory map overlay backed by disk fallback
#[derive(Debug, Clone, Default)]
pub struct Overlay {
    /// In-memory file contents keyed by path
    pub files: FxHashMap<String, Arc<str>>,
}

impl Overlay {
    /// Creates an empty overlay
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Inserts or replaces the in-memory contents for `path`
    pub fn insert(&mut self, path: impl Into<String>, text: impl Into<Arc<str>>) {
        self.files
            .insert(textops::clean_owned_path(path.into()), text.into());
    }
}

impl SourceOverlay for Overlay {
    fn has_overlay(&self, path: &str) -> bool {
        self.files
            .contains_key(textops::clean_path_key(path).as_ref())
    }

    fn read_source(&self, path: &str) -> Result<Arc<str>, String> {
        let key = textops::clean_path_key(path);
        if let Some(text) = self.files.get(key.as_ref()) {
            return Ok(Arc::clone(text));
        }
        std::fs::read_to_string(key.as_ref())
            .map(Arc::from)
            .map_err(|error| format!("{key}: {}", textops::format_io_error(&error)))
    }
}

/// A parsed source after `derives Shape`, with content hash and package-wide node id range
#[derive(Debug, Clone)]
pub struct ParsedSource {
    /// Original source text
    pub text: Arc<str>,
    /// Content hash of `text`
    pub hash: u64,
    /// Parsed syntax tree after optional `derives Shape` expansion
    pub ast: Arc<File>,
    /// Token stream produced while parsing `text`
    pub tokens: Vec<Token>,
    /// Inclusive start of this source's package-wide node id range
    pub first_id: NodeId,
    /// Exclusive end of this source's package-wide node id range
    pub end_id: NodeId,
    line_index: OnceLock<LineIndex>,
    comments: OnceLock<Arc<[Comment]>>,
}

impl ParsedSource {
    /// Constructs a [`ParsedSource`] with lazily initialized line index and comments
    #[must_use]
    pub const fn new(
        text: Arc<str>,
        hash: u64,
        ast: Arc<File>,
        tokens: Vec<Token>,
        first_id: NodeId,
        end_id: NodeId,
    ) -> Self {
        Self {
            text,
            hash,
            ast,
            tokens,
            first_id,
            end_id,
            line_index: OnceLock::new(),
            comments: OnceLock::new(),
        }
    }

    /// Lazily computes and caches the line index for `text`
    #[must_use]
    pub fn line_index(&self) -> &LineIndex {
        self.line_index.get_or_init(|| LineIndex::new(&self.text))
    }

    /// Lazily lexes and caches comments from `text`
    #[must_use]
    pub fn comments(&self) -> &[Comment] {
        self.comments
            .get_or_init(|| Arc::from(lexer::lex_comments(&self.text)))
    }
}

/// Parse provider used by [`load_cached`] (`nox-db` owns the shared parse cache)
pub trait SourceParser: Send + Sync {
    /// Parses `text` (with `derives Shape` when `derive` is true) for `key`
    ///
    /// # Errors
    ///
    /// Returns a [`LoadError`] if lexing, parsing, or `derives Shape` expansion fails
    fn parse(
        &self,
        key: &str,
        file: &str,
        text: Arc<str>,
        derive: bool,
    ) -> Result<Arc<ParsedSource>, LoadError>;

    /// Parses a batch of `(key, file, text, derive)` entries, preserving input order
    fn parse_batch(
        &self,
        items: &[(String, String, Arc<str>, bool)],
    ) -> Vec<Result<Arc<ParsedSource>, LoadError>> {
        items
            .iter()
            .map(|(key, file, text, derive)| self.parse(key, file, Arc::clone(text), *derive))
            .collect()
    }

    /// Next free node id allocated so far
    fn next_id(&self) -> NodeId;
}

#[derive(Debug, Default)]
struct ParseCacheInner {
    sources: FxHashMap<String, Arc<ParsedSource>>,
    next_id: NodeId,
}

/// Thread-safe parse cache matching upstream `ParseCache` id allocation
#[derive(Debug, Default)]
pub struct ParseCache {
    inner: Mutex<ParseCacheInner>,
}

impl ParseCache {
    /// Creates an empty parse cache starting at node id 0
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Next free node id allocated so far
    #[expect(
        clippy::same_name_method,
        reason = "inherent convenience mirrors SourceParser::next_id"
    )]
    #[must_use]
    pub fn next_id(&self) -> NodeId {
        self.inner.lock().next_id
    }

    /// Drops all cached sources and resets the next node id to 0
    pub fn clear(&self) {
        let mut inner = self.inner.lock();
        inner.sources.clear();
        inner.next_id = 0;
    }
}

fn cache_hit(
    inner: &ParseCacheInner,
    key: &str,
    hash: u64,
    text: &Arc<str>,
) -> Option<Arc<ParsedSource>> {
    let cached = inner.sources.get(key)?;
    (cached.hash == hash && cached.text == *text).then(|| Arc::clone(cached))
}

fn commit_parsed(
    inner: &mut ParseCacheInner,
    key: &str,
    text: Arc<str>,
    hash: u64,
    mut parsed: Parsed,
) -> Arc<ParsedSource> {
    if let Some(cached) = cache_hit(inner, key, hash, &text) {
        return cached;
    }
    let first_id = inner.next_id;
    id_shift::shift_parsed_ids(&mut parsed, first_id);
    inner.next_id = parsed.next_id;
    let source = Arc::new(ParsedSource::new(
        text,
        hash,
        parsed.file,
        parsed.tokens,
        first_id,
        parsed.next_id,
    ));
    inner.sources.insert(key.to_owned(), Arc::clone(&source));
    source
}

fn parse_batch_misses(
    items: &[(String, String, Arc<str>, bool)],
    miss_indices: &[usize],
) -> Vec<Result<Parsed, LoadError>> {
    let worker_count = std::thread::available_parallelism()
        .map_or(1, std::num::NonZeroUsize::get)
        .min(miss_indices.len());
    if worker_count <= 1 {
        return miss_indices
            .iter()
            .map(|&idx| {
                let (_, file, text, derive) = &items[idx];
                parse_and_derive(text, 0, file, *derive)
            })
            .collect();
    }
    let next = AtomicUsize::new(0);
    let worker_results: Vec<Vec<(usize, Result<Parsed, LoadError>)>> =
        std::thread::scope(|scope| {
            let handles: Vec<_> = (0..worker_count)
                .map(|_| {
                    scope.spawn(|| {
                        let mut local = Vec::new();
                        loop {
                            let miss_pos = next.fetch_add(1, Ordering::Relaxed);
                            let Some(&idx) = miss_indices.get(miss_pos) else {
                                break;
                            };
                            let (_, file, text, derive) = &items[idx];
                            local.push((miss_pos, parse_and_derive(text, 0, file, *derive)));
                        }
                        local
                    })
                })
                .collect();
            handles
                .into_iter()
                .map(|handle| {
                    handle
                        .join()
                        .unwrap_or_else(|payload| std::panic::resume_unwind(payload))
                })
                .collect()
        });
    let mut flat: Vec<(usize, Result<Parsed, LoadError>)> = Vec::with_capacity(miss_indices.len());
    for batch in worker_results {
        flat.extend(batch);
    }
    flat.sort_by_key(|(miss_pos, _)| *miss_pos);
    flat.into_iter().map(|(_, res)| res).collect()
}

impl ParseCache {
    fn collect_batch_hits(
        &self,
        items: &[(String, String, Arc<str>, bool)],
        hashes: &[u64],
    ) -> (Vec<Option<Arc<ParsedSource>>>, Vec<usize>) {
        let mut hits = Vec::with_capacity(items.len());
        let mut miss_indices = Vec::new();
        let inner = self.inner.lock();
        for (index, (key, _, text, _)) in items.iter().enumerate() {
            let hit = cache_hit(&inner, key, hashes[index], text);
            if hit.is_none() {
                miss_indices.push(index);
            }
            hits.push(hit);
        }
        drop(inner);
        (hits, miss_indices)
    }
}

impl SourceParser for ParseCache {
    fn parse(
        &self,
        key: &str,
        file: &str,
        text: Arc<str>,
        derive: bool,
    ) -> Result<Arc<ParsedSource>, LoadError> {
        let hash = hash::content_hash(&text);
        {
            let inner = self.inner.lock();
            if let Some(cached) = cache_hit(&inner, key, hash, &text) {
                return Ok(cached);
            }
        }
        let parsed = parse_and_derive(&text, 0, file, derive)?;
        let mut inner = self.inner.lock();
        Ok(commit_parsed(&mut inner, key, text, hash, parsed))
    }

    fn parse_batch(
        &self,
        items: &[(String, String, Arc<str>, bool)],
    ) -> Vec<Result<Arc<ParsedSource>, LoadError>> {
        if items.is_empty() {
            return Vec::new();
        }
        let hashes: Vec<u64> = items
            .iter()
            .map(|(_, _, text, _)| hash::content_hash(text))
            .collect();
        let (hits, miss_indices) = self.collect_batch_hits(items, &hashes);
        if miss_indices.is_empty() {
            return hits.into_iter().flatten().map(Ok).collect();
        }
        let parsed_misses = parse_batch_misses(items, &miss_indices);
        let mut miss_iter = parsed_misses.into_iter();
        let mut inner = self.inner.lock();
        let mut out = Vec::with_capacity(items.len());
        for (index, hit) in hits.into_iter().enumerate() {
            if let Some(cached) = hit {
                out.push(Ok(cached));
                continue;
            }
            let (key, _, text, _) = &items[index];
            let hash = hashes[index];
            let res = miss_iter
                .next()
                .expect("every cache miss has a parsed result")
                .map(|parsed| commit_parsed(&mut inner, key, Arc::clone(text), hash, parsed));
            out.push(res);
        }
        drop(inner);
        out
    }

    fn next_id(&self) -> NodeId {
        Self::next_id(self)
    }
}

fn map_parse_diagnostic(file: &str, diagnostic: Diagnostic) -> LoadError {
    LoadError {
        code: diagnostic.code.to_owned(),
        file: file.to_owned(),
        line: diagnostic.pos.line,
        column: diagnostic.pos.column,
        message: diagnostic.message,
        fixes: diagnostic.fixes,
    }
}

fn parse_and_derive(
    text: &Arc<str>,
    start_id: NodeId,
    file: &str,
    derive: bool,
) -> Result<Parsed, LoadError> {
    let parsed = parser::parse_arc(Arc::clone(text), start_id)
        .map_err(|diagnostic| map_parse_diagnostic(file, diagnostic))?;
    if derive {
        deriveshape::add_shape_derives(parsed, text)
            .map_err(|diagnostic| map_parse_diagnostic(file, diagnostic))
    } else {
        Ok(parsed)
    }
}

/// Parses `text` from `start_id` and runs `add_shape_derives` if `derive` is set
///
/// # Errors
///
/// Returns a [`LoadError`] if parsing or `derives Shape` expansion fails
pub fn parse_source(
    text: Arc<str>,
    hash: u64,
    start_id: NodeId,
    file: &str,
    derive: bool,
) -> Result<Arc<ParsedSource>, LoadError> {
    let result = parse_and_derive(&text, start_id, file, derive)?;
    Ok(Arc::new(ParsedSource::new(
        text,
        hash,
        result.file,
        result.tokens,
        start_id,
        result.next_id,
    )))
}

/// One module of a package: one file under `src/`, or an embedded `std/` module
#[derive(Debug, Clone)]
pub struct SourceModule {
    /// Import path such as `"app/text"` or `"std/io"`
    pub path: String,
    /// Diagnostic path such as `"src/text.nra"` or `"std/src/io.nra"`
    pub file: String,
    /// File path the text was read from, or `"std/src/..."` for `std`
    pub source: String,
    /// Parsed syntax tree, tokens, and source metadata
    pub parsed: Arc<ParsedSource>,
    /// Rewritten imports (`rename_line_imports` + `rewrite_imports`)
    pub imports: Arc<[ImportDecl]>,
    /// Exported names, sorted, without duplicates
    pub exports: Vec<SmolStr>,
}

impl SourceModule {
    /// Returns the content hash of this module's source text
    #[must_use]
    pub fn content_hash(&self) -> u64 {
        self.parsed.hash
    }

    /// Returns the inclusive start of this module's node id range
    #[must_use]
    pub fn first_id(&self) -> NodeId {
        self.parsed.first_id
    }

    /// Returns the exclusive end of this module's node id range
    #[must_use]
    pub fn end_id(&self) -> NodeId {
        self.parsed.end_id
    }
}

/// Loaded package graph ready for checking or dumping
#[derive(Debug, Clone)]
pub struct Package {
    /// Package name, or file stem for a standalone `.nra` file
    pub name: String,
    /// Package directory, or parent directory for a standalone `.nra` file
    pub directory: String,
    /// Dependency order, imports first
    pub modules: Vec<SourceModule>,
    /// `[[binary]]` targets declared in `narra.toml` (or synthesized for a single file)
    pub binaries: Vec<Binary>,
    /// Library search paths from `[link] search`
    pub search: Vec<String>,
    /// Next free node id after all files
    pub next_id: NodeId,
    /// Loaded from one `.nra` file, without `narra.toml`
    pub single: bool,
    /// Package names fetched/loaded for this build
    pub dependency_names: Vec<String>,
    /// This package first, then each dependency, with their `[c]` tables
    pub c_packages: Vec<PackageC>,
}

fn plain_err(message: String) -> Vec<LoadError> {
    vec![LoadError::plain(message)]
}

/// Loads a package or single `.nra` file from disk without fetching
///
/// # Errors
///
/// Returns manifest, dependency, source discovery, parse, or import errors
pub fn load(path: &str) -> Result<Package, Vec<LoadError>> {
    load_with(path, &Overlay::new())
}

/// Loads a package or single `.nra` file using `overlay` and a fresh [`ParseCache`]
///
/// # Errors
///
/// Returns manifest, dependency, source discovery, parse, or import errors
pub fn load_with(path: &str, overlay: &dyn SourceOverlay) -> Result<Package, Vec<LoadError>> {
    let cache = ParseCache::new();
    load_cached(path, overlay, &cache)
}

/// Loads a package or single `.nra` file using `overlay` and `parser`
///
/// # Errors
///
/// Returns manifest, dependency, source discovery, parse, or import errors
pub fn load_cached(
    path: &str,
    overlay: &dyn SourceOverlay,
    parser: &dyn SourceParser,
) -> Result<Package, Vec<LoadError>> {
    let cleaned = textops::clean_path_key(path);
    let path = cleaned.as_ref();
    if std::fs::read_dir(path).is_ok() {
        return load_package(path, overlay, parser);
    }
    if !Path::new(path).exists() && !overlay.has_overlay(path) {
        return Err(plain_err(format!("stat {path}: no such file or directory")));
    }
    load_file(path, overlay, parser)
}

fn base_name(path: &str) -> &str {
    path.rsplit('/').next().unwrap_or(path)
}

fn dir_name(path: &str) -> &str {
    path.rsplit_once('/').map_or(".", |(dir, _)| dir)
}

fn load_file(
    path: &str,
    overlay: &dyn SourceOverlay,
    parser: &dyn SourceParser,
) -> Result<Package, Vec<LoadError>> {
    let text = overlay.read_source(path).map_err(plain_err)?;
    let base = base_name(path);
    let stem = base.strip_suffix(".nra").unwrap_or(base);
    let parsed = parser
        .parse(path, base, text, true)
        .map_err(|error| vec![error])?;
    let module = new_module(stem.to_owned(), base.to_owned(), path.to_owned(), parsed);
    let file_c = PackageC {
        name: stem.to_owned(),
        directory: dir_name(path).to_owned(),
        tables: Vec::new(),
        upstream: String::new(),
        declared: Vec::new(),
    };
    let mut file_errors = csources::check_extern_files(&file_c, base, &module.parsed.ast, "");
    file_errors.extend(csources::check_package_files(
        std::slice::from_ref(&file_c),
        stem,
        base,
        &module.parsed.ast,
    ));
    if !file_errors.is_empty() {
        return Err(file_errors);
    }
    let mut modules = load_std_modules(std::slice::from_ref(&module), parser);
    modules.push(module);
    Ok(Package {
        name: stem.to_owned(),
        directory: dir_name(path).to_owned(),
        modules,
        binaries: vec![Binary {
            name: stem.to_owned(),
            entry: format!("{stem}.run"),
        }],
        search: Vec::new(),
        next_id: parser.next_id(),
        single: true,
        dependency_names: Vec::new(),
        c_packages: vec![file_c],
    })
}

fn create_upstream_error(name: &str, file: &str, tables: &[CTable]) -> LoadError {
    let line = tables
        .iter()
        .filter(|table| !table.git.is_empty())
        .map(|t| t.line)
        .next_back()
        .unwrap_or(1);
    LoadError::new(
        "E1665",
        file,
        line,
        1,
        format!(
            "package {name} names an upstream in [c], but only a package fetched as a dependency can"
        ),
    )
}

fn load_package(
    directory: &str,
    overlay: &dyn SourceOverlay,
    parser: &dyn SourceParser,
) -> Result<Package, Vec<LoadError>> {
    let manifest_path = format!("{directory}/narra.toml");
    let text = std::fs::read_to_string(&manifest_path).map_err(|error| {
        plain_err(format!(
            "{manifest_path}: {}",
            textops::format_io_error(&error)
        ))
    })?;
    let config = manifest::parse_manifest(&text).map_err(|error| vec![error])?;
    let prepared =
        depload::prepare_dependencies(directory, &config).map_err(|error| vec![error])?;

    let mut hashes: FxHashMap<String, String> = FxHashMap::default();
    let mut modules = Vec::new();
    let mut errors = Vec::new();
    let mut dependency_names = Vec::with_capacity(prepared.packages.len());
    let mut dependency_table = FxHashSet::default();
    let mut importable_names = Vec::with_capacity(prepared.packages.len() * 2);
    for dependency in &prepared.packages {
        dependency_names.push(dependency.name.clone());
        dependency_table.insert(dependency.name.clone());
        importable_names.push(dependency.name.clone());
        importable_names.push(depresolve::find_package_name(&dependency.name).to_owned());
    }

    let own = load_package_modules(
        &config.name,
        directory,
        "",
        false,
        &dependency_table,
        overlay,
        parser,
        &mut hashes,
    )?;
    let declared_names = &prepared.declared;
    let export_tables: Vec<ExportTable> = prepared
        .packages
        .iter()
        .filter(|dep| !dep.exports.is_empty())
        .map(|dep| ExportTable {
            name: dep.name.clone(),
            entries: dep.exports.clone(),
        })
        .collect();
    let own_paths: Vec<String> = own.iter().map(|module| module.path.clone()).collect();
    errors.extend(exports::check_export_files(
        &config.name,
        "narra.toml",
        &config.exports,
        &own_paths,
    ));

    let own_c = PackageC {
        name: config.name.clone(),
        directory: directory.to_owned(),
        tables: config.c_tables.clone(),
        upstream: String::new(),
        declared: declared_names.clone(),
    };
    errors.extend(csources::check_sources(&own_c, "narra.toml"));
    if !manifest::find_upstream(&config.c_tables).git.is_empty() {
        errors.push(create_upstream_error(
            &config.name,
            "narra.toml",
            &config.c_tables,
        ));
    }
    let mut c_packages = vec![own_c];

    for own_module in own {
        modules.push(process_module(
            own_module,
            &config.name,
            declared_names,
            &importable_names,
            &export_tables,
            &c_packages[0],
            &mut errors,
        ));
    }

    for dependency in &prepared.packages {
        let display_prefix = format!("{}/", dependency.name);
        let loaded = load_package_modules(
            &dependency.name,
            &dependency.directory,
            &display_prefix,
            true,
            &dependency_table,
            overlay,
            parser,
            &mut hashes,
        )?;
        let dep_paths: Vec<String> = loaded.iter().map(|module| module.path.clone()).collect();
        let manifest_file = format!("{}/narra.toml", dependency.name);
        errors.extend(exports::check_export_files(
            &dependency.name,
            &manifest_file,
            &dependency.exports,
            &dep_paths,
        ));
        let dependency_c = PackageC {
            name: dependency.name.clone(),
            directory: dependency.directory.clone(),
            tables: dependency.c_tables.clone(),
            upstream: dependency.upstream.clone(),
            declared: dependency.declared.clone(),
        };
        if dependency.upstream.is_empty()
            && !manifest::find_upstream(&dependency.c_tables).git.is_empty()
        {
            errors.push(create_upstream_error(
                &dependency.name,
                &manifest_file,
                &dependency.c_tables,
            ));
        }
        errors.extend(csources::check_sources(&dependency_c, &manifest_file));
        for loaded_module in loaded {
            let module = process_module(
                loaded_module,
                &dependency.name,
                &dependency.declared,
                &importable_names,
                &export_tables,
                &dependency_c,
                &mut errors,
            );
            modules.push(module);
        }
        c_packages.push(dependency_c);
    }

    // The files of C packages that extern blocks bind, now that every C package is known
    for module in &modules {
        if let Some((owner_name, _)) = module.path.split_once('/') {
            errors.extend(csources::check_package_files(
                &c_packages,
                owner_name,
                &module.file,
                &module.parsed.ast,
            ));
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    let mut all_modules = load_std_modules(&modules, parser);
    all_modules.extend(modules);
    let ordered = order_modules(all_modules);
    if !ordered.errors.is_empty() {
        return Err(ordered.errors);
    }
    Ok(Package {
        name: config.name,
        directory: directory.to_owned(),
        modules: ordered.modules,
        binaries: config.binaries,
        search: config.search,
        next_id: parser.next_id(),
        single: false,
        dependency_names,
        c_packages,
    })
}

fn process_module(
    mut module: SourceModule,
    own_name: &str,
    declared: &[String],
    importable_names: &[String],
    export_tables: &[ExportTable],
    owner_c: &PackageC,
    errors: &mut Vec<LoadError>,
) -> SourceModule {
    module.imports = depload::rename_line_imports(&module.imports, own_name, declared);
    errors.extend(csources::check_extern_files(
        owner_c,
        &module.file,
        &module.parsed.ast,
        &csources::find_source_folder(&module.path),
    ));
    errors.extend(depload::find_undeclared_imports(
        &module.file,
        &module.imports,
        own_name,
        declared,
        importable_names,
    ));
    let rewritten = exports::rewrite_imports(
        &module.file,
        &module.imports,
        own_name,
        declared,
        export_tables,
    );
    errors.extend(rewritten.errors);
    if rewritten.changed {
        module.imports = rewritten.imports;
    }
    module
}

#[expect(
    clippy::too_many_arguments,
    reason = "faithful port of loadPackageModules"
)]
fn load_package_modules(
    name: &str,
    directory: &str,
    display_prefix: &str,
    is_dependency: bool,
    dependency_names: &FxHashSet<String>,
    overlay: &dyn SourceOverlay,
    parser: &dyn SourceParser,
    hashes: &mut FxHashMap<String, String>,
) -> Result<Vec<SourceModule>, Vec<LoadError>> {
    let src_dir = format!("{directory}/src");
    if let Err(error) = std::fs::read_dir(&src_dir) {
        return Err(plain_err(format!(
            "{src_dir}: {}",
            textops::format_io_error(&error)
        )));
    }
    let mut paths = Vec::new();
    let mut ancestors = FxHashSet::default();
    collect(&src_dir, "", 0, &mut ancestors, &mut paths);
    if paths.is_empty() {
        if is_dependency {
            return Err(vec![LoadError::new(
                "E0462",
                "",
                0,
                1,
                format!("the dependency {name} has no .nra files in src/"),
            )]);
        }
        return Err(plain_err(format!(
            "narra.toml: package {name} has no .nra files in src/"
        )));
    }
    paths.sort();
    let paths =
        resolve_source_paths(&src_dir, paths, display_prefix).map_err(|error| vec![error])?;
    let mut batch = Vec::with_capacity(paths.len());
    let mut pending = Vec::with_capacity(paths.len());
    for path in paths {
        let display = format!("{display_prefix}src/{path}");
        let disk_path = format!("{directory}/src/{path}");
        let text = overlay.read_source(&disk_path).map_err(plain_err)?;
        batch.push((disk_path.clone(), display.clone(), text, true));
        pending.push((path, display, disk_path));
    }
    let parsed_batch = parser.parse_batch(&batch);
    let mut modules = Vec::with_capacity(pending.len());
    let mut errors = Vec::new();
    for ((path, display, disk_path), parsed_res) in pending.into_iter().zip(parsed_batch) {
        let parsed = match parsed_res {
            Ok(parsed) => parsed,
            Err(error) => {
                errors.push(error);
                continue;
            }
        };
        let relative = &path[..path.len() - 4];
        let module_path = format!("{name}/{relative}");
        // Two modules whose hashes agree would share C names
        let hash = hash::hash_module(dependency_names, &module_path);
        if let Some(other) = hashes.get(&hash) {
            errors.push(LoadError::new(
                "E0417",
                &display,
                0,
                0,
                format!(
                    "modules \"{other}\" and \"{module_path}\" have the same C name hash; rename one file"
                ),
            ));
        }
        hashes.insert(hash, module_path.clone());
        modules.push(new_module(module_path, display, disk_path, parsed));
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    Ok(modules)
}

fn resolve_source_paths(
    source_directory: &str,
    paths: Vec<String>,
    display_prefix: &str,
) -> Result<Vec<String>, LoadError> {
    let lines = csources::find_real_paths(source_directory, &paths);
    if lines.is_empty() {
        return Ok(paths);
    }
    let root = &lines[0];
    let root_prefix = format!("{root}/");
    let mut kept_by_real: FxHashMap<&str, &str> = FxHashMap::default();
    let mut order: Vec<&str> = Vec::new();
    for (index, path) in paths.iter().enumerate() {
        let real = lines[index + 1].as_str();
        if real.is_empty() {
            return Err(LoadError::new(
                "E0475",
                format!("{display_prefix}src/{path}"),
                0,
                0,
                format!("the source {display_prefix}src/{path} cannot be resolved to a real path"),
            ));
        }
        if !real.starts_with(&root_prefix) {
            return Err(LoadError::new(
                "E0475",
                format!("{display_prefix}src/{path}"),
                0,
                0,
                format!(
                    "the source {display_prefix}src/{path} is a link to a file outside the package"
                ),
            ));
        }
        if let Some(kept) = kept_by_real.get(real) {
            if path.len() < kept.len() {
                kept_by_real.insert(real, path);
            }
            continue;
        }
        kept_by_real.insert(real, path);
        order.push(real);
    }
    let mut result: Vec<String> = order
        .into_iter()
        .filter_map(|real| kept_by_real.get(real).map(|&kept| kept.to_owned()))
        .collect();
    result.sort();
    Ok(result)
}

const MAX_DIR_DEPTH: usize = 128;

fn collect(
    root: &str,
    relative: &str,
    depth: usize,
    ancestors: &mut FxHashSet<PathBuf>,
    out: &mut Vec<String>,
) {
    if depth > MAX_DIR_DEPTH {
        return;
    }
    let here = if relative.is_empty() {
        root.to_owned()
    } else {
        format!("{root}/{relative}")
    };
    let Ok(canon) = std::fs::canonicalize(&here) else {
        return;
    };
    if !ancestors.insert(canon.clone()) {
        return;
    }
    if let Ok(entries) = std::fs::read_dir(&here) {
        let mut names: Vec<String> = entries
            .filter_map(Result::ok)
            .filter_map(|entry| entry.file_name().into_string().ok())
            .collect();
        names.sort();
        for name in names {
            let child = if relative.is_empty() {
                name
            } else {
                format!("{relative}/{name}")
            };
            let child_path = format!("{root}/{child}");
            if Path::new(&child_path).is_dir() {
                collect(root, &child, depth + 1, ancestors, out);
            } else if child.strip_suffix(".nra").is_some() {
                out.push(child);
            }
        }
    }
    ancestors.remove(&canon);
}

fn new_module(
    path: String,
    file: String,
    source: String,
    parsed: Arc<ParsedSource>,
) -> SourceModule {
    let mut names: Vec<SmolStr> = parsed
        .ast
        .declarations
        .iter()
        .filter_map(exported_name)
        .map(SmolStr::from)
        .collect();
    names.sort();
    names.dedup();
    let imports = Arc::from(parsed.ast.imports.as_slice());
    SourceModule {
        path,
        file,
        source,
        parsed,
        imports,
        exports: names,
    }
}

fn exported_name(declaration: &Decl) -> Option<&str> {
    match declaration {
        Decl::Func(decl) if decl.exported => Some(&decl.name),
        Decl::Const(decl) if decl.exported => Some(&decl.name),
        Decl::Struct(decl) if decl.exported => Some(&decl.name),
        Decl::Enum(decl) if decl.exported => Some(&decl.name),
        Decl::Trait(decl) if decl.exported => Some(&decl.name),
        Decl::Distinct(decl) if decl.exported => Some(&decl.name),
        Decl::Alias(decl) if decl.exported => Some(&decl.name),
        _ => None,
    }
}

struct StdLoad {
    modules: Vec<SourceModule>,
    seen: FxHashSet<String>,
}

fn load_std_modules(modules: &[SourceModule], parser: &dyn SourceParser) -> Vec<SourceModule> {
    let mut load = StdLoad {
        modules: Vec::new(),
        seen: FxHashSet::default(),
    };
    for module in modules {
        add_std_imports(&mut load, parser, &module.parsed.ast);
    }
    load.modules
}

/// The Narra part of a builtin `std` module `std/<name>` is `std/ext/<name>`; empty otherwise
#[must_use]
pub fn extension_path(path: &str) -> String {
    if let Some(rest) = path.strip_prefix("std/")
        && !path.starts_with("std/ext/")
    {
        return format!("std/ext/{rest}");
    }
    String::new()
}

fn add_std_imports(load: &mut StdLoad, parser: &dyn SourceParser, ast: &File) {
    for import_decl in &ast.imports {
        add_std_module(load, parser, &import_decl.path);
        let extension = extension_path(&import_decl.path);
        if !extension.is_empty() {
            add_std_module(load, parser, &extension);
        }
    }
}

fn add_std_module(load: &mut StdLoad, parser: &dyn SourceParser, path: &str) {
    let Some(text) = stdtext::std_source_for(path) else {
        return;
    };
    if !load.seen.insert(path.to_owned()) {
        return;
    }
    let file = format!("std/src/{}.nra", path[4..].replace('/', "__"));
    let parsed = parser
        .parse(path, &file, Arc::from(text), false)
        .unwrap_or_else(|error| panic!("std source {path}: {}", error.message));
    let module = new_module(path.to_owned(), file.clone(), file, Arc::clone(&parsed));
    // The imports of a std module come before it
    add_std_imports(load, parser, &parsed.ast);
    load.modules.push(module);
}

struct Ordered {
    modules: Vec<SourceModule>,
    errors: Vec<LoadError>,
}

struct Walk {
    modules: Vec<Option<SourceModule>>,
    index: FxHashMap<String, usize>,
    state: Vec<u8>, // 0 new, 1 visiting, 2 done
    order: Vec<SourceModule>,
    stack: Vec<String>,
    errors: Vec<LoadError>,
}

fn order_modules(modules: Vec<SourceModule>) -> Ordered {
    let len = modules.len();
    let mut index = FxHashMap::default();
    index.reserve(len);
    for (i, module) in modules.iter().enumerate() {
        index.insert(module.path.clone(), i);
    }
    let mut walk = Walk {
        modules: modules.into_iter().map(Some).collect(),
        index,
        state: vec![0; len],
        order: Vec::with_capacity(len),
        stack: Vec::new(),
        errors: Vec::new(),
    };
    for i in 0..len {
        if walk.state[i] == 0 {
            visit(&mut walk, i);
        }
    }
    Ordered {
        modules: walk.order,
        errors: walk.errors,
    }
}

fn visit(walk: &mut Walk, index: usize) {
    let module = walk.modules[index]
        .take()
        .expect("unvisited module is present");
    walk.state[index] = 1;
    walk.stack.push(module.path.clone());
    for import_decl in module.imports.iter() {
        let Some(&dependency) = walk.index.get(import_decl.path.as_str()) else {
            continue;
        };
        let visit_state = walk.state[dependency];
        if visit_state == 1 {
            let start = walk
                .stack
                .iter()
                .position(|p| p == import_decl.path.as_str())
                .unwrap_or(0);
            let mut cycle: Vec<&str> = walk.stack[start..].iter().map(String::as_str).collect();
            cycle.push(import_decl.path.as_str());
            walk.errors.push(LoadError::new(
                "E0418",
                &module.file,
                import_decl.pos.line,
                import_decl.pos.column,
                format!("import cycle: {}", cycle.join(" -> ")),
            ));
        } else if visit_state == 0 {
            visit(walk, dependency);
        }
    }
    walk.stack.pop();
    walk.state[index] = 2;
    walk.order.push(module);
}

/// Splits a binary entry like `"cli.run"` into its resolved module path and function name
#[must_use]
pub fn entry_module(package: &Package, entry: &str) -> (String, String) {
    let Some((module_path, function_name)) = entry.rsplit_once('.') else {
        return (String::new(), entry.to_owned());
    };
    let qualified = format!("{}/{module_path}", package.name);
    for module in &package.modules {
        if module.path == qualified {
            return (module.path.clone(), function_name.to_owned());
        }
    }
    (module_path.to_owned(), function_name.to_owned())
}

/// Escapes and double-quotes `text` for `narrac pkg` dump output
#[must_use]
pub fn quote_dump(text: &str) -> String {
    format!("\"{}\"", lexer::escape_text(text).replace('"', "\\\""))
}

fn format_errors(errors: &[LoadError], with_codes: bool) -> String {
    use std::fmt::Write as _;

    let mut out = String::new();
    for error in errors {
        let label = if with_codes {
            format!("error {}", error.code)
        } else {
            "error".to_owned()
        };
        if error.file.is_empty() && error.line == 0 {
            writeln!(out, "{label} {}", error.message).expect("writing to String");
        } else {
            writeln!(
                out,
                "{label} {}:{}:{}: {}",
                error.file, error.line, error.column, error.message
            )
            .expect("writing to String");
        }
    }
    out
}

/// Formats `errors` without diagnostic codes
#[must_use]
pub fn error_text(errors: &[LoadError]) -> String {
    format_errors(errors, false)
}

/// Formats `errors` including diagnostic codes
#[must_use]
pub fn error_text_with_codes(errors: &[LoadError]) -> String {
    format_errors(errors, true)
}

fn list_line(out: &mut String, name: &str, items: &[String]) {
    use std::fmt::Write as _;

    if items.is_empty() {
        return;
    }
    out.push_str(name);
    for item in items {
        write!(out, " {}", quote_dump(item)).expect("writing to String");
    }
    out.push('\n');
}

/// Formats `package` in the `narrac pkg` dump format
#[must_use]
pub fn dump(package: &Package) -> String {
    use std::fmt::Write as _;

    let mut out = String::new();
    writeln!(out, "package {}", quote_dump(&package.name)).expect("writing to String");
    for binary_info in &package.binaries {
        let (module_path, function_name) = entry_module(package, &binary_info.entry);
        writeln!(
            out,
            "binary {} entry={} module={} fn={}",
            quote_dump(&binary_info.name),
            quote_dump(&binary_info.entry),
            quote_dump(&module_path),
            quote_dump(&function_name)
        )
        .expect("writing to String");
    }
    list_line(&mut out, "search", &package.search);
    for module in &package.modules {
        writeln!(
            out,
            "module {} file={}",
            quote_dump(&module.path),
            quote_dump(&module.file)
        )
        .expect("writing to String");
        if !module.exports.is_empty() {
            writeln!(out, "  exports {}", module.exports.join(",")).expect("writing to String");
        }
        for import_decl in module.imports.iter() {
            writeln!(
                out,
                "  import {}:{} {}",
                import_decl.pos.line,
                import_decl.pos.column,
                quote_dump(&import_decl.written_path)
            )
            .expect("writing to String");
        }
    }
    out
}

/// Verifies that module id ranges are disjoint and cover `[0, next_id)`
///
/// # Errors
///
/// Returns a message describing any overlap, gap, or out-of-range id interval
pub fn check_ids(package: &Package) -> Result<String, String> {
    let mut total: NodeId = 0;
    for (first, module) in package.modules.iter().enumerate() {
        let start = module.first_id();
        let end = module.end_id();
        if start < 0 || end < start || end > package.next_id {
            return Err(format!(
                "ids bad: {} has {start}..{end} with nextId {}",
                module.path, package.next_id
            ));
        }
        total += end - start;
        for other in &package.modules[first + 1..] {
            if start < other.end_id() && other.first_id() < end {
                return Err(format!(
                    "ids bad: {} and {} overlap",
                    module.path, other.path
                ));
            }
        }
    }
    if total != package.next_id {
        return Err(format!(
            "ids bad: the files use {total} ids but nextId is {}",
            package.next_id
        ));
    }
    Ok(format!("ids ok {}", package.next_id))
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;
    use std::sync::Arc;

    use nox_syntax::lexer;
    use nox_syntax::line_index::LineIndex;
    use rustc_hash::FxHashSet;

    use super::{Overlay, ParseCache, SourceParser};
    use crate::hash;

    struct TempDir {
        path: PathBuf,
    }

    impl TempDir {
        fn new(label: &str) -> Self {
            let pid = std::process::id();
            let nanos = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_or(0, |d| d.as_nanos());
            let path = std::env::temp_dir().join(format!("nox-project-mod-{label}-{pid}-{nanos}"));
            fs::create_dir_all(&path).expect("create temp dir");
            Self { path }
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ignored = fs::remove_dir_all(&self.path);
        }
    }

    #[test]
    fn parsed_source_lazily_caches_line_index_and_comments() {
        let text: Arc<str> = Arc::from("// doc\n/* block */\nfunction f(): int {\n  return 1\n}\n");
        let parsed = super::parse_source(
            Arc::clone(&text),
            hash::content_hash(&text),
            0,
            "src/f.nra",
            false,
        )
        .expect("parse");

        let index1 = parsed.line_index();
        let index2 = parsed.line_index();
        assert!(std::ptr::eq(index1, index2));
        assert_eq!(index1, &LineIndex::new(&text));

        let comments1 = parsed.comments();
        let comments2 = parsed.comments();
        assert!(std::ptr::eq(comments1.as_ptr(), comments2.as_ptr()));
        assert_eq!(comments1, lexer::lex_comments(&text).as_slice());
    }

    #[test]
    fn parse_cache_batch_preserves_order_and_contiguous_ids() {
        let batch_cache = ParseCache::new();
        let seq_cache = ParseCache::new();

        let items: Vec<(String, String, Arc<str>, bool)> = (0..6)
            .map(|i| {
                let text = format!(
                    "struct S{i} derives Shape {{\n  v: int,\n}}\nexport function f{i}(): int {{ return {i} }}\n"
                );
                (format!("k{i}"), format!("src/m{i}.nra"), Arc::from(text), true)
            })
            .collect();

        let seq_results: Vec<_> = items
            .iter()
            .map(|(k, f, t, d)| seq_cache.parse(k, f, Arc::clone(t), *d).expect("seq"))
            .collect();
        let batch_results = batch_cache.parse_batch(&items);
        assert_eq!(batch_results.len(), seq_results.len());
        for (seq, batch) in seq_results.iter().zip(&batch_results) {
            let batch = batch.as_ref().expect("batch ok");
            assert_eq!(batch.first_id, seq.first_id);
            assert_eq!(batch.end_id, seq.end_id);
            assert_eq!(batch.hash, seq.hash);
            assert_eq!(format!("{:#?}", batch.ast), format!("{:#?}", seq.ast));
        }
        assert_eq!(batch_cache.next_id(), seq_cache.next_id());

        // Second call hits cache with identical Arcs without advancing next_id
        let next_before = batch_cache.next_id();
        let second = batch_cache.parse_batch(&items);
        assert_eq!(batch_cache.next_id(), next_before);
        for (first, cached) in batch_results.iter().zip(&second) {
            assert!(Arc::ptr_eq(
                first.as_ref().expect("first"),
                cached.as_ref().expect("cached")
            ));
        }

        // Mixed batch with syntax errors preserves slot order without corrupting valid id ranges
        let mixed = vec![
            (
                "ok_a".to_owned(),
                "src/ok_a.nra".to_owned(),
                Arc::from("function a(): int { return 1 }\n"),
                false,
            ),
            (
                "bad".to_owned(),
                "src/bad.nra".to_owned(),
                Arc::from("function (\n"),
                false,
            ),
            (
                "ok_b".to_owned(),
                "src/ok_b.nra".to_owned(),
                Arc::from("function b(): int { return 2 }\n"),
                false,
            ),
        ];
        let mixed_cache = ParseCache::new();
        let mixed_res = mixed_cache.parse_batch(&mixed);
        let ok_a = mixed_res[0].as_ref().expect("ok_a");
        let err = mixed_res[1].as_ref().expect_err("bad syntax");
        assert_eq!(err.file, "src/bad.nra");
        assert_ne!(err.code, "");
        let ok_b = mixed_res[2].as_ref().expect("ok_b");
        assert_eq!(ok_a.first_id, 0);
        assert_eq!(ok_b.first_id, ok_a.end_id);
        assert_eq!(ok_b.end_id, mixed_cache.next_id());
    }

    #[test]
    fn parse_cache_allows_concurrent_parse_without_holding_lock() {
        let cache = ParseCache::new();
        let mut results: Vec<_> = std::thread::scope(|scope| {
            let handles: Vec<_> = (0..4)
                .map(|i| {
                    let cache_ref = &cache;
                    scope.spawn(move || {
                        let key = format!("doc/{}", i % 2);
                        let src: Arc<str> =
                            Arc::from(format!("export function f{i}(): int {{ return {i} }}\n"));
                        cache_ref
                            .parse(&key, "src/doc.nra", src, true)
                            .expect("concurrent parse")
                    })
                })
                .collect();
            handles
                .into_iter()
                .map(|h| h.join().expect("join"))
                .collect()
        });
        results.sort_by_key(|p| p.first_id);
        for pair in results.windows(2) {
            assert!(pair[0].end_id <= pair[1].first_id);
        }
    }

    #[test]
    fn collect_caps_depth_and_handles_symlink_cycles() {
        let scratch = TempDir::new("collect_depth");
        let src_dir = scratch.path.join("src");
        // Depth 128 dir is reachable; depth 130 dir is beyond MAX_DIR_DEPTH
        let mut at_128 = src_dir.clone();
        for _ in 0..128 {
            at_128.push("d");
        }
        let deep = at_128.join("d/d");
        fs::create_dir_all(&deep).expect("mkdir deep");
        fs::write(at_128.join("ok.nra"), "export function ok() {}\n").expect("write depth 128");
        fs::write(deep.join("too_deep.nra"), "export function nope() {}\n")
            .expect("write depth 130");

        let mut ancestors = FxHashSet::default();
        let mut out = Vec::new();
        super::collect(
            src_dir.to_str().expect("utf8"),
            "",
            0,
            &mut ancestors,
            &mut out,
        );
        assert_eq!(out.len(), 1);
        assert!(out[0].ends_with("/ok.nra"));
        assert!(!out.iter().any(|p| p.ends_with("too_deep.nra")));

        #[cfg(unix)]
        {
            let pkg = TempDir::new("symlink_cycle");
            let pkg_src = pkg.path.join("src");
            fs::create_dir_all(&pkg_src).expect("mkdir");
            fs::write(pkg.path.join("narra.toml"), "[package]\nname = \"app\"\n")
                .expect("manifest");
            fs::write(pkg_src.join("main.nra"), "function main() {}\n").expect("main");
            std::os::unix::fs::symlink(&pkg.path, pkg_src.join("loop")).expect("symlink");
            let loaded = super::load_cached(
                pkg.path.to_str().expect("utf8"),
                &Overlay::new(),
                &ParseCache::new(),
            )
            .expect("symlink loop skips cleanly");
            super::check_ids(&loaded).expect("contiguous ids");
        }
    }

    #[test]
    fn parse_source_shares_arc_and_unifies_derive_shape_arena() {
        let text: Arc<str> = Arc::from(
            "\
import * as Str from \"std/string\"
export distinct type Port = int derives Shape requires >= 1 && <= 65535
export struct Config derives Shape {
  port: Port,
  note: Option<string> = None,
}
",
        );
        let parsed = super::parse_source(
            Arc::clone(&text),
            hash::content_hash(&text),
            10,
            "src/cfg.nra",
            true,
        )
        .expect("parse with derives");
        assert!(Arc::ptr_eq(&parsed.text, &text));
        assert!(Arc::ptr_eq(&parsed.ast.facts.source, &text));
        assert_eq!(parsed.first_id, 10);
        assert!(parsed.end_id > parsed.first_id);
        let ids = nox_syntax::idcheck::collect_ids(&parsed.ast);
        nox_syntax::idcheck::check_id_list(&ids, parsed.first_id, parsed.end_id)
            .expect("single arena id range after derives");
    }
}
