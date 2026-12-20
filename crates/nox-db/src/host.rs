use std::borrow::Cow;
use std::collections::VecDeque;
use std::panic::AssertUnwindSafe;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::nonpoison::{Mutex, RwLock};
use std::sync::{Arc, OnceLock};
use std::thread;

use nox_check::check::check::DeclaredPackage;
use nox_check::check::{buildconditions, declare};
use nox_check::driver::buildtarget::{self, BuildTarget};
use nox_lint::{LintConfig, LoadedLintConfig};
use nox_project::manifest::LoadError;
use nox_project::modules::{self, Package, ParseCache, ParsedSource, SourceOverlay, SourceParser};
use nox_project::{depload, workspace};
use nox_syntax::ast::NodeId;
use nox_syntax::line_index::LineIndex;
use nox_syntax::parser::{self, Diagnostic, Parsed};
use rustc_hash::{FxHashMap, FxHashSet};
use xxhash_rust::xxh3;

use crate::cancel::{Cancellable, Cancelled};
use crate::check_cache::{self, CheckCache, CheckedProgram, LintCheckInput, PackageCheck};
use crate::disk_cache::DiskCache;
use crate::lint_cache::{
    self, AstLintCache, DocumentLints, LintConfigCache, LintConfigOverride, ModuleLint,
    PackageLints,
};
use crate::{project, uri};

type SnapshotCacheMap<T> = Mutex<FxHashMap<String, Arc<OnceLock<T>>>>;
type ParseCell = Arc<OnceLock<Arc<SyntaxParse>>>;
type PackageCheckOutcome = Result<Arc<PackageCheck>, Vec<LoadError>>;

const MAX_SYNTAX_PARSES: usize = 64;

/// Server options that affect incremental checking
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct DbConfig {
    /// Disables incremental reuse and checks packages in full
    pub full_check: bool,
    /// Prints per-check incremental trace lines to stderr
    pub trace: bool,
}

/// Snapshot of an open editor document
#[derive(Debug, Clone)]
pub struct DocumentSnapshot {
    /// Document URI as reported by the LSP client
    pub uri: String,
    /// Decoded filesystem path when `uri` uses the `file://` scheme
    pub path: Option<String>,
    /// Client document version number
    pub version: i32,
    /// Full buffer contents
    pub text: Arc<str>,
    /// Content hash of `text`
    pub hash: u64,
}

/// Cached single-file parse and line index keyed by content hash
#[derive(Debug)]
pub struct SyntaxParse {
    /// Source text that produced `parsed` and `line_index`
    pub text: Arc<str>,
    /// Content hash of `text`
    pub hash: u64,
    /// Parsed AST or syntax error diagnostic
    pub parsed: Result<Arc<Parsed>, Diagnostic>,
    /// Precomputed byte-to-line/column index for `text`
    pub line_index: LineIndex,
}

#[derive(Debug, Default)]
struct SyntaxParseCache {
    entries: FxHashMap<u64, ParseCell>,
    order: VecDeque<u64>,
}

impl SyntaxParseCache {
    fn get_or_insert_cell(&mut self, hash: u64) -> ParseCell {
        if let Some(cell) = self.entries.get(&hash) {
            return Arc::clone(cell);
        }
        if self.entries.len() >= MAX_SYNTAX_PARSES
            && let Some(oldest) = self.order.pop_front()
        {
            self.entries.remove(&oldest);
        }
        let cell = Arc::new(OnceLock::new());
        self.entries.insert(hash, Arc::clone(&cell));
        self.order.push_back(hash);
        cell
    }
}

#[derive(Debug)]
struct SharedCaches {
    syntax_parses: Mutex<SyntaxParseCache>,
    project_parses: RwLock<ParseCache>,
    live_ids_by_pkg: Mutex<FxHashMap<String, i32>>,
    host_target: OnceLock<BuildTarget>,
    parse_epoch: AtomicU64,
    check_cache: Mutex<CheckCache>,
    programs: Mutex<FxHashMap<String, Arc<CheckedProgram>>>,
    disk_cache: RwLock<Option<DiskCache>>,
    lint_configs: Mutex<LintConfigCache>,
    ast_lints: Mutex<AstLintCache>,
}

impl Default for SharedCaches {
    fn default() -> Self {
        Self {
            syntax_parses: Mutex::default(),
            project_parses: RwLock::default(),
            live_ids_by_pkg: Mutex::default(),
            host_target: OnceLock::new(),
            parse_epoch: AtomicU64::default(),
            check_cache: Mutex::default(),
            programs: Mutex::default(),
            disk_cache: RwLock::new(DiskCache::open_default()),
            lint_configs: Mutex::default(),
            ast_lints: Mutex::default(),
        }
    }
}

impl SharedCaches {
    fn needs_project_reset(&self, cache: &ParseCache) -> bool {
        let live: i32 = self.live_ids_by_pkg.lock().values().sum();
        cache.next_id() > 4 * live + 100_000
    }
}

#[derive(Debug)]
struct SnapshotState {
    revision: u64,
    current_revision: Arc<AtomicU64>,
    config: DbConfig,
    lint_override: LintConfigOverride,
    documents_by_uri: Arc<FxHashMap<String, DocumentSnapshot>>,
    documents_by_path: Arc<FxHashMap<String, DocumentSnapshot>>,
    disk_files: SnapshotCacheMap<Result<Arc<str>, String>>,
    packages: SnapshotCacheMap<Result<Arc<Package>, Vec<LoadError>>>,
    declared_packages: SnapshotCacheMap<Result<Arc<DeclaredPackage>, Vec<LoadError>>>,
    package_checks: SnapshotCacheMap<Result<Arc<PackageCheck>, Vec<LoadError>>>,
    checked_programs: SnapshotCacheMap<Result<Arc<CheckedProgram>, Vec<LoadError>>>,
    package_lints: SnapshotCacheMap<Result<Arc<PackageLints>, Vec<LoadError>>>,
    caches: Arc<SharedCaches>,
}

fn snapshot_cell<T>(map: &SnapshotCacheMap<T>, key: &str) -> Arc<OnceLock<T>> {
    let mut entries = map.lock();
    Arc::clone(
        entries
            .entry(key.to_owned())
            .or_insert_with(|| Arc::new(OnceLock::new())),
    )
}

/// Single-writer state owned by the LSP main loop thread
#[derive(Debug)]
pub struct AnalysisHost {
    revision: Arc<AtomicU64>,
    config: DbConfig,
    lint_override: LintConfigOverride,
    documents_by_uri: Arc<FxHashMap<String, DocumentSnapshot>>,
    documents_by_path: Arc<FxHashMap<String, DocumentSnapshot>>,
    caches: Arc<SharedCaches>,
    cached_snapshot: Option<Analysis>,
}

/// Immutable, cheaply cloneable view over one edit revision
#[derive(Debug, Clone)]
pub struct Analysis {
    inner: Arc<SnapshotState>,
}

/// Fast content hash for cache keys
#[must_use]
pub fn content_hash(text: &str) -> u64 {
    xxh3::xxh3_64(text.as_bytes())
}

impl Default for AnalysisHost {
    fn default() -> Self {
        Self::new()
    }
}

impl AnalysisHost {
    /// Creates a host with default [`DbConfig`]
    #[must_use]
    pub fn new() -> Self {
        Self::with_config(DbConfig::default())
    }

    /// Creates a host configured with `config`
    #[must_use]
    pub fn with_config(config: DbConfig) -> Self {
        Self {
            revision: Arc::new(AtomicU64::new(1)),
            config,
            lint_override: LintConfigOverride::default(),
            documents_by_uri: Arc::new(FxHashMap::default()),
            documents_by_path: Arc::new(FxHashMap::default()),
            caches: Arc::new(SharedCaches::default()),
            cached_snapshot: None,
        }
    }

    /// Returns the active [`DbConfig`]
    #[must_use]
    pub const fn config(&self) -> DbConfig {
        self.config
    }

    /// Replaces the config and bumps revision when it changes
    pub fn set_config(&mut self, config: DbConfig) {
        if self.config != config {
            self.config = config;
            self.bump_revision();
        }
    }

    /// Returns the active LSP lint configuration override
    #[must_use]
    pub const fn lint_override(&self) -> LintConfigOverride {
        self.lint_override
    }

    /// Replaces the lint override and bumps revision when it changes
    pub fn set_lint_override(&mut self, override_config: LintConfigOverride) {
        if self.lint_override != override_config {
            self.lint_override = override_config;
            self.bump_revision();
        }
    }

    /// Clears cached lint config files and bumps revision
    pub fn invalidate_lint_config_cache(&mut self) {
        self.caches.lint_configs.lock().clear();
        self.bump_revision();
    }

    /// Replaces the persistent disk cache handle and returns `self`
    #[must_use]
    pub fn with_disk_cache(mut self, cache: Option<DiskCache>) -> Self {
        self.set_disk_cache(cache);
        self
    }

    /// Replaces the persistent disk cache handle and bumps revision
    pub fn set_disk_cache(&mut self, cache: Option<DiskCache>) {
        *self.caches.disk_cache.write() = cache;
        self.bump_revision();
    }

    /// Returns a clone of the configured disk cache handle, if enabled
    #[must_use]
    pub fn disk_cache(&self) -> Option<DiskCache> {
        self.caches.disk_cache.read().clone()
    }

    /// Returns the current edit revision counter
    #[must_use]
    pub fn revision(&self) -> u64 {
        self.revision.load(Ordering::Acquire)
    }

    /// Advances the revision counter and invalidates the cached snapshot
    pub fn bump_revision(&mut self) {
        self.revision.fetch_add(1, Ordering::AcqRel);
        self.cached_snapshot = None;
    }

    /// Opens or replaces an in-memory document overlay at `uri`
    pub fn open_document(
        &mut self,
        uri: impl Into<String>,
        version: i32,
        text: impl Into<Arc<str>>,
    ) {
        self.upsert_document(uri.into(), version, text.into());
    }

    /// Updates the in-memory overlay contents for `uri`
    pub fn change_document(&mut self, uri: &str, version: i32, text: impl Into<Arc<str>>) {
        self.upsert_document(uri.to_owned(), version, text.into());
    }

    /// Removes the overlay for `uri` and returns whether it was open
    pub fn close_document(&mut self, uri: &str) -> bool {
        let Some(removed) = Arc::make_mut(&mut self.documents_by_uri).remove(uri) else {
            return false;
        };
        if let Some(path) = removed.path {
            let replacement = self
                .documents_by_uri
                .values()
                .find(|doc| doc.path.as_deref() == Some(path.as_str()))
                .cloned();
            let by_path = Arc::make_mut(&mut self.documents_by_path);
            match replacement {
                Some(doc) => {
                    by_path.insert(path, doc);
                }
                None => {
                    by_path.remove(&path);
                }
            }
        }
        self.bump_revision();
        true
    }

    /// Updates the buffer if `text` differs from the open document; a clean save keeps the revision
    pub fn did_save(&mut self, uri: &str, text: Option<&str>) {
        if let Some(saved) = text
            && self.document_text(uri).map(AsRef::as_ref) != Some(saved)
        {
            let version = self.document_version(uri).unwrap_or(0);
            self.upsert_document(uri.to_owned(), version, Arc::from(saved));
        }
    }

    /// Invalidates cached disk reads by bumping the revision
    pub fn reload_disk(&mut self) {
        self.bump_revision();
    }

    /// Returns the open document snapshot for `uri`, if any
    #[must_use]
    pub fn document(&self, uri: &str) -> Option<&DocumentSnapshot> {
        self.documents_by_uri.get(uri)
    }

    /// Returns the open overlay text for `uri`, if any
    #[must_use]
    pub fn document_text(&self, uri: &str) -> Option<&Arc<str>> {
        self.documents_by_uri.get(uri).map(|doc| &doc.text)
    }

    /// Returns the open document version for `uri`, if any
    #[must_use]
    pub fn document_version(&self, uri: &str) -> Option<i32> {
        self.documents_by_uri.get(uri).map(|doc| doc.version)
    }

    /// Iterates over all currently open document snapshots
    pub fn open_documents(&self) -> impl Iterator<Item = &DocumentSnapshot> {
        self.documents_by_uri.values()
    }

    /// Returns an immutable snapshot for the current revision, reusing it until the next edit
    #[must_use]
    pub fn snapshot(&mut self) -> Analysis {
        if let Some(snapshot) = &self.cached_snapshot {
            return snapshot.clone();
        }
        let snapshot = Analysis {
            inner: Arc::new(SnapshotState {
                revision: self.revision(),
                current_revision: Arc::clone(&self.revision),
                config: self.config,
                lint_override: self.lint_override,
                documents_by_uri: Arc::clone(&self.documents_by_uri),
                documents_by_path: Arc::clone(&self.documents_by_path),
                disk_files: Mutex::new(FxHashMap::default()),
                packages: Mutex::new(FxHashMap::default()),
                declared_packages: Mutex::new(FxHashMap::default()),
                package_checks: Mutex::new(FxHashMap::default()),
                checked_programs: Mutex::new(FxHashMap::default()),
                package_lints: Mutex::new(FxHashMap::default()),
                caches: Arc::clone(&self.caches),
            }),
        };
        self.cached_snapshot = Some(snapshot.clone());
        snapshot
    }

    fn upsert_document(&mut self, uri: String, version: i32, text: Arc<str>) {
        let path = uri::uri_to_path(&uri).map(|p| clean_path_key(&p).into_owned());
        let hash = content_hash(&text);
        let snapshot = DocumentSnapshot {
            uri: uri.clone(),
            path: path.clone(),
            version,
            text,
            hash,
        };
        if let Some(path) = path {
            Arc::make_mut(&mut self.documents_by_path).insert(path, snapshot.clone());
        }
        Arc::make_mut(&mut self.documents_by_uri).insert(uri, snapshot);
        self.bump_revision();
    }
}

struct SnapshotOverlay<'a>(&'a Analysis);

impl SourceOverlay for SnapshotOverlay<'_> {
    fn has_overlay(&self, path: &str) -> bool {
        self.0.document_by_path(path).is_some()
    }

    fn read_source(&self, path: &str) -> Result<Arc<str>, String> {
        self.0.interrupt();
        self.0.read_path_result(path)
    }
}

struct CancellableParser<'a> {
    analysis: &'a Analysis,
    cache: &'a ParseCache,
}

impl SourceParser for CancellableParser<'_> {
    fn parse(
        &self,
        key: &str,
        file: &str,
        text: Arc<str>,
        derive: bool,
    ) -> Result<Arc<ParsedSource>, LoadError> {
        self.analysis.interrupt();
        self.cache.parse(key, file, text, derive)
    }

    fn parse_batch(
        &self,
        items: &[(String, String, Arc<str>, bool)],
    ) -> Vec<Result<Arc<ParsedSource>, LoadError>> {
        self.analysis.interrupt();
        let parsed = self.cache.parse_batch(items);
        self.analysis.interrupt();
        parsed
    }

    fn next_id(&self) -> NodeId {
        self.cache.next_id()
    }
}

impl Analysis {
    /// Returns the revision number captured by this snapshot
    #[must_use]
    pub fn revision(&self) -> u64 {
        self.inner.revision
    }

    /// Returns the [`DbConfig`] captured by this snapshot
    #[must_use]
    pub fn config(&self) -> DbConfig {
        self.inner.config
    }

    /// Returns the lint override captured by this snapshot
    #[must_use]
    pub fn lint_override(&self) -> LintConfigOverride {
        self.inner.lint_override
    }

    /// Returns a clone of the disk cache handle visible to this snapshot
    #[must_use]
    pub fn disk_cache(&self) -> Option<DiskCache> {
        self.inner.caches.disk_cache.read().clone()
    }

    /// Reports whether a newer edit has superseded this snapshot
    #[must_use]
    pub fn is_cancelled(&self) -> bool {
        self.inner.current_revision.load(Ordering::Acquire) != self.inner.revision
    }

    /// # Errors
    /// Returns [`Cancelled`] if a newer edit superseded this snapshot
    pub fn check_cancelled(&self) -> Cancellable<()> {
        if self.is_cancelled() {
            Err(Cancelled)
        } else {
            Ok(())
        }
    }

    /// Checks cancellation and unwinds with [`Cancelled`] if superseded
    pub fn interrupt(&self) {
        if self.is_cancelled() {
            Cancelled::throw();
        }
    }

    /// # Errors
    /// Returns [`Cancelled`] if a newer edit supersedes this snapshot before or during `compute`
    pub fn run_cancellable<T>(&self, compute: impl FnOnce() -> T) -> Cancellable<T> {
        self.check_cancelled()?;
        // Cancelled::throw only fires outside locks, and real panics resume unwinding immediately
        let result = Cancelled::catch(AssertUnwindSafe(compute))?;
        self.check_cancelled()?;
        Ok(result)
    }

    /// Returns the open document snapshot for `uri`, if any
    #[must_use]
    pub fn document(&self, uri: &str) -> Option<&DocumentSnapshot> {
        self.inner.documents_by_uri.get(uri)
    }

    /// Returns the open document snapshot matching filesystem `path`, if any
    #[must_use]
    pub fn document_by_path(&self, path: &str) -> Option<&DocumentSnapshot> {
        self.inner
            .documents_by_path
            .get(clean_path_key(path).as_ref())
    }

    /// Iterates over all open document snapshots captured by this snapshot
    pub fn open_documents(&self) -> impl Iterator<Item = &DocumentSnapshot> {
        self.inner.documents_by_uri.values()
    }

    /// # Errors
    /// Returns [`Cancelled`] if a newer edit superseded this snapshot
    pub fn document_text(&self, uri: &str) -> Cancellable<Option<Arc<str>>> {
        self.check_cancelled()?;
        if let Some(doc) = self.inner.documents_by_uri.get(uri) {
            return Ok(Some(Arc::clone(&doc.text)));
        }
        let Some(path) = uri::uri_to_path(uri) else {
            return Ok(None);
        };
        self.read_path(&path)
    }

    fn read_path_result(&self, path: &str) -> Result<Arc<str>, String> {
        let key = clean_path_key(path);
        if let Some(doc) = self.inner.documents_by_path.get(key.as_ref()) {
            return Ok(Arc::clone(&doc.text));
        }
        let cell = snapshot_cell(&self.inner.disk_files, key.as_ref());
        cell.get_or_init(|| {
            std::fs::read_to_string(key.as_ref())
                .map(Arc::from)
                .map_err(|error| format!("{key}: {error}"))
        })
        .clone()
    }

    /// # Errors
    /// Returns [`Cancelled`] if a newer edit superseded this snapshot
    pub fn read_path(&self, path: &str) -> Cancellable<Option<Arc<str>>> {
        self.check_cancelled()?;
        let text = self.read_path_result(path).ok();
        self.check_cancelled()?;
        Ok(text)
    }

    /// Parses `uri` (from open buffer or disk) via the content-hashed parse cache
    ///
    /// # Errors
    /// Returns [`Cancelled`] if a newer edit superseded this snapshot
    pub fn parse_document(&self, uri: &str) -> Cancellable<Option<Arc<SyntaxParse>>> {
        let Some(text) = self.document_text(uri)? else {
            return Ok(None);
        };
        let hash = self
            .inner
            .documents_by_uri
            .get(uri)
            .map_or_else(|| content_hash(&text), |doc| doc.hash);
        Ok(Some(self.parse_text_with_hash(text, hash)?))
    }

    /// Parses `text` via the content-hashed parse cache
    ///
    /// # Errors
    /// Returns [`Cancelled`] if a newer edit superseded this snapshot
    pub fn parse_text(&self, text: Arc<str>) -> Cancellable<Arc<SyntaxParse>> {
        let hash = content_hash(&text);
        self.parse_text_with_hash(text, hash)
    }

    fn parse_text_with_hash(&self, text: Arc<str>, hash: u64) -> Cancellable<Arc<SyntaxParse>> {
        self.check_cancelled()?;
        let cell = {
            let mut cache = self.inner.caches.syntax_parses.lock();
            cache.get_or_insert_cell(hash)
        };
        let syntax = Arc::clone(cell.get_or_init(|| {
            let parsed = parser::parse(&text, 0).map(Arc::new);
            let line_index = LineIndex::new(&text);
            Arc::new(SyntaxParse {
                text,
                hash,
                parsed,
                line_index,
            })
        }));
        self.check_cancelled()?;
        Ok(syntax)
    }

    /// Loads `load_path` (package folder or standalone `.nra`) with open-document overlays and
    /// package-wide node-id `ParseCache`, cached per snapshot
    ///
    /// # Errors
    /// Returns [`Cancelled`] if a newer edit superseded this snapshot
    pub fn load_package(
        &self,
        load_path: &str,
    ) -> Cancellable<Result<Arc<Package>, Vec<LoadError>>> {
        self.check_cancelled()?;
        let cell = snapshot_cell(&self.inner.packages, load_path);
        self.run_cancellable(|| {
            cell.get_or_init(|| self.load_package_uncached(load_path))
                .clone()
        })
    }

    /// Finds and loads the enclosing package (or single file) for `uri`
    ///
    /// # Errors
    /// Returns [`Cancelled`] if a newer edit superseded this snapshot
    pub fn load_document_package(
        &self,
        uri: &str,
    ) -> Cancellable<Option<Result<Arc<Package>, Vec<LoadError>>>> {
        let Some(path) = uri::uri_to_path(uri) else {
            return Ok(None);
        };
        let load_path = project::find_package_directory(&path).unwrap_or(path);
        Ok(Some(self.load_package(&load_path)?))
    }

    /// Runs the M3 declaration pass on `load_path` (recording per-module interface hashes),
    /// cached per snapshot and cancellable between modules
    ///
    /// # Errors
    /// Returns [`Cancelled`] if a newer edit superseded this snapshot
    pub fn declare_package(
        &self,
        load_path: &str,
    ) -> Cancellable<Result<Arc<DeclaredPackage>, Vec<LoadError>>> {
        self.check_cancelled()?;
        let cell = snapshot_cell(&self.inner.declared_packages, load_path);
        let interrupt = || self.interrupt();
        self.run_cancellable(|| {
            cell.get_or_init(|| {
                let package = match self.load_package(load_path) {
                    Ok(Ok(package)) => package,
                    Ok(Err(errors)) => return Err(errors),
                    Err(Cancelled) => Cancelled::throw(),
                };
                let target = self.build_target_for(&package);
                Ok(Arc::new(declare::declare_package_with(
                    &package, &target, &interrupt,
                )))
            })
            .clone()
        })
    }

    /// Loads and runs the declaration pass for the package enclosing `uri`
    ///
    /// # Errors
    /// Returns [`Cancelled`] if a newer edit superseded this snapshot
    pub fn declare_document_package(
        &self,
        uri: &str,
    ) -> Cancellable<Option<Result<Arc<DeclaredPackage>, Vec<LoadError>>>> {
        let Some(path) = uri::uri_to_path(uri) else {
            return Ok(None);
        };
        let load_path = project::find_package_directory(&path).unwrap_or(path);
        Ok(Some(self.declare_package(&load_path)?))
    }

    /// Incrementally type-checks the package at `load_path` (`lspcache.nra`)
    ///
    /// # Errors
    /// Returns [`Cancelled`] if a newer edit superseded this snapshot
    pub fn check_package(
        &self,
        load_path: &str,
    ) -> Cancellable<Result<Arc<PackageCheck>, Vec<LoadError>>> {
        self.check_cancelled()?;
        let cell = snapshot_cell(&self.inner.package_checks, load_path);
        let interrupt = || self.interrupt();
        self.run_cancellable(|| {
            cell.get_or_init(|| {
                let package = match self.load_package(load_path) {
                    Ok(Ok(package)) => package,
                    Ok(Err(errors)) => return Err(errors),
                    Err(Cancelled) => Cancelled::throw(),
                };
                let target = self.build_target_for(&package);
                let disk_cache = self.disk_cache();
                let non_workspace_deps = self.non_workspace_deps(&package);
                let lint_config = self
                    .load_effective_lint(&package.directory)
                    .ok()
                    .map(|(cfg, _)| cfg)
                    .filter(|cfg| cfg.enable && cfg.type_aware);
                let lint_hash = lint_config.as_ref().map(LintConfig::config_hash);
                let epoch = self.inner.caches.parse_epoch.load(Ordering::Acquire);
                let plan = self.inner.caches.check_cache.lock().plan(
                    epoch,
                    self.inner.config.full_check,
                    &package,
                    &target,
                    disk_cache.as_ref(),
                    &non_workspace_deps,
                    lint_hash,
                );

                let is_cancelled = || self.is_cancelled();
                let lint_input =
                    lint_config
                        .as_ref()
                        .zip(lint_hash)
                        .map(|(config, hash)| LintCheckInput {
                            config,
                            config_hash: hash,
                        });
                let computed = check_cache::compute_package_check(
                    plan,
                    package,
                    target,
                    lint_input,
                    &is_cancelled,
                    &interrupt,
                );
                {
                    let mut cache = self.inner.caches.check_cache.lock();
                    if !self.is_cancelled()
                        && self.inner.caches.parse_epoch.load(Ordering::Acquire) == epoch
                    {
                        cache.commit(epoch, &computed, disk_cache.as_ref(), &non_workspace_deps);
                    }
                }
                if let Some(whole) = &computed.whole_program {
                    let mut programs = self.inner.caches.programs.lock();
                    if !self.is_cancelled()
                        && self.inner.caches.parse_epoch.load(Ordering::Acquire) == epoch
                    {
                        programs.insert(computed.package_key.clone(), Arc::clone(whole));
                    }
                }
                if self.inner.config.trace {
                    eprintln!("check: {}", computed.outcome.trace);
                }
                Ok(Arc::clone(&computed.outcome))
            })
            .clone()
        })
    }

    /// Incrementally type-checks multiple independent package paths concurrently when helpful
    ///
    /// # Errors
    /// Returns [`Cancelled`] if a newer edit superseded this snapshot
    pub fn check_packages(
        &self,
        load_paths: &[&str],
    ) -> Cancellable<Vec<Result<Arc<PackageCheck>, Vec<LoadError>>>> {
        self.check_cancelled()?;
        let workers = check_cache::parallel_workers(load_paths.len());
        if workers < 2 {
            return load_paths
                .iter()
                .map(|path| self.check_package(path))
                .collect();
        }

        let mut results: Vec<Option<Cancellable<PackageCheckOutcome>>> =
            vec![None; load_paths.len()];
        let chunk_len = load_paths.len().div_ceil(workers);
        thread::scope(|scope| {
            for (slot_chunk, path_chunk) in results
                .chunks_mut(chunk_len)
                .zip(load_paths.chunks(chunk_len))
            {
                scope.spawn(move || {
                    for (slot, &path) in slot_chunk.iter_mut().zip(path_chunk) {
                        *slot = Some(self.check_package(path));
                    }
                });
            }
        });
        results
            .into_iter()
            .map(|entry| entry.unwrap_or(Err(Cancelled)))
            .collect()
    }

    /// Incrementally type-checks the package enclosing `uri`
    ///
    /// # Errors
    /// Returns [`Cancelled`] if a newer edit superseded this snapshot
    pub fn check_document_package(
        &self,
        uri: &str,
    ) -> Cancellable<Option<Result<Arc<PackageCheck>, Vec<LoadError>>>> {
        let Some(path) = uri::uri_to_path(uri) else {
            return Ok(None);
        };
        let load_path = project::find_package_directory(&path).unwrap_or(path);
        Ok(Some(self.check_package(&load_path)?))
    }

    /// Returns a full type-checked program state for `load_path`, reusing identical cached builds
    ///
    /// # Errors
    /// Returns [`Cancelled`] if a newer edit superseded this snapshot
    pub fn program_for_package(
        &self,
        load_path: &str,
    ) -> Cancellable<Result<Arc<CheckedProgram>, Vec<LoadError>>> {
        self.check_cancelled()?;
        let cell = snapshot_cell(&self.inner.checked_programs, load_path);
        let interrupt = || self.interrupt();
        self.run_cancellable(|| {
            cell.get_or_init(|| {
                let package = match self.load_package(load_path) {
                    Ok(Ok(package)) => package,
                    Ok(Err(errors)) => return Err(errors),
                    Err(Cancelled) => Cancelled::throw(),
                };
                let target = self.build_target_for(&package);
                let package_key = check_cache::package_cache_key(&package);
                let epoch = self.inner.caches.parse_epoch.load(Ordering::Acquire);
                let cached = self
                    .inner
                    .caches
                    .programs
                    .lock()
                    .get(&package_key)
                    .filter(|cached| {
                        cached.target == target
                            && check_cache::same_package_modules(&cached.package, &package)
                    })
                    .cloned();
                if let Some(cached) = cached {
                    return Ok(cached);
                }

                let disk_cache = self.disk_cache();
                let program = Arc::new(check_cache::check_program_state(
                    package,
                    target,
                    disk_cache.as_ref(),
                    &interrupt,
                ));
                {
                    let mut programs = self.inner.caches.programs.lock();
                    if !self.is_cancelled()
                        && self.inner.caches.parse_epoch.load(Ordering::Acquire) == epoch
                    {
                        programs.insert(package_key, Arc::clone(&program));
                    }
                }
                Ok(program)
            })
            .clone()
        })
    }

    /// Returns a full type-checked program state for the package enclosing `uri`
    ///
    /// # Errors
    /// Returns [`Cancelled`] if a newer edit superseded this snapshot
    pub fn program_for_document(
        &self,
        uri: &str,
    ) -> Cancellable<Option<Result<Arc<CheckedProgram>, Vec<LoadError>>>> {
        let Some(path) = uri::uri_to_path(uri) else {
            return Ok(None);
        };
        let load_path = project::find_package_directory(&path).unwrap_or(path);
        Ok(Some(self.program_for_package(&load_path)?))
    }

    fn load_effective_lint(
        &self,
        start_path: &str,
    ) -> Result<(LintConfig, Arc<LoadedLintConfig>), String> {
        let loaded = self
            .inner
            .caches
            .lint_configs
            .lock()
            .get_or_load(Path::new(start_path), &self.inner.documents_by_path)?;
        let effective = self.inner.lint_override.apply_to(&loaded.config);
        Ok((effective, loaded))
    }

    fn lint_config_load_error(err: String) -> Vec<LoadError> {
        vec![LoadError::new("E0000", "nox.toml", 1, 1, err)]
    }

    /// Discovers and resolves effective `nox-lint` config for `load_path`
    ///
    /// # Errors
    /// Returns [`Cancelled`] if superseded, or a config parse error inside `Ok(Err(...))`
    pub fn lint_config_for_package(
        &self,
        load_path: &str,
    ) -> Cancellable<Result<LintConfig, String>> {
        self.check_cancelled()?;
        let res = self.load_effective_lint(load_path).map(|(cfg, _)| cfg);
        self.check_cancelled()?;
        Ok(res)
    }

    /// Discovers and resolves effective `nox-lint` config for `uri`
    ///
    /// # Errors
    /// Returns [`Cancelled`] if superseded, or a config parse error inside `Ok(Some(Err(...)))`
    pub fn lint_config_for_document(
        &self,
        uri: &str,
    ) -> Cancellable<Option<Result<LintConfig, String>>> {
        self.check_cancelled()?;
        let Some(path) = uri::uri_to_path(uri) else {
            return Ok(None);
        };
        let load_path = project::find_package_directory(&path).unwrap_or(path);
        Ok(Some(self.lint_config_for_package(&load_path)?))
    }

    /// Runs `nox-lint` across `load_path`, reusing cached per-module diagnostics
    ///
    /// # Errors
    /// Returns [`Cancelled`] if a newer edit superseded this snapshot
    pub fn lint_package(
        &self,
        load_path: &str,
    ) -> Cancellable<Result<Arc<PackageLints>, Vec<LoadError>>> {
        self.check_cancelled()?;
        let cell = snapshot_cell(&self.inner.package_lints, load_path);
        let interrupt = || self.interrupt();
        self.run_cancellable(|| {
            cell.get_or_init(|| {
                let package = match self.load_package(load_path) {
                    Ok(Ok(package)) => package,
                    Ok(Err(errors)) => return Err(errors),
                    Err(Cancelled) => Cancelled::throw(),
                };
                let (config, _) = match self.load_effective_lint(&package.directory) {
                    Ok(res) => res,
                    Err(err) => return Err(Self::lint_config_load_error(err)),
                };
                let config_hash = config.config_hash();
                if !config.enable {
                    return Ok(Arc::new(PackageLints {
                        package,
                        config,
                        config_hash,
                        modules: Vec::new(),
                        cache_hits: 0,
                        recomputed: 0,
                    }));
                }

                if config.type_aware
                    && let Err(err) = match self.check_package(load_path) {
                        Ok(Ok(_)) => Ok(()),
                        Ok(Err(errors)) => Err(errors),
                        Err(Cancelled) => Cancelled::throw(),
                    }
                {
                    return Err(err);
                }

                let epoch = self.inner.caches.parse_epoch.load(Ordering::Acquire);
                let disk_cache = self.disk_cache();
                let collected_lints = {
                    let cache = self.inner.caches.check_cache.lock();
                    let iface_hashes = if config.type_aware {
                        cache.results_for_package(&package).map_or_else(
                            || vec![0_u64; package.modules.len()],
                            |results| {
                                lint_cache::module_interfaces_hashes(&package, &results, true)
                            },
                        )
                    } else {
                        lint_cache::module_interfaces_hashes(&package, &[], false)
                    };
                    cache.collect_package_lints(&package, &iface_hashes, config_hash)
                };
                let mut collected = collected_lints.slots;
                let missing = collected_lints.missing;
                let mut cache_hits = collected_lints.stats.0;
                let mut recomputed = collected_lints.stats.1;
                if !missing.is_empty() {
                    let program = if config.type_aware {
                        match self.program_for_package(load_path) {
                            Ok(Ok(program)) => Some(program),
                            Ok(Err(errors)) => return Err(errors),
                            Err(Cancelled) => Cancelled::throw(),
                        }
                    } else {
                        None
                    };
                    let missing_indices: Vec<usize> =
                        missing.iter().map(|&(index, _)| index).collect();
                    let checker_pair = program.as_deref().map(|p| (&p.checker, &p.effects));
                    let is_cancelled = || self.is_cancelled();
                    let diags = lint_cache::lint_modules_parallel(
                        checker_pair,
                        &package.modules,
                        &missing_indices,
                        &config,
                        &is_cancelled,
                        &interrupt,
                    );
                    recomputed = missing_indices.len();
                    cache_hits = collected.len().saturating_sub(recomputed);

                    let mut by_index: FxHashMap<usize, Arc<[nox_lint::LintDiagnostic]>> =
                        FxHashMap::default();
                    let mut store_entries = Vec::with_capacity(missing_indices.len());
                    for ((index, iface_hash), diag) in missing.into_iter().zip(diags) {
                        by_index.insert(index, Arc::clone(&diag));
                        store_entries.push((index, iface_hash, diag));
                    }
                    {
                        let mut cache = self.inner.caches.check_cache.lock();
                        if !self.is_cancelled()
                            && self.inner.caches.parse_epoch.load(Ordering::Acquire) == epoch
                        {
                            cache.store_module_lints(
                                &package,
                                store_entries,
                                config_hash,
                                disk_cache.as_ref(),
                            );
                        }
                    }
                    for (idx, slot) in &mut collected {
                        if slot.is_none()
                            && let Some(diags) = by_index.remove(idx)
                        {
                            let module = &package.modules[*idx];
                            *slot = Some(ModuleLint {
                                path: module.path.clone(),
                                file: module.file.clone(),
                                source: module.source.clone(),
                                diagnostics: diags,
                            });
                        }
                    }
                }

                let modules = collected
                    .into_iter()
                    .filter_map(|(_, entry)| entry)
                    .collect();
                Ok(Arc::new(PackageLints {
                    package,
                    config,
                    config_hash,
                    modules,
                    cache_hits,
                    recomputed,
                }))
            })
            .clone()
        })
    }

    /// Runs `nox-lint` for `uri`, falling back to AST-only lint when package loading fails
    ///
    /// # Errors
    /// Returns [`Cancelled`] if a newer edit superseded this snapshot
    pub fn lint_document(
        &self,
        uri: &str,
    ) -> Cancellable<Option<Result<DocumentLints, Vec<LoadError>>>> {
        self.check_cancelled()?;
        let Some(path) = uri::uri_to_path(uri) else {
            return Ok(None);
        };
        let load_path = project::find_package_directory(&path).unwrap_or_else(|| path.clone());
        let (config, loaded) = match self.load_effective_lint(&load_path) {
            Ok(res) => res,
            Err(err) => return Ok(Some(Err(Self::lint_config_load_error(err)))),
        };
        if !config.enable {
            return Ok(Some(Ok(DocumentLints {
                file: path.clone(),
                source: path,
                config,
                diagnostics: Arc::from([]),
            })));
        }

        if let Ok(pkg_lints) = self.lint_package(&load_path)?
            && let Some(found) = pkg_lints
                .modules
                .iter()
                .find(|module| module.source == path)
        {
            return Ok(Some(Ok(DocumentLints {
                file: found.file.clone(),
                source: found.source.clone(),
                config: pkg_lints.config.clone(),
                diagnostics: Arc::clone(&found.diagnostics),
            })));
        }

        let Some(syntax) = self.parse_document(uri)? else {
            return Ok(None);
        };
        let rel_path = lint_cache::relative_lint_path(&path, loaded.config_dir.as_deref());
        let diagnostics = if syntax.parsed.is_ok() {
            let cfg_hash = config.config_hash();
            self.inner
                .caches
                .ast_lints
                .lock()
                .get_or_lint(&syntax, &rel_path, &config, cfg_hash)
        } else {
            Arc::from([])
        };
        Ok(Some(Ok(DocumentLints {
            file: rel_path,
            source: path,
            config,
            diagnostics,
        })))
    }

    fn build_target_for(&self, package: &Package) -> BuildTarget {
        if buildconditions::imports_build_module(package) {
            self.inner
                .caches
                .host_target
                .get_or_init(|| buildtarget::detect_host_target(true))
                .clone()
        } else {
            buildtarget::create_unknown_target(true)
        }
    }

    fn non_workspace_deps(&self, package: &Package) -> Vec<(String, String, u64)> {
        if package.c_packages.len() <= 1 || package.single {
            return Vec::new();
        }
        let workspace_dirs: FxHashSet<String> = workspace::find_workspace(&package.directory)
            .and_then(|workspace| workspace::list_members(&workspace).ok())
            .into_iter()
            .flatten()
            .map(|member| workspace::make_absolute(&member.directory))
            .collect();

        let mut deps = Vec::new();
        for c_pkg in package.c_packages.iter().skip(1) {
            let abs_dir = workspace::make_absolute(&c_pkg.directory);
            if workspace_dirs.contains(&abs_dir) {
                continue;
            }
            let prefix = format!("{}/", c_pkg.name);
            let modules: Vec<_> = package
                .modules
                .iter()
                .filter(|m| {
                    m.path.starts_with(&prefix)
                        || depload::is_dependency_path(std::slice::from_ref(&c_pkg.name), &m.file)
                })
                .collect();
            if modules.is_empty()
                || modules
                    .iter()
                    .any(|m| self.document_by_path(&m.source).is_some())
            {
                continue;
            }
            deps.push((
                c_pkg.name.clone(),
                abs_dir,
                check_cache::compute_dep_content_hash(&modules),
            ));
        }
        deps
    }

    fn load_package_uncached(&self, load_path: &str) -> Result<Arc<Package>, Vec<LoadError>> {
        let should_reset = {
            let cache = self.inner.caches.project_parses.read();
            self.inner.caches.needs_project_reset(&cache)
        };
        if should_reset {
            let cache = self.inner.caches.project_parses.write();
            if self.inner.caches.needs_project_reset(&cache) {
                cache.clear();
                self.inner.caches.live_ids_by_pkg.lock().clear();
                self.inner.caches.parse_epoch.fetch_add(1, Ordering::AcqRel);
                self.inner.caches.programs.lock().clear();
            }
            drop(cache);
        }
        let cache = self.inner.caches.project_parses.read();
        let overlay = SnapshotOverlay(self);
        let parser = CancellableParser {
            analysis: self,
            cache: &cache,
        };
        let loaded = modules::load_cached(load_path, &overlay, &parser).map(Arc::new);
        drop(cache);
        if let Ok(package) = &loaded {
            let live: i32 = package
                .modules
                .iter()
                .map(|m| m.end_id() - m.first_id())
                .sum();
            self.inner
                .caches
                .live_ids_by_pkg
                .lock()
                .insert(load_path.to_owned(), live);
        }
        loaded
    }
}

fn clean_path_key(path: &str) -> Cow<'_, str> {
    if cfg!(windows) {
        let stripped = uri::strip_verbatim_drive(path);
        if stripped.contains('\\') {
            Cow::Owned(stripped.replace('\\', "/"))
        } else {
            Cow::Borrowed(stripped)
        }
    } else {
        Cow::Borrowed(path)
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::{AnalysisHost, Cancelled};
    use crate::uri;

    #[test]
    fn edits_bump_revision_and_cancel_prior_snapshots() {
        let mut host = AnalysisHost::new();
        host.open_document("file:///tmp/main.nra", 1, "function main() {}");
        let first = host.snapshot();
        assert!(!first.is_cancelled(), "fresh snapshot is active");
        assert_eq!(
            first.document("file:///tmp/main.nra").map(|d| d.version),
            Some(1),
            "version"
        );

        host.change_document("file:///tmp/main.nra", 2, "function main() { 1 }");
        assert!(first.is_cancelled(), "edit cancels prior snapshot");
        assert_eq!(
            first.run_cancellable(|| 42),
            Err(Cancelled),
            "cancelled computation"
        );

        let second = host.snapshot();
        assert!(!second.is_cancelled(), "new snapshot is active");
        assert_eq!(second.run_cancellable(|| 42), Ok(42), "active computation");
    }

    #[test]
    fn closing_document_removes_uri_and_path_index() {
        let mut host = AnalysisHost::new();
        host.open_document("file:///tmp/main.nra", 1, "const A = 1");
        assert!(
            host.snapshot().document_by_path("/tmp/main.nra").is_some(),
            "path indexed"
        );
        assert!(
            host.close_document("file:///tmp/main.nra"),
            "close returns true"
        );
        assert!(
            !host.close_document("file:///tmp/main.nra"),
            "second close returns false"
        );
        let snap = host.snapshot();
        assert!(
            snap.document("file:///tmp/main.nra").is_none(),
            "uri removed"
        );
        assert!(
            snap.document_by_path("/tmp/main.nra").is_none(),
            "path removed"
        );
    }

    #[test]
    fn parse_cache_reuses_arc_across_document_versions() {
        let mut host = AnalysisHost::new();
        let text = "export function add(a: int, b: int): int {\n  return a + b\n}\n";
        host.open_document("file:///tmp/add.nra", 1, text);
        let first = host
            .snapshot()
            .parse_document("file:///tmp/add.nra")
            .expect("ok")
            .expect("some");
        assert!(first.parsed.is_ok(), "parses cleanly");

        // Edit and revert back to the original content: Layer 1 cache hits same Arc<SyntaxParse>
        host.change_document("file:///tmp/add.nra", 2, "export function add() {}");
        drop(
            host.snapshot()
                .parse_document("file:///tmp/add.nra")
                .expect("ok")
                .expect("some"),
        );
        host.change_document("file:///tmp/add.nra", 3, text);
        let third = host
            .snapshot()
            .parse_document("file:///tmp/add.nra")
            .expect("ok")
            .expect("some");
        assert!(
            Arc::ptr_eq(&first, &third),
            "same content hash reuses cached SyntaxParse"
        );
    }

    #[test]
    fn package_load_uses_overlay_and_keeps_unchanged_module_ids() {
        let narra_src = uri::clean_windows_path(&std::env::var("NARRA_SRC").expect("NARRA_SRC"));
        let pkg_dir = format!("{narra_src}/testdata/lsp/nav_symbols");
        let main_path = format!("{pkg_dir}/src/main.nra");
        let text_path = format!("{pkg_dir}/src/text.nra");
        let main_uri = uri::path_to_uri(&main_path);

        let mut host = AnalysisHost::new();
        let snap1 = host.snapshot();
        let pkg1 = snap1
            .load_package(&pkg_dir)
            .expect("not cancelled")
            .expect("package loads");
        let text_mod1 = pkg1
            .modules
            .iter()
            .find(|m| m.source == text_path)
            .expect("text.nra");
        let main_mod1 = pkg1
            .modules
            .iter()
            .find(|m| m.source == main_path)
            .expect("main.nra");

        // Open main.nra with modified body: text.nra keeps its first_id..end_id, main.nra gets new ids
        let modified_main = std::fs::read_to_string(&main_path)
            .expect("read")
            .replace("radius * radius", "radius + radius");
        host.open_document(main_uri, 1, modified_main);
        let snap2 = host.snapshot();
        let pkg2 = snap2
            .load_package(&pkg_dir)
            .expect("not cancelled")
            .expect("package loads");
        let text_mod2 = pkg2
            .modules
            .iter()
            .find(|m| m.source == text_path)
            .expect("text.nra");
        let main_mod2 = pkg2
            .modules
            .iter()
            .find(|m| m.source == main_path)
            .expect("main.nra");

        assert_eq!(
            text_mod1.first_id(),
            text_mod2.first_id(),
            "unchanged module keeps ids"
        );
        assert_eq!(
            text_mod1.end_id(),
            text_mod2.end_id(),
            "unchanged module keeps end_id"
        );
        assert_ne!(
            main_mod1.first_id(),
            main_mod2.first_id(),
            "edited module gets fresh ids"
        );

        // Cancelled snapshot returns Err(Cancelled)
        assert_eq!(
            snap1.load_package(&pkg_dir).err(),
            Some(Cancelled),
            "prior snapshot cancelled"
        );
    }

    #[test]
    fn declare_package_preserves_interface_hash_on_body_edit_and_cancels() {
        let narra_src = uri::clean_windows_path(&std::env::var("NARRA_SRC").expect("NARRA_SRC"));
        let pkg_dir = format!("{narra_src}/testdata/lsp/nav_symbols");
        let text_path = format!("{pkg_dir}/src/text.nra");
        let text_uri = uri::path_to_uri(&text_path);

        let mut host = AnalysisHost::new();
        let snap1 = host.snapshot();
        let decl1 = snap1
            .declare_package(&pkg_dir)
            .expect("not cancelled")
            .expect("declare ok");
        let hash1 = decl1.interface_hash("app/text").expect("app/text hash");

        // Body-only edit inside `helper` preserves interface hash
        let orig = std::fs::read_to_string(&text_path).expect("read");
        let body_edited = orig.replace("Str.length(text) + LIMIT", "Str.length(text) + 1");
        host.open_document(text_uri.clone(), 1, body_edited);
        let snap2 = host.snapshot();
        let decl2 = snap2
            .declare_package(&pkg_dir)
            .expect("not cancelled")
            .expect("declare ok");
        let hash2 = decl2.interface_hash("app/text").expect("app/text hash");
        assert_eq!(hash1, hash2, "body edit preserves interface hash");

        // Signature edit changes interface hash
        let sig_edited = orig.replace("export const LIMIT = 3", "export const LIMIT = 4");
        host.change_document(&text_uri, 2, sig_edited);
        let snap3 = host.snapshot();
        let decl3 = snap3
            .declare_package(&pkg_dir)
            .expect("not cancelled")
            .expect("declare ok");
        let hash3 = decl3.interface_hash("app/text").expect("app/text hash");
        assert_ne!(hash1, hash3, "signature edit changes interface hash");

        assert_eq!(
            snap1.declare_package(&pkg_dir).err(),
            Some(Cancelled),
            "prior snapshot cancelled"
        );
    }

    #[test]
    fn analysis_is_send_and_sync() {
        fn assert_send_sync<T: Send + Sync>() {}
        assert_send_sync::<super::Analysis>();
    }
}
