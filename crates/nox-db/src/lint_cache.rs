use std::collections::VecDeque;
use std::hint::{cold_path, unlikely};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::SystemTime;
use std::{fs, thread};

use nox_check::check::analysis::effects::EffectState;
use nox_check::check::check::Checker;
use nox_lint::{FixFilter, LintConfig, LintDiagnostic, LintPreset, LoadedLintConfig, Severity};
use nox_project::depload;
use nox_project::modules::{Package, ParsedSource, SourceModule};
use rustc_hash::FxHashMap;
use xxhash_rust::xxh3::Xxh3;

use crate::check_cache::{self, ModuleResult};
use crate::host::{DocumentSnapshot, SyntaxParse};

const MAX_AST_LINT_ENTRIES: usize = 512;

/// Dynamic LSP settings overriding project `nox.toml` / `narra-lint.toml` discovery
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct LintConfigOverride {
    /// Overrides whether linting runs
    pub enable: Option<bool>,
    /// Overrides the lint rule preset and its default unused-disable severity
    pub preset: Option<LintPreset>,
    /// Overrides which fix safety levels are exposed
    pub fix_kind: Option<FixFilter>,
    /// Overrides whether type-aware lint rules run
    pub type_aware: Option<bool>,
    /// Overrides severity for unused disable directives after applying `preset`
    pub report_unused_disable_directives: Option<Severity>,
}

impl LintConfigOverride {
    /// Returns a copy of `base` with any configured overrides applied
    #[must_use]
    pub fn apply_to(self, base: &LintConfig) -> LintConfig {
        let mut config = base.clone();
        if let Some(preset) = self.preset {
            config.preset = preset;
            config.report_unused_disable_directives = preset.default_unused_disable_severity();
        }
        if let Some(enable) = self.enable {
            config.enable = enable;
        }
        if let Some(fix_kind) = self.fix_kind {
            config.fix_kind = fix_kind;
        }
        if let Some(type_aware) = self.type_aware {
            config.type_aware = type_aware;
        }
        if let Some(unused) = self.report_unused_disable_directives {
            config.report_unused_disable_directives = unused;
        }
        config
    }
}

/// Cached lint diagnostics for one user module inside a package
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleLint {
    /// Package-relative module path
    pub path: String,
    /// Package-relative source file path
    pub file: String,
    /// Filesystem path of the source file
    pub source: String,
    /// Diagnostics emitted for this module
    pub diagnostics: Arc<[LintDiagnostic]>,
}

/// Package-wide lint result and resolved effective lint config
#[derive(Clone, Debug)]
pub struct PackageLints {
    /// Loaded package that was linted
    pub package: Arc<Package>,
    /// Effective lint config after LSP overrides
    pub config: LintConfig,
    /// Hash identifying `config` for cache invalidation
    pub config_hash: u64,
    /// Per-module lint diagnostics in package order
    pub modules: Vec<ModuleLint>,
    /// Number of modules satisfied from cache
    pub cache_hits: usize,
    /// Number of modules freshly linted
    pub recomputed: usize,
}

/// Single-document lint result with resolved effective lint config
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocumentLints {
    /// Source file path or URI identifier
    pub file: String,
    /// Document source text that was linted
    pub source: String,
    /// Effective lint config after LSP overrides
    pub config: LintConfig,
    /// Diagnostics emitted for this document
    pub diagnostics: Arc<[LintDiagnostic]>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct CachedModuleLints {
    pub(crate) content_hash: u64,
    pub(crate) interfaces_hash: u64,
    pub(crate) lint_config_hash: u64,
    pub(crate) diagnostics: Arc<[LintDiagnostic]>,
}

type FileStamp = (Option<SystemTime>, u64);

#[derive(Clone, Debug)]
struct WatchEntry {
    path: PathBuf,
    stamp: Option<FileStamp>,
    overlay_hash: Option<u64>,
}

#[derive(Clone, Debug)]
struct CachedConfigEntry {
    result: Result<Arc<LoadedLintConfig>, String>,
    watches: Vec<WatchEntry>,
}

#[derive(Debug, Default)]
pub(crate) struct LintConfigCache {
    by_start: FxHashMap<PathBuf, CachedConfigEntry>,
}

impl LintConfigCache {
    pub(crate) fn clear(&mut self) {
        self.by_start.clear();
    }

    pub(crate) fn get_or_load(
        &mut self,
        start_path: &Path,
        docs_by_path: &FxHashMap<String, DocumentSnapshot>,
    ) -> Result<Arc<LoadedLintConfig>, String> {
        let start_dir = if start_path.is_dir() {
            start_path.to_path_buf()
        } else {
            start_path
                .parent()
                .filter(|parent| !parent.as_os_str().is_empty())
                .map_or_else(|| PathBuf::from("."), Path::to_path_buf)
        };
        let abs_start = fs::canonicalize(&start_dir).unwrap_or(start_dir);
        let config_overlays = open_config_overlays(docs_by_path);

        if let Some(cached) = self.by_start.get(&abs_start)
            && watches_match(&cached.watches, &config_overlays)
        {
            return cached.result.clone();
        }

        let (result, watches) = discover_lint_config_watched(&abs_start, &config_overlays);
        let out = result.clone();
        self.by_start
            .insert(abs_start, CachedConfigEntry { result, watches });
        out
    }
}

#[derive(Debug, Default)]
pub(crate) struct AstLintCache {
    entries: FxHashMap<(u64, u64, String), Arc<[LintDiagnostic]>>,
    order: VecDeque<(u64, u64, String)>,
}

impl AstLintCache {
    pub(crate) fn get_or_lint(
        &mut self,
        syntax: &SyntaxParse,
        rel_path: &str,
        config: &LintConfig,
        config_hash: u64,
    ) -> Arc<[LintDiagnostic]> {
        let key = (syntax.hash, config_hash, rel_path.to_owned());
        if let Some(cached) = self.entries.get(&key) {
            return Arc::clone(cached);
        }
        cold_path();
        let diags: Arc<[LintDiagnostic]> = Arc::from(lint_syntax_parse(syntax, rel_path, config));
        if unlikely(self.entries.len() >= MAX_AST_LINT_ENTRIES)
            && let Some(oldest) = self.order.pop_front()
        {
            self.entries.remove(&oldest);
        }
        self.entries.insert(key.clone(), Arc::clone(&diags));
        self.order.push_back(key);
        diags
    }
}

fn open_config_overlays(
    docs_by_path: &FxHashMap<String, DocumentSnapshot>,
) -> FxHashMap<PathBuf, (u64, Arc<str>)> {
    let mut overlays = FxHashMap::default();
    for (path, doc) in docs_by_path {
        let file_name = Path::new(path)
            .file_name()
            .and_then(|name| name.to_str())
            .unwrap_or("");
        if matches!(
            file_name,
            "nox.toml" | ".nox.toml" | "narra-lint.toml" | ".narra-lint.toml" | "narra.toml"
        ) {
            let p = PathBuf::from(path);
            let canonical = fs::canonicalize(&p).unwrap_or(p);
            overlays.insert(canonical, (doc.hash, Arc::clone(&doc.text)));
        }
    }
    overlays
}

fn file_stamp(path: &Path) -> Option<FileStamp> {
    let meta = fs::metadata(path).ok()?;
    meta.is_file().then(|| (meta.modified().ok(), meta.len()))
}

fn watches_match(watches: &[WatchEntry], overlays: &FxHashMap<PathBuf, (u64, Arc<str>)>) -> bool {
    watches.iter().all(|watch| {
        let overlay_hash = overlays.get(&watch.path).map(|(hash, _)| *hash);
        if overlay_hash != watch.overlay_hash {
            return false;
        }
        if overlay_hash.is_some() {
            return true;
        }
        file_stamp(&watch.path) == watch.stamp
    })
}

fn manifest_has_workspace(text: &str) -> bool {
    text.lines().any(|line| {
        let no_comment = line.split('#').next().unwrap_or(line);
        no_comment.trim() == "[workspace]"
    })
}

enum ConfigSource {
    Overlay(Arc<str>),
    Disk,
}

fn record_watch(
    watches: &mut Vec<WatchEntry>,
    path: &Path,
    overlays: &FxHashMap<PathBuf, (u64, Arc<str>)>,
) -> Option<ConfigSource> {
    let overlay = overlays.get(path);
    let stamp = file_stamp(path);
    watches.push(WatchEntry {
        path: path.to_path_buf(),
        stamp,
        overlay_hash: overlay.map(|(h, _)| *h),
    });
    if let Some((_, text)) = overlay {
        return Some(ConfigSource::Overlay(Arc::clone(text)));
    }
    stamp.is_some().then_some(ConfigSource::Disk)
}

fn read_candidate_text(path: &Path, source: ConfigSource) -> Result<String, String> {
    match source {
        ConfigSource::Overlay(text) => Ok((*text).to_owned()),
        ConfigSource::Disk => {
            fs::read_to_string(path).map_err(|err| format!("{}: {err}", path.display()))
        }
    }
}

fn loaded_entry(config: LintConfig, dir: &Path, file: PathBuf) -> Arc<LoadedLintConfig> {
    Arc::new(LoadedLintConfig {
        config,
        config_dir: Some(dir.to_path_buf()),
        config_file: Some(file),
    })
}

fn discover_lint_config_watched(
    abs_start: &Path,
    overlays: &FxHashMap<PathBuf, (u64, Arc<str>)>,
) -> (Result<Arc<LoadedLintConfig>, String>, Vec<WatchEntry>) {
    let mut watches = Vec::new();
    let mut dir = Some(abs_start);

    while let Some(current) = dir {
        for name in ["nox.toml", ".nox.toml"] {
            let candidate = current.join(name);
            let Some(source) = record_watch(&mut watches, &candidate, overlays) else {
                continue;
            };
            let text = match read_candidate_text(&candidate, source) {
                Ok(text) => text,
                Err(err) => return (Err(err), watches),
            };
            match nox_lint::parse_nox_toml_lint(&text) {
                Ok(Some(config)) => {
                    return (Ok(loaded_entry(config, current, candidate)), watches);
                }
                Ok(None) => {}
                Err(err) => return (Err(err), watches),
            }
        }

        for name in ["narra-lint.toml", ".narra-lint.toml"] {
            let candidate = current.join(name);
            let Some(source) = record_watch(&mut watches, &candidate, overlays) else {
                continue;
            };
            let parsed = match source {
                ConfigSource::Disk => nox_lint::load_lint_config_file(&candidate),
                ConfigSource::Overlay(text) => nox_lint::parse_lint_config(&text),
            };
            return (
                parsed.map(|config| loaded_entry(config, current, candidate)),
                watches,
            );
        }

        let manifest = current.join("narra.toml");
        if let Some(source) = record_watch(&mut watches, &manifest, overlays) {
            let text = match read_candidate_text(&manifest, source) {
                Ok(text) => text,
                Err(err) => return (Err(err), watches),
            };
            match nox_lint::parse_narra_toml_lint(&text) {
                Ok(Some(config)) => {
                    return (Ok(loaded_entry(config, current, manifest)), watches);
                }
                Ok(None) if manifest_has_workspace(&text) => break,
                Ok(None) => {}
                Err(err) => return (Err(err), watches),
            }
        }
        dir = current.parent();
    }

    (
        Ok(Arc::new(LoadedLintConfig {
            config: LintConfig::default(),
            config_dir: None,
            config_file: None,
        })),
        watches,
    )
}

pub(crate) fn is_lintable_module(package: &Package, module: &SourceModule) -> bool {
    !module.path.starts_with("std/")
        && !depload::is_dependency_path(&package.dependency_names, &module.path)
}

pub(crate) fn lint_disk_key(package_key: &str) -> String {
    format!("lint:{package_key}")
}

/// Hashes every reachable imported module interface hash per package module
pub(crate) fn module_interfaces_hashes(
    package: &Package,
    results: &[Arc<ModuleResult>],
    type_aware: bool,
) -> Vec<u64> {
    if !type_aware {
        return vec![0_u64; package.modules.len()];
    }
    let idx_by_path: FxHashMap<&str, usize> = package
        .modules
        .iter()
        .enumerate()
        .map(|(index, module)| (module.path.as_str(), index))
        .collect();
    let module_count = package.modules.len();
    let mut hashes = Vec::with_capacity(module_count);
    let mut visited = vec![false; module_count];
    let mut queue = Vec::new();
    let mut reached = Vec::new();

    for start in 0..module_count {
        visited.fill(false);
        queue.clear();
        reached.clear();
        visited[start] = true;
        queue.push(start);

        let mut cursor = 0;
        while cursor < queue.len() {
            let current = queue[cursor];
            cursor += 1;
            reached.push(current);
            for import_decl in package.modules[current].imports.iter() {
                if let Some(&dep_idx) = idx_by_path.get(import_decl.path.as_str())
                    && !visited[dep_idx]
                {
                    visited[dep_idx] = true;
                    queue.push(dep_idx);
                }
            }
        }
        reached.sort_unstable();
        let mut iface_hasher = Xxh3::new();
        for &idx in &reached {
            iface_hasher.update(package.modules[idx].path.as_bytes());
            iface_hasher.update(&[0]);
            iface_hasher.update(&results[idx].interface_hash.to_le_bytes());
        }
        hashes.push(iface_hasher.digest());
    }
    hashes
}

pub(crate) fn lint_modules_parallel(
    checker: Option<(&Checker, &EffectState)>,
    modules: &[SourceModule],
    indices: &[usize],
    config: &LintConfig,
    is_cancelled: &(impl Fn() -> bool + Sync),
    interrupt: &(impl Fn() + Sync),
) -> Vec<Arc<[LintDiagnostic]>> {
    let lint_one = |index: usize| {
        let module = &modules[index];
        let diags = match checker {
            Some((chk, eff)) if config.type_aware => {
                nox_lint::lint_module(chk, eff, module, config)
            }
            _ if !config.enable
                || module.path.starts_with("std/")
                || config.is_ignored(&module.file) =>
            {
                Vec::new()
            }
            _ => nox_lint::lint_file(&module.parsed, &module.file, config),
        };
        Arc::from(diags)
    };

    let workers = check_cache::parallel_workers(indices.len());
    if workers < 2 {
        return indices
            .iter()
            .map(|&index| {
                interrupt();
                lint_one(index)
            })
            .collect();
    }

    let mut out: Vec<Arc<[LintDiagnostic]>> = Vec::with_capacity(indices.len());
    out.resize_with(indices.len(), || Arc::from([]));
    let chunk_len = indices.len().div_ceil(workers);
    thread::scope(|scope| {
        for (out_chunk, idx_chunk) in out.chunks_mut(chunk_len).zip(indices.chunks(chunk_len)) {
            scope.spawn(move || {
                for (slot, &index) in out_chunk.iter_mut().zip(idx_chunk) {
                    if is_cancelled() {
                        return;
                    }
                    *slot = lint_one(index);
                }
            });
        }
    });
    interrupt();
    out
}

pub(crate) fn lint_syntax_parse(
    syntax: &SyntaxParse,
    rel_path: &str,
    config: &LintConfig,
) -> Vec<LintDiagnostic> {
    let Ok(parsed) = &syntax.parsed else {
        return Vec::new();
    };
    let parsed_source = ParsedSource::new(
        Arc::clone(&syntax.text),
        syntax.hash,
        Arc::clone(&parsed.file),
        parsed.tokens.clone(),
        0,
        parsed.next_id,
    );
    nox_lint::lint_file(&parsed_source, rel_path, config)
}

pub(crate) fn relative_lint_path(path: &str, config_dir: Option<&Path>) -> String {
    let file_path = Path::new(path);
    if let Some(base) = config_dir
        && let Ok(rel) = file_path.strip_prefix(base)
    {
        return rel.to_string_lossy().replace('\\', "/");
    }
    if let Some(base) = config_dir
        && let Ok(abs_file) = fs::canonicalize(file_path)
        && let Ok(rel) = abs_file.strip_prefix(base)
    {
        return rel.to_string_lossy().replace('\\', "/");
    }
    file_path
        .file_name()
        .and_then(|name| name.to_str())
        .unwrap_or(path)
        .to_owned()
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;
    use std::sync::Arc;
    use std::time::{SystemTime, UNIX_EPOCH};

    use nox_lint::{FixFilter, LintPreset};

    use super::LintConfigOverride;
    use crate::disk_cache::DiskCache;
    use crate::host::AnalysisHost;
    use crate::{Cancelled, uri};

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(name: &str) -> Self {
            let stamp = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .expect("clock after epoch")
                .as_nanos();
            let dir = std::env::temp_dir()
                .join(format!("nox-db-lint-{name}-{}-{stamp}", std::process::id()));
            fs::create_dir_all(&dir).expect("create temp dir");
            Self(dir)
        }

        fn write(&self, rel: &str, text: &str) -> String {
            let full = self.0.join(rel);
            if let Some(parent) = full.parent() {
                fs::create_dir_all(parent).expect("create parent dir");
            }
            fs::write(&full, text).expect("write test file");
            full.to_string_lossy().into_owned()
        }

        fn dir_str(&self) -> String {
            self.0.to_string_lossy().into_owned()
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            drop(fs::remove_dir_all(&self.0));
        }
    }

    #[test]
    fn lint_cache_reuses_unchanged_modules_hydrates_disk_and_respects_config_updates() {
        let pkg = TempDir::new("pkg");
        let disk_dir = TempDir::new("disk");
        pkg.write("narra.toml", "[package]\nname = \"app\"\n");
        let cfg_path = pkg.write("narra-lint.toml", "preset = \"mzwing\"\n");
        pkg.write(
            "src/util.nra",
            "export function is_nan_check(x: f64): bool {\n  return x == x\n}\n",
        );
        let main_path = pkg.write(
            "src/main.nra",
            "import { is_nan_check } from \"app/util\"\nexport function run(_args: Array<string>): int {\n  const _nan = is_nan_check(1.0)\n  return 0\n}\n",
        );
        let main_uri = uri::path_to_uri(&main_path);
        let cfg_uri = uri::path_to_uri(&cfg_path);
        let pkg_dir = pkg.dir_str();

        let disk = DiskCache::at_dir(&disk_dir.0);
        let mut host = AnalysisHost::new().with_disk_cache(Some(disk.clone()));
        let snap1 = host.snapshot();
        let lint1 = snap1
            .lint_package(&pkg_dir)
            .expect("not cancelled")
            .expect("lint package");
        assert_eq!(lint1.recomputed, 2, "cold run lints both user modules");
        let util1 = lint1
            .modules
            .iter()
            .find(|m| m.path == "app/util")
            .expect("app/util present");
        let self_cmp1 = util1
            .diagnostics
            .iter()
            .find(|d| d.rule == "no-self-compare")
            .expect("no-self-compare runs on util");
        assert!(
            self_cmp1.hint.is_some(),
            "type-aware mode attaches Float.isNan hint: {self_cmp1:?}"
        );

        // Body edit to main.nra keeps util interface and reuses util's Arc<[LintDiagnostic]>
        host.open_document(
            &main_uri,
            1,
            "import { is_nan_check } from \"app/util\"\nexport function run(_args: Array<string>): int {\n  const _nan = is_nan_check(1.0)\n  const n = 2\n  if (1 == n) { return 1 }\n  return 0\n}\n",
        );
        let snap2 = host.snapshot();
        drop(
            snap2
                .check_package(&pkg_dir)
                .expect("not cancelled")
                .expect("check ok"),
        );
        let lint2 = snap2
            .lint_package(&pkg_dir)
            .expect("not cancelled")
            .expect("lint2 ok");
        assert_eq!(lint2.recomputed, 1, "only edited main.nra recomputed");
        assert_eq!(lint2.cache_hits, 1, "util hit lint cache");
        let util2 = lint2
            .modules
            .iter()
            .find(|m| m.path == "app/util")
            .expect("app/util present");
        assert!(
            Arc::ptr_eq(&util1.diagnostics, &util2.diagnostics),
            "unchanged module diagnostics share Arc across body edit"
        );
        let main2 = lint2
            .modules
            .iter()
            .find(|m| m.path == "app/main")
            .expect("app/main present");
        assert!(
            main2.diagnostics.iter().any(|d| d.rule == "yoda"),
            "body edit picks up yoda lint"
        );

        // Superseded snapshot returns Cancelled
        assert_eq!(
            snap1.lint_package(&pkg_dir).err(),
            Some(Cancelled),
            "older snapshot cancelled after open_document"
        );

        // Open overlay edit to narra-lint.toml overrides rules live
        host.open_document(
            &cfg_uri,
            1,
            "preset = \"mzwing\"\n[rules]\nyoda = \"off\"\n",
        );
        let lint3 = host
            .snapshot()
            .lint_package(&pkg_dir)
            .expect("not cancelled")
            .expect("lint3 ok");
        let main3 = lint3
            .modules
            .iter()
            .find(|m| m.path == "app/main")
            .expect("app/main present");
        assert!(
            !main3.diagnostics.iter().any(|d| d.rule == "yoda"),
            "open narra-lint.toml overlay disables yoda live"
        );
        assert!(
            host.close_document(&cfg_uri),
            "close config overlay restores disk config"
        );

        // Type-aware override disabled omits Float.isNan semantic hint
        host.set_lint_override(LintConfigOverride {
            type_aware: Some(false),
            fix_kind: Some(FixFilter::SafeFixOrSuggestion),
            ..LintConfigOverride::default()
        });
        let lint4 = host
            .snapshot()
            .lint_package(&pkg_dir)
            .expect("not cancelled")
            .expect("lint4 ok");
        let util4 = lint4
            .modules
            .iter()
            .find(|m| m.path == "app/util")
            .expect("app/util present");
        let self_cmp4 = util4
            .diagnostics
            .iter()
            .find(|d| d.rule == "no-self-compare")
            .expect("no-self-compare still runs in AST mode");
        assert_eq!(
            self_cmp4.hint, None,
            "type_aware=false skips type-aware Float.isNan hint"
        );

        // Disable lint override returns zero diagnostics quickly
        host.set_lint_override(LintConfigOverride {
            enable: Some(false),
            ..LintConfigOverride::default()
        });
        let lint5 = host
            .snapshot()
            .lint_package(&pkg_dir)
            .expect("not cancelled")
            .expect("lint5 ok");
        assert!(lint5.modules.is_empty(), "disabled lint returns empty");

        // Save edited main.nra to disk and reset overrides before simulating warm restart
        fs::write(
            &main_path,
            "import { is_nan_check } from \"app/util\"\nexport function run(_args: Array<string>): int {\n  const _nan = is_nan_check(1.0)\n  const n = 2\n  if (1 == n) { return 1 }\n  return 0\n}\n",
        )
        .expect("write main.nra");
        host.set_lint_override(LintConfigOverride::default());
        drop(
            host.snapshot()
                .lint_package(&pkg_dir)
                .expect("not cancelled")
                .expect("re-persist disk lints"),
        );

        // Fresh host with populated DiskCache warms both check & lint without recompute
        let mut warm_host = AnalysisHost::new().with_disk_cache(Some(disk));
        let warm_snap = warm_host.snapshot();
        let warm_check = warm_snap
            .check_package(&pkg_dir)
            .expect("not cancelled")
            .expect("warm check ok");
        assert_eq!(warm_check.trace, "no module changed", "warm check hydrated");
        let warm_lint = warm_snap
            .lint_package(&pkg_dir)
            .expect("not cancelled")
            .expect("warm lint ok");
        assert_eq!(
            warm_lint.recomputed, 0,
            "warm restart reuses persisted disk lints without re-linting"
        );

        // Package load failure falls back cleanly to AST-only lint_document
        let mut broken_host = AnalysisHost::new().with_disk_cache(None);
        let broken_util = pkg.0.join("src/util.nra");
        broken_host.open_document(
            uri::path_to_uri(&broken_util.to_string_lossy()),
            1,
            "export function broken( { }\n",
        );
        broken_host.open_document(
            &main_uri,
            1,
            "export function run(_args: Array<string>): int {\n  const n = 2\n  if (1 == n) { return 1 }\n  return 0\n}\n",
        );
        let doc_lint = broken_host
            .snapshot()
            .lint_document(&main_uri)
            .expect("not cancelled")
            .expect("document exists")
            .expect("fallback ast lint succeeds");
        assert!(
            doc_lint.diagnostics.iter().any(|d| d.rule == "yoda"),
            "AST fallback reports yoda when sibling file fails parse: {:?}",
            doc_lint.diagnostics
        );

        // On-disk narra-lint.toml update invalidates cached config automatically, and nox.toml takes precedence
        fs::write(&cfg_path, "preset = \"none\"\n").expect("update disk config");
        let after_disk_cfg = warm_host
            .snapshot()
            .lint_config_for_package(&pkg_dir)
            .expect("not cancelled")
            .expect("config parses");
        assert_eq!(
            after_disk_cfg.preset,
            LintPreset::None,
            "disk edit refreshes cached config"
        );

        // nox.toml with only [fmt] falls through to narra-lint.toml; adding [lint] overrides narra-lint.toml
        let nox_path = pkg.write("nox.toml", "[fmt]\npreset = \"mzwing\"\n");
        let nox_uri = uri::path_to_uri(&nox_path);
        let fmt_only_cfg = warm_host
            .snapshot()
            .lint_config_for_package(&pkg_dir)
            .expect("not cancelled")
            .expect("falls through to narra-lint.toml");
        assert_eq!(
            fmt_only_cfg.preset,
            LintPreset::None,
            "nox.toml without [lint] falls through to narra-lint.toml"
        );

        warm_host.open_document(
            &nox_uri,
            1,
            "[fmt]\npreset = \"mzwing\"\n\n[lint]\npreset = \"mzwing\"\n",
        );
        let overlay_nox_cfg = warm_host
            .snapshot()
            .lint_config_for_package(&pkg_dir)
            .expect("not cancelled")
            .expect("overlay nox.toml applies");
        assert_eq!(
            overlay_nox_cfg.preset,
            LintPreset::Mzwing,
            "open nox.toml overlay takes precedence over narra-lint.toml"
        );
        assert!(
            warm_host.close_document(&nox_uri),
            "closing nox.toml overlay restores disk config"
        );

        fs::write(
            &nox_path,
            "[lint]\npreset = \"recommended\"\n[lint.rules]\nyoda = \"off\"\n",
        )
        .expect("write nox.toml [lint]");
        let disk_nox_cfg = warm_host
            .snapshot()
            .lint_config_for_package(&pkg_dir)
            .expect("not cancelled")
            .expect("disk nox.toml applies");
        assert_eq!(disk_nox_cfg.preset, LintPreset::Recommended);
        assert_eq!(
            disk_nox_cfg.effective_severity("yoda", "src/main.nra"),
            nox_lint::Severity::Off,
            "disk nox.toml invalidates watch and applies [lint.rules]"
        );
    }
}
