use std::any::Any;
use std::collections::VecDeque;
use std::panic::{RefUnwindSafe, UnwindSafe};
use std::sync::{Arc, OnceLock};
use std::{fmt, thread};

use nox_check::check::analysis::effects::{self, EffectState};
use nox_check::check::analysis::{consteval, sharedwrites};
use nox_check::check::body::{self, ModulesCheck};
use nox_check::check::buildconditions;
use nox_check::check::check::{self, CheckError, Checker};
use nox_check::collections::Set;
use nox_check::driver::buildtarget::BuildTarget;
use nox_lint::{LintConfig, LintDiagnostic};
use nox_project::depload;
use nox_project::modules::{Package, SourceModule};
use rustc_hash::{FxHashMap, FxHashSet};
use xxhash_rust::xxh3::Xxh3;

use crate::disk_cache::{
    self, DiskCache, DiskCheckCache, DiskCheckModule, DiskLintCache, DiskLintModule,
    DiskModuleCache, DiskPackageCache,
};
use crate::lint_cache::{self, CachedModuleLints, ModuleLint};

/// Whole-package type-checked state cached on snapshots and shared across identical builds
pub struct CheckedProgram {
    /// Loaded package ASTs and source modules
    pub package: Arc<Package>,
    /// Build target used during type checking
    pub target: BuildTarget,
    /// Completed type checker state
    pub checker: Checker,
    /// Effect analysis state computed for the package
    pub effects: EffectState,
    /// Whether `effects` finished without hitting earlier check errors
    pub effects_known: bool,
    /// Body index watermark where effect analysis stopped
    pub effects_end: usize,
    /// Lazily populated IDE navigation index erased to avoid a crate cycle with `nox-ide`
    pub ide_views: OnceLock<Arc<dyn Any + Send + Sync + UnwindSafe + RefUnwindSafe>>,
}

impl fmt::Debug for CheckedProgram {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CheckedProgram")
            .field("package", &self.package.name)
            .field("target", &self.target)
            .field("effects_known", &self.effects_known)
            .field("effects_end", &self.effects_end)
            .finish_non_exhaustive()
    }
}

/// Package check diagnostics and trace line from incremental or whole-package checking
#[derive(Debug, Clone)]
pub struct PackageCheck {
    /// Loaded package ASTs and source modules
    pub package: Arc<Package>,
    /// Diagnostics collected across the package
    pub errors: Vec<CheckError>,
    /// Single-line incremental cache trace summary
    pub trace: String,
}

#[derive(Debug, Clone)]
pub(crate) struct ModuleResult {
    module_path: String,
    cached_first_id: Option<i32>,
    content_hash: u64,
    pub(crate) interface_hash: u64,
    check_errors: Vec<CheckError>,
    unused_errors: Vec<CheckError>,
    shared_write_errors: Vec<CheckError>,
    unused_known: bool,
    effects_known: bool,
}

#[derive(Debug, Clone)]
struct PackageEntry {
    paths: Vec<String>,
    target: BuildTarget,
}

#[derive(Debug, Default)]
pub(crate) struct CheckCache {
    epoch: u64,
    packages: FxHashMap<String, PackageEntry>,
    results: FxHashMap<String, Arc<ModuleResult>>,
    valid: FxHashSet<String>,
    lints: FxHashMap<String, Arc<CachedModuleLints>>,
    lint_stats: FxHashMap<String, (u64, usize, usize)>,
}

#[derive(Clone, Copy)]
pub(crate) struct LintCheckInput<'a> {
    pub(crate) config: &'a LintConfig,
    pub(crate) config_hash: u64,
}

pub(crate) enum CheckPlan {
    Whole {
        precomputed_hashes: FxHashMap<String, u64>,
        skip_modules: FxHashSet<String>,
        cached_lints: FxHashMap<String, Arc<CachedModuleLints>>,
    },
    Changed {
        cached_results: Vec<Arc<ModuleResult>>,
        cached_lints: FxHashMap<String, Arc<CachedModuleLints>>,
        hydrated_lint_updates: Vec<(String, Arc<CachedModuleLints>)>,
    },
}

pub(crate) struct ComputedCheck {
    pub(crate) outcome: Arc<PackageCheck>,
    pub(crate) package_key: String,
    pub(crate) paths: Vec<String>,
    pub(crate) target: BuildTarget,
    pub(crate) results: Vec<Arc<ModuleResult>>,
    pub(crate) attributable: bool,
    pub(crate) was_whole: bool,
    pub(crate) whole_program: Option<Arc<CheckedProgram>>,
    pub(crate) lint_updates: Vec<(String, Arc<CachedModuleLints>)>,
    pub(crate) disk_lints: Option<DiskLintCache>,
    pub(crate) lint_stats: Option<(u64, usize, usize)>,
}

pub(crate) struct CollectedPackageLints {
    pub(crate) slots: Vec<(usize, Option<ModuleLint>)>,
    pub(crate) missing: Vec<(usize, u64)>,
    pub(crate) stats: (usize, usize),
}

pub(crate) struct ComputedPackageLints {
    pub(crate) updates: Vec<(String, Arc<CachedModuleLints>)>,
    pub(crate) disk_lints: Option<DiskLintCache>,
    pub(crate) stats: Option<(u64, usize, usize)>,
}

pub(crate) struct HydratedLintMap {
    pub(crate) cached: FxHashMap<String, Arc<CachedModuleLints>>,
    pub(crate) updates: Vec<(String, Arc<CachedModuleLints>)>,
}

impl CheckCache {
    #[expect(
        clippy::too_many_arguments,
        reason = "plans incremental check and lint hydration together"
    )]
    pub(crate) fn plan(
        &mut self,
        epoch: u64,
        full_check: bool,
        package: &Package,
        target: &BuildTarget,
        disk_cache: Option<&DiskCache>,
        non_workspace_deps: &[(String, String, u64)],
        lint_config_hash: Option<u64>,
    ) -> CheckPlan {
        if self.epoch != epoch {
            self.valid.clear();
            self.epoch = epoch;
        }
        let package_key = package_cache_key(package);
        if full_check {
            return CheckPlan::Whole {
                precomputed_hashes: FxHashMap::default(),
                skip_modules: FxHashSet::default(),
                cached_lints: self.cached_lints_for(&package_key, package, lint_config_hash),
            };
        }
        if self.can_reuse(&package_key, package, target) {
            let mut cached_results = Vec::with_capacity(package.modules.len());
            let mut all_present = true;
            for module in &package.modules {
                let key = make_result_key(&package_key, &module.path);
                let Some(result) = self.results.get(&key) else {
                    all_present = false;
                    break;
                };
                cached_results.push(Arc::clone(result));
            }
            if all_present {
                let cached_lints = self.cached_lints_for(&package_key, package, lint_config_hash);
                return CheckPlan::Changed {
                    cached_results,
                    cached_lints,
                    hydrated_lint_updates: Vec::new(),
                };
            }
        }
        if !self.packages.contains_key(&package_key)
            && let Some(disk) = disk_cache
        {
            if let Some(hydrated) = hydrate_from_disk_check(disk, &package_key, package, target) {
                let hydrated_lints =
                    hydrate_from_disk_lint(disk, &package_key, package, lint_config_hash);
                return CheckPlan::Changed {
                    cached_results: hydrated,
                    cached_lints: hydrated_lints.cached,
                    hydrated_lint_updates: hydrated_lints.updates,
                };
            }
            let cached_lints = self.cached_lints_for(&package_key, package, lint_config_hash);
            return plan_whole_with_disk_deps(disk, package, non_workspace_deps, cached_lints);
        }
        let cached_lints = self.cached_lints_for(&package_key, package, lint_config_hash);
        if let Some(disk) = disk_cache {
            return plan_whole_with_disk_deps(disk, package, non_workspace_deps, cached_lints);
        }
        CheckPlan::Whole {
            precomputed_hashes: FxHashMap::default(),
            skip_modules: FxHashSet::default(),
            cached_lints,
        }
    }

    pub(crate) fn commit(
        &mut self,
        epoch: u64,
        computed: &ComputedCheck,
        disk_cache: Option<&DiskCache>,
        non_workspace_deps: &[(String, String, u64)],
    ) {
        if self.epoch != epoch {
            self.valid.clear();
            self.epoch = epoch;
        }
        let prefix = format!("{}\n", computed.package_key);
        if computed.was_whole {
            self.results.retain(|key, _| !key.starts_with(&prefix));
            let active_paths: FxHashSet<&str> = computed
                .outcome
                .package
                .modules
                .iter()
                .map(|m| m.path.as_str())
                .collect();
            self.lints.retain(|key, _| {
                key.strip_prefix(&prefix)
                    .is_none_or(|path| active_paths.contains(path))
            });
        }
        for (module, result) in computed
            .outcome
            .package
            .modules
            .iter()
            .zip(&computed.results)
        {
            self.results.insert(
                make_result_key(&computed.package_key, &module.path),
                Arc::clone(result),
            );
        }
        for (module_path, entry) in &computed.lint_updates {
            self.lints.insert(
                make_result_key(&computed.package_key, module_path),
                Arc::clone(entry),
            );
        }
        if let Some(stats) = computed.lint_stats {
            self.lint_stats.insert(computed.package_key.clone(), stats);
        }
        self.packages.insert(
            computed.package_key.clone(),
            PackageEntry {
                paths: computed.paths.clone(),
                target: computed.target.clone(),
            },
        );
        if computed.attributable {
            self.valid.insert(computed.package_key.clone());
        } else {
            self.valid.remove(&computed.package_key);
        }

        if let Some(disk) = disk_cache {
            let key = check_disk_key(&computed.package_key);
            let lint_key = lint_cache::lint_disk_key(&computed.package_key);
            if computed.attributable {
                persist_check_to_disk(disk, computed);
                if let Some(disk_lints) = &computed.disk_lints {
                    drop(disk.store_lint(&lint_key, disk_lints));
                }
                if computed.was_whole {
                    persist_std_and_deps_to_disk(disk, computed, non_workspace_deps);
                }
            } else {
                disk.remove_check(&key);
                disk.remove_lint(&lint_key);
            }
        }
    }

    fn cached_lints_for(
        &self,
        package_key: &str,
        package: &Package,
        lint_config_hash: Option<u64>,
    ) -> FxHashMap<String, Arc<CachedModuleLints>> {
        let Some(cfg_hash) = lint_config_hash else {
            return FxHashMap::default();
        };
        let mut out = FxHashMap::default();
        for module in &package.modules {
            if !lint_cache::is_lintable_module(package, module) {
                continue;
            }
            let key = make_result_key(package_key, &module.path);
            if let Some(entry) = self.lints.get(&key)
                && entry.lint_config_hash == cfg_hash
                && entry.content_hash == module.content_hash()
            {
                out.insert(module.path.clone(), Arc::clone(entry));
            }
        }
        out
    }

    pub(crate) fn results_for_package(&self, package: &Package) -> Option<Vec<Arc<ModuleResult>>> {
        let package_key = package_cache_key(package);
        let mut out = Vec::with_capacity(package.modules.len());
        for module in &package.modules {
            out.push(Arc::clone(
                self.results
                    .get(&make_result_key(&package_key, &module.path))?,
            ));
        }
        Some(out)
    }

    pub(crate) fn collect_package_lints(
        &self,
        package: &Package,
        iface_hashes: &[u64],
        lint_config_hash: u64,
    ) -> CollectedPackageLints {
        let package_key = package_cache_key(package);
        let mut slots = Vec::new();
        let mut missing = Vec::new();
        let mut hits = 0_usize;
        for (index, module) in package.modules.iter().enumerate() {
            if !lint_cache::is_lintable_module(package, module) {
                continue;
            }
            let key = make_result_key(&package_key, &module.path);
            if let Some(entry) = self.lints.get(&key)
                && entry.content_hash == module.content_hash()
                && entry.interfaces_hash == iface_hashes[index]
                && entry.lint_config_hash == lint_config_hash
            {
                hits += 1;
                slots.push((
                    index,
                    Some(ModuleLint {
                        path: module.path.clone(),
                        file: module.file.clone(),
                        source: module.source.clone(),
                        diagnostics: Arc::clone(&entry.diagnostics),
                    }),
                ));
            } else {
                slots.push((index, None));
                missing.push((index, iface_hashes[index]));
            }
        }
        let stats = self
            .lint_stats
            .get(&package_key)
            .filter(|(cfg_hash, ..)| *cfg_hash == lint_config_hash)
            .map_or((hits, 0), |&(_, check_hits, check_recomputed)| {
                (check_hits, check_recomputed)
            });
        CollectedPackageLints {
            slots,
            missing,
            stats,
        }
    }

    pub(crate) fn store_module_lints(
        &mut self,
        package: &Package,
        entries: Vec<(usize, u64, Arc<[LintDiagnostic]>)>,
        lint_config_hash: u64,
        disk_cache: Option<&DiskCache>,
    ) {
        let package_key = package_cache_key(package);
        let hits = self
            .lint_stats
            .get(&package_key)
            .map_or(0, |&(_, prev_hits, _)| prev_hits);
        let recomputed = entries.len();
        for (index, interfaces_hash, diagnostics) in entries {
            let module = &package.modules[index];
            self.lints.insert(
                make_result_key(&package_key, &module.path),
                Arc::new(CachedModuleLints {
                    content_hash: module.content_hash(),
                    interfaces_hash,
                    lint_config_hash,
                    diagnostics,
                }),
            );
        }
        self.lint_stats
            .insert(package_key.clone(), (lint_config_hash, hits, recomputed));
        if let Some(disk) = disk_cache
            && self.valid.contains(&package_key)
            && let Some(disk_lints) =
                build_disk_lints_from_cache(&self.lints, &package_key, package, lint_config_hash)
        {
            drop(disk.store_lint(&lint_cache::lint_disk_key(&package_key), &disk_lints));
        }
    }

    fn can_reuse(&self, package_key: &str, package: &Package, target: &BuildTarget) -> bool {
        if !self.valid.contains(package_key) {
            return false;
        }
        let Some(entry) = self.packages.get(package_key) else {
            return false;
        };
        if &entry.target != target || entry.paths.len() != package.modules.len() {
            return false;
        }
        entry
            .paths
            .iter()
            .zip(&package.modules)
            .all(|(known, module)| known == &module.path)
    }
}

pub(crate) fn compute_target_hash(target: &BuildTarget) -> u64 {
    let mut hasher = Xxh3::new();
    for part in [
        target.os.as_str(),
        target.arch.as_str(),
        target.unsupported_host.as_str(),
        target.host_error.as_str(),
        target.libc.as_str(),
    ] {
        hasher.update(part.as_bytes());
        hasher.update(&[0]);
    }
    hasher.update(&[u8::from(target.debug)]);
    hasher.digest()
}

pub(crate) fn compute_dep_content_hash(modules: &[&SourceModule]) -> u64 {
    let mut hasher = Xxh3::new();
    for module in modules {
        hasher.update(module.path.as_bytes());
        hasher.update(&[0]);
        hasher.update(&module.content_hash().to_le_bytes());
    }
    hasher.digest()
}

fn check_disk_key(package_key: &str) -> String {
    format!("check:{package_key}")
}

fn dep_disk_key(dep_name: &str, dep_dir: &str) -> String {
    format!("dep:{dep_name}:{dep_dir}")
}

fn hydrate_from_disk_check(
    disk: &DiskCache,
    package_key: &str,
    package: &Package,
    target: &BuildTarget,
) -> Option<Vec<Arc<ModuleResult>>> {
    let cached = disk.load_check(&check_disk_key(package_key), compute_target_hash(target))?;
    if cached.modules.len() != package.modules.len() {
        return None;
    }
    if !cached
        .modules
        .iter()
        .zip(&package.modules)
        .all(|(entry, module)| entry.module_path == module.path)
    {
        return None;
    }
    Some(
        cached
            .modules
            .into_iter()
            .map(|entry| {
                Arc::new(ModuleResult {
                    module_path: entry.module_path,
                    cached_first_id: None,
                    content_hash: entry.content_hash,
                    interface_hash: entry.interface_hash,
                    check_errors: entry.check_errors,
                    unused_errors: entry.unused_errors,
                    shared_write_errors: entry.shared_write_errors,
                    unused_known: entry.unused_known,
                    effects_known: entry.effects_known,
                })
            })
            .collect(),
    )
}

fn exports_match(module: &SourceModule, cached_exports: &[String]) -> bool {
    module.exports.len() == cached_exports.len()
        && module
            .exports
            .iter()
            .zip(cached_exports)
            .all(|(a, b)| a.as_str() == b.as_str())
}

fn hydrate_from_disk_lint(
    disk: &DiskCache,
    package_key: &str,
    package: &Package,
    lint_config_hash: Option<u64>,
) -> HydratedLintMap {
    let Some(cfg_hash) = lint_config_hash else {
        return HydratedLintMap {
            cached: FxHashMap::default(),
            updates: Vec::new(),
        };
    };
    let Some(cached) = disk.load_lint(&lint_cache::lint_disk_key(package_key), cfg_hash) else {
        return HydratedLintMap {
            cached: FxHashMap::default(),
            updates: Vec::new(),
        };
    };
    let content_by_path: FxHashMap<&str, u64> = package
        .modules
        .iter()
        .map(|module| (module.path.as_str(), module.content_hash()))
        .collect();
    let mut map = FxHashMap::default();
    let mut updates = Vec::new();
    for entry in cached.modules {
        if content_by_path.get(entry.module_path.as_str()) != Some(&entry.content_hash) {
            continue;
        }
        let cached_entry = Arc::new(CachedModuleLints {
            content_hash: entry.content_hash,
            interfaces_hash: entry.interfaces_hash,
            lint_config_hash: cfg_hash,
            diagnostics: Arc::from(entry.diagnostics),
        });
        updates.push((entry.module_path.clone(), Arc::clone(&cached_entry)));
        map.insert(entry.module_path, cached_entry);
    }
    HydratedLintMap {
        cached: map,
        updates,
    }
}

fn build_disk_lints_from_cache(
    lints: &FxHashMap<String, Arc<CachedModuleLints>>,
    package_key: &str,
    package: &Package,
    lint_config_hash: u64,
) -> Option<DiskLintCache> {
    let mut modules = Vec::new();
    for module in &package.modules {
        if !lint_cache::is_lintable_module(package, module) {
            continue;
        }
        let key = make_result_key(package_key, &module.path);
        let entry = lints.get(&key)?;
        if entry.lint_config_hash != lint_config_hash || entry.content_hash != module.content_hash()
        {
            return None;
        }
        modules.push(DiskLintModule {
            module_path: module.path.clone(),
            content_hash: entry.content_hash,
            interfaces_hash: entry.interfaces_hash,
            diagnostics: entry.diagnostics.to_vec(),
        });
    }
    Some(DiskLintCache {
        config_hash: lint_config_hash,
        modules,
    })
}

fn collect_cached_module_skips(
    cached: &DiskPackageCache,
    package: &Package,
    prefix: &str,
    excluded: Option<&str>,
    mut on_hit: impl FnMut(String, u64),
) {
    let by_path: FxHashMap<&str, &DiskModuleCache> = cached
        .modules
        .iter()
        .map(|m| (m.module_path.as_str(), m))
        .collect();
    for module in &package.modules {
        if module.path.starts_with(prefix)
            && excluded != Some(module.path.as_str())
            && let Some(entry) = by_path.get(module.path.as_str())
            && entry.content_hash == module.content_hash()
            && exports_match(module, &entry.exports)
        {
            on_hit(module.path.clone(), entry.interface_hash);
        }
    }
}

fn collect_cached_std_skips(
    disk: &DiskCache,
    package: &Package,
    mut on_hit: impl FnMut(String, u64),
) {
    if let Some(std_cache) = disk.load_package("std", disk_cache::std_rev_hash()) {
        collect_cached_module_skips(&std_cache, package, "std/", Some("std/build"), &mut on_hit);
    }
}

fn plan_whole_with_disk_deps(
    disk: &DiskCache,
    package: &Package,
    non_workspace_deps: &[(String, String, u64)],
    cached_lints: FxHashMap<String, Arc<CachedModuleLints>>,
) -> CheckPlan {
    let mut precomputed_hashes = FxHashMap::default();
    let mut skip_modules = FxHashSet::default();

    collect_cached_std_skips(disk, package, |path, hash| {
        precomputed_hashes.insert(path.clone(), hash);
        skip_modules.insert(path);
    });

    for (dep_name, dep_dir, dep_hash) in non_workspace_deps {
        if let Some(dep_cache) = disk.load_package(&dep_disk_key(dep_name, dep_dir), *dep_hash) {
            let prefix = format!("{dep_name}/");
            collect_cached_module_skips(&dep_cache, package, &prefix, None, |path, hash| {
                precomputed_hashes.insert(path.clone(), hash);
                skip_modules.insert(path);
            });
        }
    }

    CheckPlan::Whole {
        precomputed_hashes,
        skip_modules,
        cached_lints,
    }
}

fn persist_check_to_disk(disk: &DiskCache, computed: &ComputedCheck) {
    let check_entry = DiskCheckCache {
        target_hash: compute_target_hash(&computed.target),
        modules: computed
            .results
            .iter()
            .map(|res| DiskCheckModule {
                module_path: res.module_path.clone(),
                content_hash: res.content_hash,
                interface_hash: res.interface_hash,
                check_errors: res.check_errors.clone(),
                unused_errors: res.unused_errors.clone(),
                shared_write_errors: res.shared_write_errors.clone(),
                unused_known: res.unused_known,
                effects_known: res.effects_known,
            })
            .collect(),
    };
    drop(disk.store_check(&check_disk_key(&computed.package_key), &check_entry));
}

fn persist_std_and_deps_to_disk(
    disk: &DiskCache,
    computed: &ComputedCheck,
    non_workspace_deps: &[(String, String, u64)],
) {
    let package = &computed.outcome.package;
    let mut std_by_path: FxHashMap<String, DiskModuleCache> = disk
        .load_package("std", disk_cache::std_rev_hash())
        .map_or_default(|existing| {
            existing
                .modules
                .into_iter()
                .map(|m| (m.module_path.clone(), m))
                .collect()
        });
    let mut std_updated = false;

    for (module, result) in package.modules.iter().zip(&computed.results) {
        if module.path.starts_with("std/")
            && module.path != "std/build"
            && result.check_errors.is_empty()
            && result.shared_write_errors.is_empty()
        {
            let entry = DiskModuleCache {
                module_path: module.path.clone(),
                content_hash: module.content_hash(),
                interface_hash: result.interface_hash,
                exports: module
                    .exports
                    .iter()
                    .map(|s| s.as_str().to_owned())
                    .collect(),
                sites: Vec::new(),
            };
            if std_by_path.get(&module.path) != Some(&entry) {
                std_by_path.insert(module.path.clone(), entry);
                std_updated = true;
            }
        }
    }
    if std_updated {
        let mut std_modules: Vec<DiskModuleCache> = std_by_path.into_values().collect();
        std_modules.sort_by(|left, right| left.module_path.cmp(&right.module_path));
        drop(disk.store_package(
            "std",
            &DiskPackageCache {
                package_name: "std".to_owned(),
                content_hash: disk_cache::std_rev_hash(),
                modules: std_modules,
            },
        ));
    }

    for (dep_name, dep_dir, dep_hash) in non_workspace_deps {
        let prefix = format!("{dep_name}/");
        let mut dep_clean = true;
        let mut dep_modules = Vec::new();
        for (module, result) in package.modules.iter().zip(&computed.results) {
            if module.path.starts_with(&prefix)
                || depload::is_dependency_path(std::slice::from_ref(dep_name), &module.file)
            {
                if !result.check_errors.is_empty() || !result.shared_write_errors.is_empty() {
                    dep_clean = false;
                    break;
                }
                dep_modules.push(DiskModuleCache {
                    module_path: module.path.clone(),
                    content_hash: module.content_hash(),
                    interface_hash: result.interface_hash,
                    exports: module
                        .exports
                        .iter()
                        .map(|s| s.as_str().to_owned())
                        .collect(),
                    sites: Vec::new(),
                });
            }
        }
        if dep_clean && !dep_modules.is_empty() {
            drop(disk.store_package(
                &dep_disk_key(dep_name, dep_dir),
                &DiskPackageCache {
                    package_name: dep_name.clone(),
                    content_hash: *dep_hash,
                    modules: dep_modules,
                },
            ));
        }
    }
}

pub(crate) fn package_cache_key(package: &Package) -> String {
    if package.single {
        // Standalone files in the same directory share package.directory and must not collide
        let source = package
            .modules
            .iter()
            .rfind(|module| !module.path.starts_with("std/"))
            .map_or(package.name.as_str(), |module| module.source.as_str());
        format!("{}\0single:{source}", package.directory)
    } else {
        package.directory.clone()
    }
}

pub(crate) fn same_package_modules(left: &Package, right: &Package) -> bool {
    if left.single != right.single || left.modules.len() != right.modules.len() {
        return false;
    }
    left.modules
        .iter()
        .zip(&right.modules)
        .all(|(a, b)| a.path == b.path && a.first_id() == b.first_id() && a.end_id() == b.end_id())
}

pub(crate) fn check_program_state(
    package: Arc<Package>,
    target: BuildTarget,
    disk_cache: Option<&DiskCache>,
    interrupt: &(impl Fn() + Sync),
) -> CheckedProgram {
    let mut skip_modules = Set::default();
    if let Some(disk) = disk_cache {
        collect_cached_std_skips(disk, &package, |path, _| {
            skip_modules.insert(path.into());
        });
    }
    let ModulesCheck { mut checker, .. } =
        body::check_modules(&package, &skip_modules, &target, interrupt);
    let check_count = checker.errors.len();
    let effects_known = check_count == 0;
    let effects = if effects_known {
        let state = effects::check_effects(&mut checker, interrupt);
        consteval::check_constants(&mut checker, &state);
        state
    } else {
        EffectState::default()
    };
    let effects_end = checker.errors.len();
    sharedwrites::report_shared_writes(&mut checker);
    CheckedProgram {
        package,
        target,
        checker,
        effects,
        effects_known,
        effects_end,
        ide_views: OnceLock::new(),
    }
}

pub(crate) fn compute_package_check(
    plan: CheckPlan,
    package: Arc<Package>,
    target: BuildTarget,
    lint: Option<LintCheckInput<'_>>,
    is_cancelled: &(impl Fn() -> bool + Sync),
    interrupt: &(impl Fn() + Sync),
) -> ComputedCheck {
    let package_key = package_cache_key(&package);
    let (precomputed_hashes, skip_modules, cached_lints) = match plan {
        CheckPlan::Changed {
            cached_results,
            cached_lints,
            hydrated_lint_updates,
        } => {
            let extra = Vec::new();
            match try_check_changed(
                &package_key,
                &package,
                &target,
                &cached_results,
                &extra,
                lint,
                &cached_lints,
                &hydrated_lint_updates,
                is_cancelled,
                interrupt,
            ) {
                Ok(computed) => return computed,
                Err(missing) if !missing.is_empty() => {
                    if let Ok(computed) = try_check_changed(
                        &package_key,
                        &package,
                        &target,
                        &cached_results,
                        &missing,
                        lint,
                        &cached_lints,
                        &hydrated_lint_updates,
                        is_cancelled,
                        interrupt,
                    ) {
                        return computed;
                    }
                }
                Err(_) => {}
            }
            (FxHashMap::default(), FxHashSet::default(), cached_lints)
        }
        CheckPlan::Whole {
            precomputed_hashes,
            skip_modules,
            cached_lints,
        } => (precomputed_hashes, skip_modules, cached_lints),
    };
    compute_whole_check(
        package_key,
        package,
        target,
        &precomputed_hashes,
        &skip_modules,
        lint,
        &cached_lints,
        is_cancelled,
        interrupt,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "computes incremental lints alongside check results without cloning Checker"
)]
fn compute_lints_for_modules(
    package: &Package,
    results: &[Arc<ModuleResult>],
    checker: &Checker,
    effects: &EffectState,
    lint: Option<LintCheckInput<'_>>,
    cached_lints: &FxHashMap<String, Arc<CachedModuleLints>>,
    only_dirty: Option<&FxHashSet<&str>>,
    attributable: bool,
    is_cancelled: &(impl Fn() -> bool + Sync),
    interrupt: &(impl Fn() + Sync),
) -> ComputedPackageLints {
    let Some(lint_in) = lint else {
        return ComputedPackageLints {
            updates: Vec::new(),
            disk_lints: None,
            stats: None,
        };
    };
    let iface_hashes =
        lint_cache::module_interfaces_hashes(package, results, lint_in.config.type_aware);
    let mut hits = 0_usize;
    let mut missing_indices = Vec::new();
    let mut missing_any = false;
    let mut entries_by_path: FxHashMap<&str, Arc<CachedModuleLints>> = FxHashMap::default();

    for (index, module) in package.modules.iter().enumerate() {
        if !lint_cache::is_lintable_module(package, module) {
            continue;
        }
        if let Some(cached) = cached_lints.get(&module.path)
            && cached.content_hash == module.content_hash()
            && cached.interfaces_hash == iface_hashes[index]
            && cached.lint_config_hash == lint_in.config_hash
        {
            hits += 1;
            entries_by_path.insert(module.path.as_str(), Arc::clone(cached));
        } else if only_dirty.is_none_or(|dirty| dirty.contains(module.path.as_str())) {
            missing_indices.push(index);
        } else {
            missing_any = true;
        }
    }

    let recomputed_diags = if missing_indices.is_empty() {
        Vec::new()
    } else {
        lint_cache::lint_modules_parallel(
            Some((checker, effects)),
            &package.modules,
            &missing_indices,
            lint_in.config,
            is_cancelled,
            interrupt,
        )
    };
    let recomputed = recomputed_diags.len();
    let mut updates = Vec::with_capacity(recomputed);
    for (pos, &index) in missing_indices.iter().enumerate() {
        let module = &package.modules[index];
        let entry = Arc::new(CachedModuleLints {
            content_hash: module.content_hash(),
            interfaces_hash: iface_hashes[index],
            lint_config_hash: lint_in.config_hash,
            diagnostics: Arc::clone(&recomputed_diags[pos]),
        });
        entries_by_path.insert(module.path.as_str(), Arc::clone(&entry));
        updates.push((module.path.clone(), entry));
    }

    let disk_lints = (attributable && !missing_any).then(|| {
        let mut modules = Vec::with_capacity(entries_by_path.len());
        for module in &package.modules {
            if let Some(entry) = entries_by_path.get(module.path.as_str()) {
                modules.push(DiskLintModule {
                    module_path: module.path.clone(),
                    content_hash: entry.content_hash,
                    interfaces_hash: entry.interfaces_hash,
                    diagnostics: entry.diagnostics.to_vec(),
                });
            }
        }
        DiskLintCache {
            config_hash: lint_in.config_hash,
            modules,
        }
    });
    ComputedPackageLints {
        updates,
        disk_lints,
        stats: Some((lint_in.config_hash, hits, recomputed)),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "computes whole-package check and lint caches together"
)]
fn compute_whole_check(
    package_key: String,
    package: Arc<Package>,
    target: BuildTarget,
    precomputed_hashes: &FxHashMap<String, u64>,
    skip_modules: &FxHashSet<String>,
    lint: Option<LintCheckInput<'_>>,
    cached_lints: &FxHashMap<String, Arc<CachedModuleLints>>,
    is_cancelled: &(impl Fn() -> bool + Sync),
    interrupt: &(impl Fn() + Sync),
) -> ComputedCheck {
    let missing_hash_indices: Vec<usize> = package
        .modules
        .iter()
        .enumerate()
        .filter(|(_, module)| !precomputed_hashes.contains_key(module.path.as_str()))
        .map(|(index, _)| index)
        .collect();
    let computed_hashes = compute_interface_hashes(
        &package.modules,
        &missing_hash_indices,
        &target,
        is_cancelled,
        interrupt,
    );
    let mut hash_by_idx = FxHashMap::default();
    for (pos, &index) in missing_hash_indices.iter().enumerate() {
        hash_by_idx.insert(index, computed_hashes[pos]);
    }

    let mut skipped = Set::default();
    for path in skip_modules {
        skipped.insert(path.as_str().into());
    }
    let ModulesCheck {
        mut checker,
        unused_start,
        queued_errors,
    } = body::check_modules(&package, &skipped, &target, interrupt);
    let unused_ran = unused_start == 0;
    let check_count = checker.errors.len();
    let effects_ran = check_count == 0;
    let effects = if effects_ran {
        let state = effects::check_effects(&mut checker, interrupt);
        consteval::check_constants(&mut checker, &state);
        state
    } else {
        EffectState::default()
    };
    let effects_end = checker.errors.len();
    sharedwrites::report_shared_writes(&mut checker);

    let errors = checker.errors.clone();
    let module_files: FxHashSet<&str> = package
        .modules
        .iter()
        .map(|module| module.file.as_str())
        .collect();
    // An error outside any module file or an effect/const error stops per-module reuse
    let attributable = queued_errors == 0
        && effects_end == check_count
        && errors
            .iter()
            .all(|error| module_files.contains(error.file.as_str()));

    let mut check_by_file = bucket_errors(&errors, 0, unused_start);
    let mut unused_by_file = bucket_errors(&errors, unused_start, check_count);
    let mut shared_by_file = bucket_errors(&errors, effects_end, errors.len());

    let mut paths = Vec::with_capacity(package.modules.len());
    let mut results = Vec::with_capacity(package.modules.len());
    for (index, module) in package.modules.iter().enumerate() {
        paths.push(module.path.clone());
        let interface_hash = precomputed_hashes
            .get(module.path.as_str())
            .copied()
            .unwrap_or_else(|| hash_by_idx[&index]);
        let was_skipped = skip_modules.contains(module.path.as_str());
        results.push(Arc::new(ModuleResult {
            module_path: module.path.clone(),
            cached_first_id: Some(module.first_id()),
            content_hash: module.content_hash(),
            interface_hash,
            check_errors: if was_skipped {
                Vec::new()
            } else {
                check_by_file
                    .remove(module.file.as_str())
                    .unwrap_or_default()
            },
            unused_errors: if was_skipped {
                Vec::new()
            } else {
                unused_by_file
                    .remove(module.file.as_str())
                    .unwrap_or_default()
            },
            shared_write_errors: if was_skipped {
                Vec::new()
            } else {
                shared_by_file
                    .remove(module.file.as_str())
                    .unwrap_or_default()
            },
            unused_known: was_skipped || unused_ran,
            effects_known: was_skipped || effects_ran,
        }));
    }

    let computed_lints = compute_lints_for_modules(
        &package,
        &results,
        &checker,
        &effects,
        lint,
        cached_lints,
        None,
        attributable,
        is_cancelled,
        interrupt,
    );
    let outcome = Arc::new(PackageCheck {
        package: Arc::clone(&package),
        errors,
        trace: "whole package".to_owned(),
    });
    let whole_program = skip_modules
        .iter()
        .all(|path| path.starts_with("std/"))
        .then(|| {
            Arc::new(CheckedProgram {
                package,
                target: target.clone(),
                checker,
                effects,
                effects_known: effects_ran,
                effects_end,
                ide_views: OnceLock::new(),
            })
        });

    ComputedCheck {
        outcome,
        package_key,
        paths,
        target,
        results,
        attributable,
        was_whole: true,
        whole_program,
        lint_updates: computed_lints.updates,
        disk_lints: computed_lints.disk_lints,
        lint_stats: computed_lints.stats,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "incremental check plus dirty-module lint reuse"
)]
fn try_check_changed(
    package_key: &str,
    package: &Arc<Package>,
    target: &BuildTarget,
    cached_results: &[Arc<ModuleResult>],
    extra: &[String],
    lint: Option<LintCheckInput<'_>>,
    cached_lints: &FxHashMap<String, Arc<CachedModuleLints>>,
    hydrated_lint_updates: &[(String, Arc<CachedModuleLints>)],
    is_cancelled: &(impl Fn() -> bool + Sync),
    interrupt: &(impl Fn() + Sync),
) -> Result<ComputedCheck, Vec<String>> {
    let mut dirty: FxHashSet<&str> = extra.iter().map(String::as_str).collect();
    let changed_indices: Vec<usize> = package
        .modules
        .iter()
        .enumerate()
        .filter_map(|(index, module)| {
            let changed = cached_results[index].cached_first_id.map_or_else(
                || cached_results[index].content_hash != module.content_hash(),
                |first_id| first_id != module.first_id(),
            );
            changed.then_some(index)
        })
        .collect();

    if changed_indices.is_empty() && dirty.is_empty() {
        let merged = merge_module_errors(cached_results, true);
        let paths = package.modules.iter().map(|m| m.path.clone()).collect();
        let next_results: Vec<Arc<ModuleResult>> = cached_results
            .iter()
            .zip(&package.modules)
            .map(|(cached, module)| {
                if cached.cached_first_id == Some(module.first_id()) {
                    Arc::clone(cached)
                } else {
                    let mut refreshed = (**cached).clone();
                    refreshed.cached_first_id = Some(module.first_id());
                    Arc::new(refreshed)
                }
            })
            .collect();
        let lint_stats = lint.map(|lint_in| {
            let iface_hashes = lint_cache::module_interfaces_hashes(
                package,
                &next_results,
                lint_in.config.type_aware,
            );
            let hits = package
                .modules
                .iter()
                .enumerate()
                .filter(|&(idx, module)| {
                    lint_cache::is_lintable_module(package, module)
                        && cached_lints.get(&module.path).is_some_and(|entry| {
                            entry.content_hash == module.content_hash()
                                && entry.interfaces_hash == iface_hashes[idx]
                                && entry.lint_config_hash == lint_in.config_hash
                        })
                })
                .count();
            (lint_in.config_hash, hits, 0)
        });
        return Ok(ComputedCheck {
            outcome: Arc::new(PackageCheck {
                package: Arc::clone(package),
                errors: merged,
                trace: "no module changed".to_owned(),
            }),
            package_key: package_key.to_owned(),
            paths,
            target: target.clone(),
            results: next_results,
            attributable: true,
            was_whole: false,
            whole_program: None,
            lint_updates: hydrated_lint_updates.to_vec(),
            disk_lints: None,
            lint_stats,
        });
    }

    let computed_hashes = compute_interface_hashes(
        &package.modules,
        &changed_indices,
        target,
        is_cancelled,
        interrupt,
    );
    let mut changed_hash_by_idx = FxHashMap::default();
    let mut reach = Vec::new();
    for (pos, &index) in changed_indices.iter().enumerate() {
        let module = &package.modules[index];
        let new_hash = computed_hashes[pos];
        changed_hash_by_idx.insert(index, new_hash);
        dirty.insert(module.path.as_str());
        if new_hash != cached_results[index].interface_hash {
            reach.push(module.path.as_str());
        }
    }
    add_importers(&mut dirty, package, &reach);

    let mut skipped = Set::default();
    let mut dirty_files = FxHashSet::default();
    let mut module_files = FxHashSet::default();
    let mut checked_names = Vec::new();
    for module in &package.modules {
        module_files.insert(module.file.as_str());
        if dirty.contains(module.path.as_str()) {
            dirty_files.insert(module.file.as_str());
            checked_names.push(module.file.as_str());
        } else {
            skipped.insert(module.path.as_str().into());
        }
    }

    let ModulesCheck {
        mut checker,
        unused_start,
        queued_errors,
    } = body::check_modules(package, &skipped, target, interrupt);
    if queued_errors > 0 {
        return Err(Vec::new());
    }

    let mut check_count = 0_usize;
    let mut unused_count = 0_usize;
    for (index, error) in checker.errors.iter().enumerate() {
        if !module_files.contains(error.file.as_str()) {
            return Err(Vec::new());
        }
        if dirty_files.contains(error.file.as_str()) {
            if index < unused_start {
                check_count += 1;
            } else {
                unused_count += 1;
            }
        }
    }
    for (index, module) in package.modules.iter().enumerate() {
        if !dirty.contains(module.path.as_str()) {
            check_count += cached_results[index].check_errors.len();
        }
    }

    let unused_runs = check_count == 0;
    if unused_runs {
        if unused_start != 0 {
            return Err(Vec::new());
        }
        let mut missing = Vec::new();
        for (index, module) in package.modules.iter().enumerate() {
            if !dirty.contains(module.path.as_str()) {
                if !cached_results[index].unused_known {
                    missing.push(module.path.clone());
                }
                unused_count += cached_results[index].unused_errors.len();
            }
        }
        if !missing.is_empty() {
            return Err(missing);
        }
    }

    let effects_run = unused_runs && unused_count == 0;
    let base_errors = checker.errors.clone();
    let effects = if effects_run {
        let missing: Vec<String> = package
            .modules
            .iter()
            .enumerate()
            .filter(|&(index, module)| {
                !dirty.contains(module.path.as_str()) && !cached_results[index].effects_known
            })
            .map(|(_, module)| module.path.clone())
            .collect();
        if !missing.is_empty() {
            return Err(missing);
        }
        let effects = effects::check_effects(&mut checker, interrupt);
        consteval::check_constants(&mut checker, &effects);
        if !checker.errors.is_empty() {
            return Err(Vec::new());
        }
        effects
    } else {
        EffectState::default()
    };

    let shared_start = checker.errors.len();
    sharedwrites::report_shared_writes(&mut checker);

    let mut check_by_file = bucket_errors(&base_errors, 0, unused_start);
    let mut unused_by_file = bucket_errors(&base_errors, unused_start, base_errors.len());
    let mut shared_by_file = bucket_errors(&checker.errors, shared_start, checker.errors.len());

    let mut next_results = Vec::with_capacity(package.modules.len());
    for (index, module) in package.modules.iter().enumerate() {
        if dirty.contains(module.path.as_str()) {
            let interface_hash = changed_hash_by_idx
                .get(&index)
                .copied()
                .unwrap_or(cached_results[index].interface_hash);
            next_results.push(Arc::new(ModuleResult {
                module_path: module.path.clone(),
                cached_first_id: Some(module.first_id()),
                content_hash: module.content_hash(),
                interface_hash,
                check_errors: check_by_file
                    .remove(module.file.as_str())
                    .unwrap_or_default(),
                unused_errors: unused_by_file
                    .remove(module.file.as_str())
                    .unwrap_or_default(),
                shared_write_errors: shared_by_file
                    .remove(module.file.as_str())
                    .unwrap_or_default(),
                unused_known: unused_runs,
                effects_known: effects_run,
            }));
        } else {
            let cached = &cached_results[index];
            if cached.cached_first_id == Some(module.first_id()) {
                next_results.push(Arc::clone(cached));
            } else {
                let mut refreshed = (**cached).clone();
                refreshed.cached_first_id = Some(module.first_id());
                next_results.push(Arc::new(refreshed));
            }
        }
    }

    let computed_lints = compute_lints_for_modules(
        package,
        &next_results,
        &checker,
        &effects,
        lint,
        cached_lints,
        Some(&dirty),
        true,
        is_cancelled,
        interrupt,
    );
    let trace = if checked_names.is_empty() {
        "no module changed".to_owned()
    } else {
        format!("modules {}", checked_names.join(" "))
    };
    let merged = merge_module_errors(&next_results, unused_runs);
    let paths = package.modules.iter().map(|m| m.path.clone()).collect();
    Ok(ComputedCheck {
        outcome: Arc::new(PackageCheck {
            package: Arc::clone(package),
            errors: merged,
            trace,
        }),
        package_key: package_key.to_owned(),
        paths,
        target: target.clone(),
        results: next_results,
        attributable: true,
        was_whole: false,
        whole_program: None,
        lint_updates: computed_lints.updates,
        disk_lints: computed_lints.disk_lints,
        lint_stats: computed_lints.stats,
    })
}

fn add_importers<'a>(dirty: &mut FxHashSet<&'a str>, package: &'a Package, reach: &[&'a str]) {
    if reach.is_empty() {
        return;
    }
    let mut importers: FxHashMap<&str, Vec<&str>> = FxHashMap::default();
    for module in &package.modules {
        for import_decl in module.imports.iter() {
            importers
                .entry(import_decl.path.as_str())
                .or_default()
                .push(module.path.as_str());
        }
    }
    let mut reached: FxHashSet<&str> = FxHashSet::default();
    let mut queue: VecDeque<&str> = reach.iter().copied().collect();
    while let Some(target) = queue.pop_front() {
        let Some(direct) = importers.get(target) else {
            continue;
        };
        for &importer in direct {
            if reached.insert(importer) {
                dirty.insert(importer);
                queue.push_back(importer);
            }
        }
    }
}

fn merge_module_errors(results: &[Arc<ModuleResult>], include_unused: bool) -> Vec<CheckError> {
    let mut merged = Vec::new();
    for result in results {
        merged.extend(result.check_errors.iter().cloned());
    }
    if include_unused {
        for result in results {
            merged.extend(result.unused_errors.iter().cloned());
        }
    }
    for result in results {
        merged.extend(result.shared_write_errors.iter().cloned());
    }
    merged
}

fn bucket_errors<'a>(
    errors: &'a [CheckError],
    start: usize,
    end: usize,
) -> FxHashMap<&'a str, Vec<CheckError>> {
    let mut by_file: FxHashMap<&'a str, Vec<CheckError>> = FxHashMap::default();
    for error in &errors[start..end] {
        by_file
            .entry(error.file.as_str())
            .or_default()
            .push(error.clone());
    }
    by_file
}

fn make_result_key(package_key: &str, module_path: &str) -> String {
    format!("{package_key}\n{module_path}")
}

pub(crate) fn parallel_workers(item_count: usize) -> usize {
    thread::available_parallelism()
        .map_or(1, std::num::NonZeroUsize::get)
        .min(item_count)
}

fn compute_interface_hashes(
    modules: &[SourceModule],
    indices: &[usize],
    target: &BuildTarget,
    is_cancelled: &(impl Fn() -> bool + Sync),
    interrupt: &(impl Fn() + Sync),
) -> Vec<u64> {
    let workers = parallel_workers(indices.len());
    if workers < 2 {
        return indices
            .iter()
            .map(|&index| {
                interrupt();
                module_hash(&modules[index], target)
            })
            .collect();
    }

    let mut hashes = vec![0_u64; indices.len()];
    let chunk_len = indices.len().div_ceil(workers);
    // Scoped worker threads return cleanly without unwinding so caller interrupt() raises Cancelled
    thread::scope(|scope| {
        for (hash_chunk, idx_chunk) in hashes.chunks_mut(chunk_len).zip(indices.chunks(chunk_len)) {
            scope.spawn(move || {
                for (slot, &index) in hash_chunk.iter_mut().zip(idx_chunk) {
                    if is_cancelled() {
                        return;
                    }
                    *slot = module_hash(&modules[index], target);
                }
            });
        }
    });
    interrupt();
    hashes
}

fn module_hash(module: &SourceModule, target: &BuildTarget) -> u64 {
    if module.path == "std/build" && !target.os.is_empty() {
        let filtered = buildconditions::apply_build_target(module, target);
        check::module_interface_hash(&filtered)
    } else {
        check::module_interface_hash(module)
    }
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::sync::Arc;
    use std::time::{SystemTime, UNIX_EPOCH};

    use nox_check::check::check::CheckError;

    use crate::{AnalysisHost, Cancelled, DbConfig, uri};

    struct TempDir {
        path: PathBuf,
    }

    impl TempDir {
        fn new(label: &str) -> Self {
            let stamp = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .expect("system clock after epoch")
                .as_nanos();
            let path = std::env::temp_dir()
                .join(format!("nox-db-m4-{label}-{}-{stamp}", std::process::id()));
            fs::create_dir_all(&path).expect("create temp workspace");
            Self { path }
        }

        fn write(&self, rel: &str, content: &str) -> String {
            let full = self.path.join(rel);
            if let Some(parent) = full.parent() {
                fs::create_dir_all(parent).expect("create parent dir");
            }
            fs::write(&full, content).expect("write fixture file");
            full.to_string_lossy().into_owned()
        }

        fn dir(&self) -> String {
            self.path.to_string_lossy().into_owned()
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            drop(fs::remove_dir_all(&self.path));
        }
    }

    fn copy_dir_fixtures(src: &Path, dst: &Path) {
        for entry in fs::read_dir(src).expect("read fixture dir") {
            let entry = entry.expect("dir entry");
            let from = entry.path();
            let to = dst.join(entry.file_name());
            if entry.file_type().expect("file type").is_dir() {
                fs::create_dir_all(&to).expect("create subdir");
                copy_dir_fixtures(&from, &to);
            } else if from
                .file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| !matches!(n, "session.txt" | "expected.txt"))
            {
                fs::copy(&from, &to).expect("copy fixture file");
            }
        }
    }

    fn summarize_errors(errors: &[CheckError]) -> Vec<(&str, &str, i32, i32, &str)> {
        errors
            .iter()
            .map(|e| {
                (
                    e.code.as_str(),
                    e.file.as_str(),
                    e.pos.line,
                    e.pos.column,
                    e.message.as_str(),
                )
            })
            .collect()
    }

    fn check_with_full_parity(
        host: &mut AnalysisHost,
        full_host: &mut AnalysisHost,
        dir: &str,
        updates: &[(&str, &str)],
    ) -> (String, Vec<CheckError>) {
        let incremental = host
            .snapshot()
            .check_package(dir)
            .expect("not cancelled")
            .expect("package loads");

        for (uri, content) in updates {
            let next_ver = full_host.document_version(uri).unwrap_or(0) + 1;
            if full_host.document(uri).is_some() {
                full_host.change_document(uri, next_ver, *content);
            } else {
                full_host.open_document(*uri, next_ver, *content);
            }
        }
        let full = full_host
            .snapshot()
            .check_package(dir)
            .expect("not cancelled")
            .expect("package loads");

        assert_eq!(full.trace, "whole package", "full check trace");
        assert_eq!(
            summarize_errors(&incremental.errors),
            summarize_errors(&full.errors),
            "incremental check matches full check (trace: {})",
            incremental.trace
        );
        (incremental.trace.clone(), incremental.errors.clone())
    }

    fn check_full_against_fixture(fixture_name: &str, steps: &[(&str, &str, &str)]) {
        let fixture = Path::new("/Users/mzwing/.gemini/antigravity/brain/42190c00-33ce-4458-a3f8-050ca98321e1/scratch/narra/testdata/lsp")
            .join(fixture_name);
        if !fixture.exists() {
            return;
        }
        let temp = TempDir::new(fixture_name);
        copy_dir_fixtures(&fixture, &temp.path);

        let mut host = AnalysisHost::new();
        let mut full_host = AnalysisHost::with_config(DbConfig {
            full_check: true,
            trace: false,
        });
        let dir = temp.dir();
        let initial = host
            .snapshot()
            .check_package(&dir)
            .expect("not cancelled")
            .expect("fixture loads");
        assert_eq!(initial.trace, "whole package");
        let full_initial = full_host
            .snapshot()
            .check_package(&dir)
            .expect("not cancelled")
            .expect("fixture loads");
        assert_eq!(
            summarize_errors(&initial.errors),
            summarize_errors(&full_initial.errors)
        );

        host.bump_revision();
        let unchanged = host
            .snapshot()
            .check_package(&dir)
            .expect("not cancelled")
            .expect("fixture loads");
        assert_eq!(unchanged.trace, "no module changed");

        let mut traces = Vec::new();
        for (idx, (rel, content, expected_trace)) in steps.iter().enumerate() {
            let file_path = temp.path.join(rel).to_string_lossy().into_owned();
            let uri = uri::path_to_uri(&file_path);
            let version = i32::try_from(idx + 1).expect("version");
            if host.document(&uri).is_some() {
                host.change_document(&uri, version, *content);
            } else {
                host.open_document(&uri, version, *content);
            }
            let (trace, _) =
                check_with_full_parity(&mut host, &mut full_host, &dir, &[(&uri, *content)]);
            traces.push((trace, *expected_trace));
        }
        for (got, expected) in traces {
            assert_eq!(got, expected, "trace mismatch in {fixture_name}");
        }
    }

    #[test]
    fn incremental_body_and_signature_match_full_checks_and_traces() {
        check_full_against_fixture(
            "incremental_body",
            &[
                (
                    "src/text.nra",
                    "export function double(value: int): int {\n  return value * \"2\"\n}\n",
                    "modules src/text.nra",
                ),
                (
                    "src/text.nra",
                    "// Doubles.\nexport function double(value: int): int {\n  return value * 2\n}\n",
                    "modules src/text.nra",
                ),
            ],
        );

        check_full_against_fixture(
            "incremental_signature",
            &[
                (
                    "src/text.nra",
                    "export function double(value: string): int {\n  return 2\n}\n",
                    "modules src/text.nra src/shout.nra src/main.nra",
                ),
                (
                    "src/text.nra",
                    "export function double(value: int): int {\n  return value * 2\n}\n",
                    "modules src/text.nra src/shout.nra src/main.nra",
                ),
                (
                    "src/text.nra",
                    "import * as Io from \"std/io\"\n\nexport function double(value: int): int {\n  Io.write(\"x\")\n  return value * 2\n}\n",
                    "whole package",
                ),
                (
                    "src/text.nra",
                    "export function double(value: int): int {\n  return value * 2\n}\n",
                    "whole package",
                ),
                (
                    "src/text.nra",
                    "export function double(value: int): int {\n  return value + value\n}\n",
                    "modules src/text.nra",
                ),
            ],
        );
    }

    #[test]
    fn incremental_requires_and_shared_writes_preserve_phase_order_and_invalidation() {
        check_full_against_fixture(
            "incremental_requires",
            &[
                (
                    "src/main.nra",
                    "import { share } from \"app/lib\"\n\nexport function run(arguments: Array<string>): int {\n  return share(0)\n}\n",
                    "modules src/main.nra",
                ),
                (
                    "src/main.nra",
                    "import * as Arrays from \"std/array\"\nimport { share } from \"app/lib\"\n\nexport function run(arguments: Array<string>): int {\n  const count = Arrays.length(arguments)\n  return share(count)\n}\n",
                    "whole package",
                ),
                (
                    "src/main.nra",
                    "import { share } from \"app/lib\"\n\nexport function run(arguments: Array<string>): int {\n  const count = 2\n  if (count != 0) {\n    return share(count)\n  }\n  return 0\n}\n",
                    "whole package",
                ),
            ],
        );

        let temp = TempDir::new("shared-writes");
        temp.write("narra.toml", "[package]\nname = \"app\"\n");
        let text_path = temp.write(
            "src/text.nra",
            "struct Pair {\n  first: int\n  second: int\n}\n\nexport function double(value: int): int {\n  let pair = Pair { first: value, second: 2 }\n  const saved = share(pair)\n  pair.first = 2\n  return saved.first * pair.second\n}\n\nexport function share<T>(value: T): T from value {\n  return value\n}\n",
        );
        let other_path = temp.write(
            "src/other.nra",
            "export function triple(value: int): int {\n  return value * 3\n}\n",
        );

        let mut host = AnalysisHost::new();
        let mut full_host = AnalysisHost::with_config(DbConfig {
            full_check: true,
            trace: false,
        });
        let dir = temp.dir();
        let (trace, errors) = check_with_full_parity(&mut host, &mut full_host, &dir, &[]);
        assert_eq!(trace, "whole package");
        assert!(errors.iter().any(|e| e.code == "E0978"), "expected E0978");

        let other_uri = uri::path_to_uri(&other_path);
        let other_v1 = "export function triple(value: int): int {\n  return value * 4\n}\n";
        host.open_document(&other_uri, 1, other_v1);
        let (trace, errors) =
            check_with_full_parity(&mut host, &mut full_host, &dir, &[(&other_uri, other_v1)]);
        assert_eq!(trace, "modules src/other.nra");
        assert!(errors.iter().any(|e| e.code == "E0978"));

        let text_uri = uri::path_to_uri(&text_path);
        let text_v1 = "struct Pair {\n  first: int\n  second: int\n}\n\nexport function double(value: int): int {\n  let pair = Pair { first: value, second: 2 }\n  const saved = share(pair)\n  pair.first = 2\n  return saved.first * pair.second\n}\n\nfunction helper(): int {\n  return 1\n}\n\nexport function share<T>(value: T): T from value {\n  return value\n}\n";
        host.open_document(&text_uri, 1, text_v1);
        let (trace, errors) =
            check_with_full_parity(&mut host, &mut full_host, &dir, &[(&text_uri, text_v1)]);
        assert_eq!(trace, "modules src/text.nra");
        let codes: Vec<&str> = errors.iter().map(|e| e.code.as_str()).collect();
        assert_eq!(
            codes,
            vec!["E0947", "E0978"],
            "unused precedes shared write"
        );
    }

    #[test]
    fn standalone_files_and_program_cache_reuse_and_cancel() {
        let temp = TempDir::new("standalone");
        let first_path = temp.write(
            "a.nra",
            "export function run(_arguments: Array<string>): int { return 1 }\n",
        );
        let second_path = temp.write(
            "b.nra",
            "export function run(_arguments: Array<string>): int { return \"x\" }\n",
        );
        let pkg_two = TempDir::new("pkg-two");
        pkg_two.write("narra.toml", "[package]\nname = \"two\"\n");
        pkg_two.write(
            "src/main.nra",
            "export function run(_arguments: Array<string>): int { return 2 }\n",
        );

        let mut host = AnalysisHost::new();
        let first = host
            .snapshot()
            .check_document_package(&uri::path_to_uri(&first_path))
            .expect("not cancelled")
            .expect("path valid")
            .expect("a loads");
        let second = host
            .snapshot()
            .check_document_package(&uri::path_to_uri(&second_path))
            .expect("not cancelled")
            .expect("path valid")
            .expect("b loads");
        assert_eq!(first.errors, Vec::new(), "a.nra check should succeed");
        assert_eq!(second.errors.len(), 1);
        assert_eq!(second.errors[0].code, "E0119");

        host.bump_revision();
        let again = host
            .snapshot()
            .check_document_package(&uri::path_to_uri(&first_path))
            .expect("not cancelled")
            .expect("path valid")
            .expect("a loads");
        assert_eq!(again.trace, "no module changed");

        host.bump_revision();
        let parallel = host
            .snapshot()
            .check_packages(&[&first_path, &pkg_two.dir()])
            .expect("not cancelled");
        assert_eq!(parallel.len(), 2);
        assert_eq!(parallel[0].as_ref().expect("ok").errors, Vec::new());
        assert_eq!(parallel[1].as_ref().expect("ok").errors, Vec::new());

        let prog1 = host
            .snapshot()
            .program_for_package(&first_path)
            .expect("not cancelled")
            .expect("program");
        let stale = host.snapshot();
        host.open_document(
            uri::path_to_uri(&second_path),
            1,
            "export function run(_arguments: Array<string>): int { return 9 }\n",
        );
        let prog2 = host
            .snapshot()
            .program_for_package(&first_path)
            .expect("not cancelled")
            .expect("program");
        assert!(
            Arc::ptr_eq(&prog1, &prog2),
            "unchanged program Arc reused across unrelated edit"
        );
        assert_eq!(
            stale
                .program_for_package(&first_path)
                .expect_err("superseded snapshot cancels"),
            Cancelled,
            "superseded snapshot cancels"
        );
    }

    #[test]
    fn parallel_interface_hashing_cancels_cleanly_across_multiple_modules() {
        let temp = TempDir::new("parallel-cancel");
        temp.write("narra.toml", "[package]\nname = \"par\"\n");
        let a_path = temp.write("src/a.nra", "export function f(): int { return 1 }\n");
        let b_path = temp.write("src/b.nra", "export function g(): int { return 2 }\n");
        let c_path = temp.write(
            "src/c.nra",
            "export function run(_args: Array<string>): int { return 0 }\n",
        );

        let mut host = AnalysisHost::new();
        let dir = temp.dir();
        let snap = host.snapshot();
        let pkg = snap.load_package(&dir).expect("ok").expect("pkg");
        let indices: Vec<usize> = (0..pkg.modules.len()).collect();
        let target = nox_check::driver::buildtarget::create_unknown_target(true);

        let cancelled_snap = host.snapshot();
        host.open_document(
            uri::path_to_uri(&a_path),
            1,
            "export function f(): int { return 10 }\n",
        );
        host.open_document(
            uri::path_to_uri(&b_path),
            1,
            "export function g(): int { return 20 }\n",
        );
        host.open_document(
            uri::path_to_uri(&c_path),
            1,
            "export function run(_args: Array<string>): int { return 1 }\n",
        );

        let outcome = cancelled_snap.run_cancellable(|| {
            super::compute_interface_hashes(
                &pkg.modules,
                &indices,
                &target,
                &|| cancelled_snap.is_cancelled(),
                &|| cancelled_snap.interrupt(),
            )
        });
        assert_eq!(
            outcome,
            Err(Cancelled),
            "multi-module cancellation returns Err(Cancelled)"
        );
        assert_eq!(
            cancelled_snap
                .check_package(&dir)
                .expect_err("superseded snapshot cancels check_package"),
            Cancelled
        );
    }

    #[test]
    fn disk_cache_persists_warm_restart_and_dependency_interfaces_and_recovers_from_corruption() {
        let workspace = TempDir::new("disk-warm-ws");
        let cache_dir = TempDir::new("disk-warm-cache");
        workspace.write("app/narra.toml", "[package]\nname = \"app\"\n");
        workspace.write(
            "app/src/util.nra",
            "export function double(v: int): int { return v * 2 }\n",
        );
        workspace.write(
            "app/src/main.nra",
            "import * as Str from \"std/string\"\nimport { double } from \"app/util\"\n\nexport function run(_args: Array<string>): int { return double(Str.length(\"hi\")) }\n",
        );
        let app_dir = workspace.path.join("app").to_string_lossy().into_owned();
        let disk = crate::DiskCache::at_dir(&cache_dir.path);

        let mut cold_host = AnalysisHost::new().with_disk_cache(Some(disk.clone()));
        let cold = cold_host
            .snapshot()
            .check_package(&app_dir)
            .expect("ok")
            .expect("loads");
        assert_eq!(cold.trace, "whole package");
        assert_eq!(cold.errors, Vec::new());

        let std_cached = disk
            .load_package("std", crate::disk_cache::std_rev_hash())
            .expect("std cached");
        assert!(
            std_cached
                .modules
                .iter()
                .any(|m| m.module_path == "std/ext/string")
        );

        let mut warm_host = AnalysisHost::new().with_disk_cache(Some(disk.clone()));
        let warm = warm_host
            .snapshot()
            .check_package(&app_dir)
            .expect("ok")
            .expect("loads");
        assert_eq!(warm.trace, "no module changed");
        assert_eq!(warm.errors, Vec::new());

        workspace.write("solo/narra.toml", "[package]\nname = \"solo\"\n");
        workspace.write(
            "solo/src/main.nra",
            "import * as Str from \"std/string\"\nexport function run(_args: Array<string>): int { return Str.length(\"ok\") }\n",
        );
        let solo_dir = workspace.path.join("solo").to_string_lossy().into_owned();
        let mut std_skip_host = AnalysisHost::new().with_disk_cache(Some(disk.clone()));
        let solo_check = std_skip_host
            .snapshot()
            .check_package(&solo_dir)
            .expect("ok")
            .expect("loads");
        assert_eq!(solo_check.trace, "whole package");
        let prog_a = std_skip_host
            .snapshot()
            .program_for_package(&solo_dir)
            .expect("ok")
            .expect("loads");
        let prog_b = std_skip_host
            .snapshot()
            .program_for_package(&solo_dir)
            .expect("ok")
            .expect("loads");
        assert!(
            Arc::ptr_eq(&prog_a, &prog_b),
            "whole_program is shared when only std/* bodies are skipped"
        );
        let mut direct_prog_host = AnalysisHost::new().with_disk_cache(Some(disk.clone()));
        let solo_prog = direct_prog_host
            .snapshot()
            .program_for_package(&solo_dir)
            .expect("ok")
            .expect("loads");
        assert!(
            !solo_prog.checker.bodies.iter().any(|b| {
                b.type_arguments.is_empty()
                    && b.module.starts_with("std/")
                    && b.module != "std/build"
            }),
            "direct program_for_package skips cached std/* bodies"
        );

        workspace.write(
            "app/src/main.nra",
            "import * as Str from \"std/string\"\nimport { double } from \"app/util\"\n\nexport function run(_args: Array<string>): int { return double(\"x\") }\n",
        );
        let mut edited_host = AnalysisHost::new().with_disk_cache(Some(disk.clone()));
        let edited = edited_host
            .snapshot()
            .check_package(&app_dir)
            .expect("ok")
            .expect("loads");
        assert_eq!(edited.trace, "modules src/main.nra");
        assert_eq!(edited.errors.len(), 1);
        assert_eq!(edited.errors[0].code, "E0119");

        for entry in fs::read_dir(&cache_dir.path).expect("read cache dir") {
            let entry = entry.expect("entry");
            if entry.path().extension().and_then(|s| s.to_str()) == Some("bin") {
                fs::write(entry.path(), b"corrupt-payload").expect("corrupt bin");
            }
        }
        workspace.write(
            "app/src/main.nra",
            "import * as Str from \"std/string\"\nimport { double } from \"app/util\"\n\nexport function run(_args: Array<string>): int { return double(Str.length(\"ok\")) }\n",
        );
        let mut recovered_host = AnalysisHost::new().with_disk_cache(Some(disk));
        let recovered = recovered_host
            .snapshot()
            .check_package(&app_dir)
            .expect("ok")
            .expect("loads");
        assert_eq!(recovered.trace, "whole package");
        assert_eq!(recovered.errors, Vec::new());
    }

    #[test]
    fn incremental_diamond_importers_and_multi_phase_errors_match_full_checks() {
        let temp = TempDir::new("diamond-phases");
        temp.write("narra.toml", "[package]\nname = \"app\"\n");
        let leaf_path = temp.write(
            "src/leaf.nra",
            "export function base(value: int): int {\n  return value + 1\n}\n",
        );
        temp.write(
            "src/left.nra",
            "import { base } from \"app/leaf\"\n\nexport function from_left(value: int): int {\n  return base(value)\n}\n",
        );
        temp.write(
            "src/right.nra",
            "import { base } from \"app/leaf\"\n\nexport function from_right(value: int): int {\n  return base(value)\n}\n",
        );
        temp.write(
            "src/top.nra",
            "import { from_left } from \"app/left\"\nimport { from_right } from \"app/right\"\n\nexport function combined(value: int): int {\n  return from_left(value) + from_right(value)\n}\n",
        );
        temp.write(
            "src/idle.nra",
            "struct Box {\n  item: int\n}\n\nfunction unused_idle(): int {\n  return 1\n}\n\nexport function alias_bug(value: int): int {\n  let box_val = Box { item: value }\n  const held = hold(box_val)\n  box_val.item = 2\n  return held.item\n}\n\nexport function hold<T>(value: T): T from value {\n  return value\n}\n",
        );

        let mut host = AnalysisHost::new();
        let mut full_host = AnalysisHost::with_config(DbConfig {
            full_check: true,
            trace: false,
        });
        let dir = temp.dir();
        let (trace, errors) = check_with_full_parity(&mut host, &mut full_host, &dir, &[]);
        assert_eq!(trace, "whole package");
        assert_eq!(
            errors.iter().map(|e| e.code.as_str()).collect::<Vec<_>>(),
            vec!["E0947", "E0978"]
        );

        // Changing leaf signature invalidates diamond dependents without touching idle.nra
        let leaf_uri = uri::path_to_uri(&leaf_path);
        let leaf_v1 = "export function base(value: string): int {\n  return 1\n}\n";
        host.open_document(&leaf_uri, 1, leaf_v1);
        let (trace, errors) =
            check_with_full_parity(&mut host, &mut full_host, &dir, &[(&leaf_uri, leaf_v1)]);
        assert_eq!(
            trace,
            "modules src/leaf.nra src/left.nra src/right.nra src/top.nra"
        );
        assert!(errors.iter().any(|e| e.file == "src/left.nra"));
        assert!(errors.iter().any(|e| e.file == "src/right.nra"));
        assert!(
            errors
                .iter()
                .any(|e| e.file == "src/idle.nra" && e.code == "E0978")
        );

        // Restoring valid signature with unused helper preserves multi-phase errors across dirty and skipped modules
        let leaf_v2 = "function unused_leaf(): int {\n  return 2\n}\n\nexport function base(value: int): int {\n  return value + 1\n}\n";
        host.change_document(&leaf_uri, 2, leaf_v2);
        let (trace, errors) =
            check_with_full_parity(&mut host, &mut full_host, &dir, &[(&leaf_uri, leaf_v2)]);
        assert_eq!(
            trace,
            "modules src/leaf.nra src/left.nra src/right.nra src/top.nra"
        );
        assert!(
            errors
                .iter()
                .any(|e| e.file == "src/leaf.nra" && e.code == "E0947")
        );
        assert!(
            errors
                .iter()
                .any(|e| e.file == "src/idle.nra" && e.code == "E0947")
        );
        assert!(
            errors
                .iter()
                .any(|e| e.file == "src/idle.nra" && e.code == "E0978")
        );
    }
}
