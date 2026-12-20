//! The dependencies of one build on the no-fetch path: reads `narra.lock` and cached checkouts

use std::path::Path;
use std::sync::Arc;

use nox_syntax::ast::ImportDecl;
use rustc_hash::{FxHashMap, FxHashSet};
use smol_str::SmolStr;

use crate::lockfile::{self, LockEntry};
use crate::manifest::{self, CTable, Dependency, ExportEntry, LoadError, Manifest};
use crate::workspace::{self, Member, Workspace};
use crate::{depcache, depresolve, textops};

/// A workspace member or locked git dependency prepared for a build
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DependencyPackage {
    /// The package name, or `name@line` when the build has several lines of it
    pub name: String,
    /// Semantic version from the lockfile or member manifest
    pub version: String,
    /// The checkout of the version
    pub directory: String,
    /// The URL it was fetched from; empty for a member of the workspace
    pub git: String,
    /// Its `[dependencies]`, each by the name it has in this build
    pub declared: Vec<String>,
    /// Its `[exports]` table; empty when every module is exposed
    pub exports: Vec<ExportEntry>,
    /// Its `[c]` and `[c.os.*]` tables
    pub c_tables: Vec<CTable>,
    /// The checkout of its `[c]` `git` and `tag`; empty when the C files are in the package
    pub upstream: String,
}

/// Dependencies resolved for one build without fetching
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PreparedDependencies {
    /// Reachable workspace members and locked git dependencies
    pub packages: Vec<DependencyPackage>,
    /// The `[dependencies]` of the package being built, by their names in the build
    pub declared: Vec<String>,
}

fn create_dependency_error(code: &str, message: String) -> LoadError {
    LoadError::new(code, "", 0, 1, message)
}

fn build_line_names(entries: &[LockEntry]) -> FxHashMap<String, String> {
    // The key is `name@line`; the value is the name the line has in this build
    let mut counts: FxHashMap<&str, usize> = FxHashMap::default();
    for entry in entries {
        *counts.entry(entry.name.as_str()).or_insert(0) += 1;
    }
    let mut names = FxHashMap::default();
    for entry in entries {
        let key = depresolve::find_line_key(&entry.name, &entry.version);
        let value = if counts.get(entry.name.as_str()).copied().unwrap_or(0) > 1 {
            key.clone()
        } else {
            entry.name.clone()
        };
        names.insert(key, value);
    }
    names
}

fn find_build_name(line_names: &FxHashMap<String, String>, name: &str, version: &str) -> String {
    // An override leaves one line, so a requirement on any other line keeps the plain name
    line_names
        .get(&depresolve::find_line_key(name, version))
        .cloned()
        .unwrap_or_else(|| name.to_owned())
}

fn list_declared_names(line_names: &FxHashMap<String, String>, manifest: &Manifest) -> Vec<String> {
    manifest
        .dependencies
        .iter()
        .map(|dependency| {
            if dependency.workspace {
                dependency.name.clone()
            } else {
                find_build_name(line_names, &dependency.name, &dependency.version)
            }
        })
        .collect()
}

fn rename_export_keys(entries: &[ExportEntry], name: &str, build_name: &str) -> Vec<ExportEntry> {
    // The keys of a package on several lines name the line, as its importers' paths do
    entries
        .iter()
        .map(|entry| {
            let key = if entry.key == name {
                build_name.to_owned()
            } else if let Some(rest) = entry
                .key
                .strip_prefix(name)
                .and_then(|s| s.strip_prefix('/'))
            {
                format!("{build_name}/{rest}")
            } else {
                entry.key.clone()
            };
            ExportEntry {
                key,
                file: entry.file.clone(),
                line: entry.line,
            }
        })
        .collect()
}

fn resolved_line_import_path(
    import_decl: &ImportDecl,
    own_name: &str,
    declared: &[String],
) -> Option<SmolStr> {
    // An import of `http/...` goes to the line of http that this package requires, and a package on
    // one of several lines imports its own modules on its line
    let (segment, rest) = import_decl.path.find('/').map_or_else(
        || (import_decl.path.as_str(), ""),
        |pos| (&import_decl.path[..pos], &import_decl.path[pos..]),
    );
    let mut path = if own_name != segment && depresolve::find_package_name(own_name) == segment {
        SmolStr::from(format!("{own_name}{rest}"))
    } else {
        import_decl.path.clone()
    };
    for build_name in declared {
        if build_name != segment && depresolve::find_package_name(build_name) == segment {
            path = SmolStr::from(format!("{build_name}{rest}"));
        }
    }
    (path != import_decl.path).then_some(path)
}

/// Rewrites imports targeting a package on multiple compatibility lines to `name@line`
#[must_use]
pub fn rename_line_imports(
    imports: &Arc<[ImportDecl]>,
    own_name: &str,
    declared: &[String],
) -> Arc<[ImportDecl]> {
    let mut updated: Option<Vec<ImportDecl>> = None;
    for (index, import_decl) in imports.iter().enumerate() {
        if let Some(new_path) = resolved_line_import_path(import_decl, own_name, declared) {
            let vec = updated.get_or_insert_with(|| imports[..index].to_vec());
            let mut renamed = import_decl.clone();
            renamed.path = new_path;
            vec.push(renamed);
        } else if let Some(vec) = updated.as_mut() {
            vec.push(import_decl.clone());
        }
    }
    updated.map_or_else(|| Arc::clone(imports), Arc::from)
}

fn read_lock(lock_path: &str) -> Result<Vec<LockEntry>, LoadError> {
    if !Path::new(lock_path).exists() {
        return Ok(Vec::new());
    }
    let text = std::fs::read_to_string(lock_path).map_err(|error| {
        create_dependency_error(
            "E0458",
            format!(
                "cannot read or write {lock_path}: {}",
                textops::format_io_error(&error)
            ),
        )
    })?;
    lockfile::parse_lock(&text)
}

fn find_upstream_folder(entry: &LockEntry, manifest: &Manifest) -> Result<String, LoadError> {
    // The checkout of the C source of a package, taken from the cache the lock names
    let upstream = manifest::find_upstream(&manifest.c_tables);
    if upstream.git.is_empty() {
        return Ok(String::new());
    }
    if entry.c_git != upstream.git || entry.c_tag != upstream.tag {
        return Err(create_dependency_error(
            "E0461",
            format!(
                "narra.lock has no entry for the C source of {} {} (tag {} of {}); run narrac build to update it",
                entry.name, entry.version, upstream.tag, upstream.git
            ),
        ));
    }
    let folder = depcache::checkout_path(upstream.git, upstream.tag);
    if !Path::new(&folder).is_dir() {
        return Err(create_dependency_error(
            "E0460",
            format!(
                "the C source of {} {} (tag {} of {}) is not in the cache; run narrac build to fetch it",
                entry.name, entry.version, upstream.tag, upstream.git
            ),
        ));
    }
    let recorded = depcache::read_recorded(&folder)?;
    let _checked = depcache::check_tree(recorded, &entry.c_content)?;
    Ok(folder)
}

fn list_packages(entries: &[LockEntry]) -> Result<Vec<DependencyPackage>, LoadError> {
    let line_names = build_line_names(entries);
    let mut packages = Vec::with_capacity(entries.len());
    for entry in entries {
        let folder = depcache::checkout_path(&entry.git, &entry.tag);
        if !Path::new(&folder).is_dir() {
            return Err(create_dependency_error(
                "E0460",
                format!(
                    "{} {} is not in the cache; run narrac build to fetch it",
                    entry.name, entry.version
                ),
            ));
        }
        // The package is the checkout itself, or a member of the workspace the checkout holds
        let found = depresolve::find_checkout_package(&folder, &entry.name, &entry.version)?;
        let recorded = depcache::read_recorded(&folder)?;
        let _checked = depcache::check_tree(recorded, &entry.content)?;
        let mut declared = Vec::with_capacity(found.manifest.dependencies.len());
        for dependency in &found.manifest.dependencies {
            if !dependency.workspace {
                declared.push(find_build_name(
                    &line_names,
                    &dependency.name,
                    &dependency.version,
                ));
                continue;
            }
            // A sibling in the fetched workspace is required at the version its manifest has here
            let sibling_version =
                depresolve::read_sibling_version(&found.members, &dependency.name);
            declared.push(find_build_name(
                &line_names,
                &dependency.name,
                &sibling_version,
            ));
        }
        let upstream = find_upstream_folder(entry, &found.manifest)?;
        let build_name = find_build_name(&line_names, &entry.name, &entry.version);
        packages.push(DependencyPackage {
            name: build_name.clone(),
            version: entry.version.clone(),
            directory: found.directory,
            git: entry.git.clone(),
            declared,
            exports: rename_export_keys(&found.manifest.exports, &entry.name, &build_name),
            c_tables: found.manifest.c_tables,
            upstream,
        });
    }
    Ok(packages)
}

fn check_lock_covers(
    manifest: &Manifest,
    overrides: &[Dependency],
    locked: &[LockEntry],
) -> Result<(), LoadError> {
    for dependency in &manifest.dependencies {
        let wanted = overrides
            .iter()
            .rfind(|override_dep| override_dep.name == dependency.name)
            .unwrap_or(dependency);
        let covered = locked.iter().any(|entry| {
            entry.name == wanted.name
                && entry.git == wanted.git
                && manifest::find_compatibility_line(&entry.version)
                    == manifest::find_compatibility_line(&wanted.version)
                && !depcache::is_version_before(&entry.version, &wanted.version)
        });
        if !covered {
            return Err(create_dependency_error(
                "E0461",
                format!(
                    "narra.lock has no entry for {} {} from {}; run narrac build to update it",
                    wanted.name, wanted.version, wanted.git
                ),
            ));
        }
    }
    Ok(())
}

fn check_packages_locked(packages: &[DependencyPackage]) -> Result<(), LoadError> {
    let names: Vec<&str> = packages.iter().map(|pkg| pkg.name.as_str()).collect();
    for package in packages {
        for declared_name in &package.declared {
            if !names.contains(&declared_name.as_str()) {
                return Err(create_dependency_error(
                    "E0461",
                    format!(
                        "narra.lock has no entry for {declared_name}, which {} needs; run narrac build to update it",
                        package.name
                    ),
                ));
            }
        }
    }
    Ok(())
}

struct GitPackages {
    packages: Vec<DependencyPackage>,
    line_names: FxHashMap<String, String>,
}

fn prepare_git_packages(
    lock_path: &str,
    roots: &[Manifest],
    overrides: &[Dependency],
) -> Result<GitPackages, LoadError> {
    let has_requirements =
        !overrides.is_empty() || roots.iter().any(|root| !root.dependencies.is_empty());
    if !has_requirements {
        return Ok(GitPackages {
            packages: Vec::new(),
            line_names: FxHashMap::default(),
        });
    }
    let locked = read_lock(lock_path)?;
    // The language service reads the lock and the cache as they are
    for root in roots {
        check_lock_covers(root, overrides, &locked)?;
    }
    let listed = list_packages(&locked)?;
    check_packages_locked(&listed)?;
    Ok(GitPackages {
        packages: listed,
        line_names: build_line_names(&locked),
    })
}

fn find_member_index(members: &[Member], name: &str) -> Option<usize> {
    members.iter().position(|member| member.name == name)
}

fn keep_git_dependencies(manifest: &Manifest, overrides: &[Dependency]) -> Manifest {
    let mut kept = manifest.clone();
    kept.dependencies.retain(|dependency| !dependency.workspace);
    kept.overrides = overrides.to_vec();
    kept
}

fn check_members(
    workspace: &Workspace,
    members: &[Member],
    manifests: &[Manifest],
) -> Result<(), LoadError> {
    for (member, manifest) in members.iter().zip(manifests.iter()) {
        let is_root = member.directory == workspace.root;
        if !is_root && Path::new(&format!("{}/narra.lock", member.directory)).exists() {
            return Err(create_dependency_error(
                "E0485",
                format!(
                    "{}/narra.lock is inside the member {}; the workspace keeps one lock at {}/narra.lock",
                    member.directory, member.name, workspace.root
                ),
            ));
        }
        if !is_root && !manifest.overrides.is_empty() {
            return Err(create_dependency_error(
                "E0454",
                format!(
                    "[overrides] is allowed in the root manifest of a build only, not in the member {}",
                    member.name
                ),
            ));
        }
        for dependency in &manifest.dependencies {
            let found = find_member_index(members, &dependency.name);
            if dependency.workspace && found.is_none() {
                return Err(create_dependency_error(
                    "E0484",
                    format!(
                        "{} depends on {} with workspace = true, but the workspace has no member named {}",
                        member.name, dependency.name, dependency.name
                    ),
                ));
            }
            if !dependency.workspace && found.is_some() {
                return Err(create_dependency_error(
                    "E0450",
                    format!(
                        "package {} is a member of the workspace and is also required from {}",
                        dependency.name, dependency.git
                    ),
                ));
            }
        }
    }
    Ok(())
}

fn pick_reachable_packages(
    git_packages: &[DependencyPackage],
    start_names: &[String],
) -> Vec<DependencyPackage> {
    let mut seen = FxHashSet::default();
    let mut queue = Vec::new();
    for name in start_names {
        if seen.insert(name.clone()) {
            queue.push(name.clone());
        }
    }
    let mut picked = Vec::new();
    let mut position = 0;
    while position < queue.len() {
        let name = queue[position].clone();
        position += 1;
        for git_package in git_packages {
            if git_package.name != name {
                continue;
            }
            picked.push(git_package.clone());
            for declared_name in &git_package.declared {
                if seen.insert(declared_name.clone()) {
                    queue.push(declared_name.clone());
                }
            }
        }
    }
    picked
}

fn prepare_workspace_dependencies(
    workspace: &Workspace,
    manifest: &Manifest,
) -> Result<PreparedDependencies, LoadError> {
    let members = workspace::list_members(workspace).map_err(|errors| {
        errors
            .into_iter()
            .next()
            .unwrap_or_else(|| LoadError::plain(String::new()))
    })?;
    let mut manifests = Vec::with_capacity(members.len());
    for member in &members {
        manifests.push(workspace::read_manifest_at(&member.directory)?);
    }
    check_members(workspace, &members, &manifests)?;
    // The versions come from every member, so a member built alone selects what the root build does
    let overrides = &workspace.manifest.overrides;
    let roots: Vec<Manifest> = manifests
        .iter()
        .map(|member_manifest| keep_git_dependencies(member_manifest, overrides))
        .collect();
    let git_packages =
        prepare_git_packages(&format!("{}/narra.lock", workspace.root), &roots, overrides)?;
    // A package deeper in the git graph, or an override, may also take a member's name
    let line_names = &git_packages.line_names;
    for git_package in &git_packages.packages {
        if find_member_index(&members, depresolve::find_package_name(&git_package.name)).is_some() {
            return Err(create_dependency_error(
                "E0450",
                format!(
                    "package {} is a member of the workspace and is also required from {}",
                    git_package.name, git_package.git
                ),
            ));
        }
    }
    // The members the built package depends on, directly or not
    let mut start_names = Vec::new();
    let mut reachable = Vec::new();
    let mut reachable_set = FxHashSet::default();
    let mut pending = vec![manifest.clone()];
    let mut position = 0;
    while position < pending.len() {
        let current = pending[position].clone();
        position += 1;
        for dependency in &current.dependencies {
            if !dependency.workspace {
                start_names.push(find_build_name(
                    line_names,
                    &dependency.name,
                    &dependency.version,
                ));
                continue;
            }
            let Some(found) = find_member_index(&members, &dependency.name) else {
                continue;
            };
            if dependency.name == manifest.name || !reachable_set.insert(dependency.name.clone()) {
                continue;
            }
            reachable.push(dependency.name.clone());
            pending.push(manifests[found].clone());
        }
    }
    let mut packages = Vec::new();
    for name in reachable {
        let found = find_member_index(&members, &name).expect("reachable name came from members");
        let declared = list_declared_names(line_names, &manifests[found]);
        packages.push(DependencyPackage {
            name,
            version: manifests[found].version.clone(),
            directory: members[found].directory.clone(),
            git: String::new(),
            declared,
            exports: manifests[found].exports.clone(),
            c_tables: manifests[found].c_tables.clone(),
            upstream: String::new(),
        });
    }
    packages.extend(pick_reachable_packages(
        &git_packages.packages,
        &start_names,
    ));
    Ok(PreparedDependencies {
        packages,
        declared: list_declared_names(line_names, manifest),
    })
}

/// Resolves workspace and locked git dependencies for `manifest` in `directory` without fetching
///
/// # Errors
///
/// Returns [`LoadError`] if workspace discovery, lockfile coverage, or cached checkouts fail
pub fn prepare_dependencies(
    directory: &str,
    manifest: &Manifest,
) -> Result<PreparedDependencies, LoadError> {
    if let Some(workspace) = workspace::find_workspace(directory) {
        return prepare_workspace_dependencies(&workspace, manifest);
    }
    for dependency in &manifest.dependencies {
        if dependency.workspace {
            return Err(create_dependency_error(
                "E0484",
                format!(
                    "{} depends on {} with workspace = true, but it is not a member of a workspace",
                    manifest.name, dependency.name
                ),
            ));
        }
    }
    let git_packages = prepare_git_packages(
        &format!("{directory}/narra.lock"),
        std::slice::from_ref(manifest),
        &manifest.overrides,
    )?;
    Ok(PreparedDependencies {
        packages: git_packages.packages,
        declared: list_declared_names(&git_packages.line_names, manifest),
    })
}

/// Reports imports that name a compatibility line (`E0464`) or an undeclared loaded package (`E0463`)
#[must_use]
pub fn find_undeclared_imports(
    file: &str,
    imports: &[ImportDecl],
    own_name: &str,
    declared: &[String],
    loaded_names: &[String],
) -> Vec<LoadError> {
    let mut errors = Vec::new();
    for import_decl in imports {
        // A line is never written: only the loader renames an import to `name@line`
        let written_segment = import_decl
            .written_path
            .split('/')
            .next()
            .unwrap_or(import_decl.written_path.as_str());
        if let Some(at) = written_segment.find('@') {
            let plain = format!(
                "{}{}",
                &written_segment[..at],
                &import_decl.written_path[written_segment.len()..]
            );
            errors.push(LoadError::new(
                "E0464",
                file,
                import_decl.pos.line,
                import_decl.pos.column,
                format!(
                    "the import path \"{}\" names a compatibility line; write \"{plain}\", and narra.toml picks the line",
                    import_decl.written_path
                ),
            ));
            continue;
        }
        // Only the package itself, std and the packages its manifest lists may be imported
        let Some((segment, _)) = import_decl.path.split_once('/') else {
            continue;
        };
        if segment == own_name
            || !loaded_names.iter().any(|name| name == segment)
            || declared.iter().any(|name| name == segment)
        {
            continue;
        }
        errors.push(LoadError::new(
            "E0463",
            file,
            import_decl.pos.line,
            import_decl.pos.column,
            format!(
                "package {own_name} imports {segment}, but its narra.toml has no [dependencies] entry for it"
            ),
        ));
    }
    errors
}

/// Whether `path` starts with one of `dependency_names` followed by `/`
#[must_use]
pub fn is_dependency_path(dependency_names: &[String], path: &str) -> bool {
    path.split_once('/')
        .is_some_and(|(package, _)| dependency_names.iter().any(|name| name == package))
}
