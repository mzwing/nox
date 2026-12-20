//! Checking C paths in `[c]` tables and `extern` blocks

use std::collections::VecDeque;
use std::ffi::OsString;
use std::path::{Component, Path, PathBuf};

use nox_syntax::ast::{Decl, File};

use crate::manifest::{CTable, LoadError};
use crate::textops;

/// A package with the folder it lives in and the `[c]` tables of its manifest. A C package with
/// `[c]` `git` has its `[c]` paths in the upstream checkout instead of the package folder
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PackageC {
    /// Package name in the build (or `name@line`)
    pub name: String,
    /// Folder containing the package manifest and sources
    pub directory: String,
    /// `[c]` and `[c.os.*]` tables from the package manifest
    pub tables: Vec<CTable>,
    /// The folder of the upstream checkout; empty when `[c]` paths are in `directory`
    pub upstream: String,
    /// The names in the `[dependencies]` of the manifest
    pub declared: Vec<String>,
}

/// The path without `.` and `..` parts; `None` when it is absolute or leaves the package folder
#[must_use]
pub(crate) fn normalize_inside(path: &str) -> Option<String> {
    if path.starts_with('/') {
        return None;
    }
    let mut kept = Vec::new();
    for part in path.split('/') {
        if part.is_empty() || part == "." {
            continue;
        }
        if part == ".." {
            kept.pop()?;
            continue;
        }
        kept.push(part);
    }
    Some(kept.join("/"))
}

fn create_outside_error(
    owner: &PackageC,
    path: &str,
    file: &str,
    line: i32,
    column: i32,
) -> LoadError {
    LoadError::new(
        "E1661",
        file,
        line,
        column,
        format!(
            "the path {path} of package {} leaves the package folder; a C path stays inside it",
            owner.name
        ),
    )
}

fn create_missing_error(
    owner: &PackageC,
    path: &str,
    file: &str,
    line: i32,
    column: i32,
) -> LoadError {
    LoadError::new(
        "E1660",
        file,
        line,
        column,
        format!("the C file {path} of package {} does not exist", owner.name),
    )
}

fn find_c_root(owner: &PackageC) -> &str {
    // The folder the [c] paths and the files of other packages are relative to
    if owner.upstream.is_empty() {
        &owner.directory
    } else {
        &owner.upstream
    }
}

fn join_path(root: &str, relative: &str) -> String {
    if relative.is_empty() {
        root.to_owned()
    } else {
        textops::path_join(root, relative)
    }
}

fn find_file_path(owner: &PackageC, relative: &str) -> String {
    join_path(find_c_root(owner), relative)
}

fn matches_wildcard(name: &str, pattern: &str) -> bool {
    // `*` matches any run of characters in one file name
    let parts: Vec<&str> = pattern.split('*').collect();
    if parts.len() == 1 {
        return name == pattern;
    }
    let first = parts[0];
    let last = parts[parts.len() - 1];
    if !name.starts_with(first) || !name.ends_with(last) {
        return false;
    }
    let mut position = first.len();
    let limit = name.len() - last.len();
    for part in &parts[1..parts.len() - 1] {
        let Some(found) = name[position..].find(part) else {
            return false;
        };
        position += found + part.len();
    }
    position <= limit
}

fn split_pattern(pattern: &str) -> (&str, &str) {
    pattern.rsplit_once('/').unwrap_or(("", pattern))
}

fn expand_pattern(owner: &PackageC, pattern: &str) -> Vec<String> {
    let (folder, name) = split_pattern(pattern);
    if !name.contains('*') {
        let file = find_file_path(owner, pattern);
        let path = Path::new(&file);
        return if path.exists() && !path.is_dir() {
            vec![pattern.to_owned()]
        } else {
            Vec::new()
        };
    }
    let Ok(entries) = std::fs::read_dir(find_file_path(owner, folder)) else {
        return Vec::new();
    };
    let mut found: Vec<String> = entries
        .filter_map(Result::ok)
        .filter_map(|entry| entry.file_name().into_string().ok())
        .filter(|entry| {
            matches_wildcard(entry, name)
                && !Path::new(&find_file_path(owner, &join_relative(folder, entry))).is_dir()
        })
        .map(|entry| join_relative(folder, &entry))
        .collect();
    found.sort();
    found
}

fn join_relative(folder: &str, name: &str) -> String {
    if folder.is_empty() {
        name.to_owned()
    } else {
        format!("{folder}/{name}")
    }
}

fn select_tables<'a>(owner: &'a PackageC, os: &str) -> Vec<&'a CTable> {
    // [c] first, then the [c.os.*] table of the system when there is one
    owner
        .tables
        .iter()
        .filter(|table| table.os.is_empty())
        .chain(
            owner
                .tables
                .iter()
                .filter(|table| !table.os.is_empty() && table.os == os),
        )
        .collect()
}

#[must_use]
pub(crate) fn check_table_paths(owner: &PackageC, manifest_file: &str) -> Vec<LoadError> {
    let mut errors = Vec::new();
    for table in &owner.tables {
        let sources = table
            .sources
            .iter()
            .map(|source| source.strip_prefix('!').unwrap_or(source.as_str()));
        for path in sources.chain(table.include.iter().map(String::as_str)) {
            if normalize_inside(path).is_none() {
                errors.push(create_outside_error(
                    owner,
                    path,
                    manifest_file,
                    table.line,
                    1,
                ));
            }
        }
    }
    errors
}

#[must_use]
pub(crate) fn check_sources(owner: &PackageC, manifest_file: &str) -> Vec<LoadError> {
    let mut errors = check_table_paths(owner, manifest_file);
    if errors.is_empty()
        && let Err(error) = list_sources(owner, "", manifest_file)
    {
        errors.push(error);
    }
    errors
}

/// Lists the C files of `[c]` `sources` for `os`, validating patterns and symbolic links
///
/// # Errors
///
/// Returns `E1661` if a path or symlink escapes the package root, or `E1660` if a `sources`
/// entry matches no files
pub(crate) fn list_sources(
    owner: &PackageC,
    os: &str,
    manifest_file: &str,
) -> Result<Vec<String>, LoadError> {
    let mut files: Vec<String> = Vec::new();
    for table in select_tables(owner, os) {
        for entry in &table.sources {
            let (removes, pattern) = entry
                .strip_prefix('!')
                .map_or((false, entry.as_str()), |s| (true, s));
            let Some(normalized) = normalize_inside(pattern) else {
                return Err(create_outside_error(
                    owner,
                    entry,
                    manifest_file,
                    table.line,
                    1,
                ));
            };
            if removes {
                files = remove_matches(&files, &normalized);
                continue;
            }
            let matched = expand_pattern(owner, &normalized);
            if matched.is_empty() {
                return Err(create_missing_error(
                    owner,
                    entry,
                    manifest_file,
                    table.line,
                    1,
                ));
            }
            for path in matched {
                if !files.contains(&path) {
                    files.push(path);
                }
            }
        }
    }
    // A link inside the package that points outside it is as much a way out as `..`
    let mut linked = files.clone();
    for table in select_tables(owner, os) {
        for folder in &table.include {
            if let Some(inside) = normalize_inside(folder) {
                linked.push(inside);
            }
        }
    }
    let escaping = find_escaping_link(find_c_root(owner), &linked);
    if !escaping.is_empty() {
        return Err(create_outside_error(owner, &escaping, manifest_file, 1, 1));
    }
    Ok(files)
}

fn remove_matches(files: &[String], pattern: &str) -> Vec<String> {
    let (folder, name) = split_pattern(pattern);
    files
        .iter()
        .filter(|path| {
            let (path_folder, path_name) = split_pattern(path);
            path_folder != folder || !matches_wildcard(path_name, name)
        })
        .cloned()
        .collect()
}

struct ExternPath {
    path: String,
    line: i32,
    column: i32,
}

fn find_extern_paths(ast: &File, is_package_form: bool) -> Vec<ExternPath> {
    let mut paths: Vec<ExternPath> = Vec::new();
    for declaration in ast.declarations.iter() {
        let Decl::Func(func_decl) = declaration else {
            continue;
        };
        let Some(block) = &func_decl.extern_block else {
            continue;
        };
        let known = paths.iter().any(|path| {
            path.line == block.library_pos.line && path.column == block.library_pos.column
        });
        let matches = if is_package_form {
            nox_syntax::ast::is_package_file_path(&block.library)
        } else {
            nox_syntax::ast::is_c_file_path(&block.library)
        };
        if !known && matches {
            paths.push(ExternPath {
                path: block.library.to_string(),
                line: block.library_pos.line,
                column: block.library_pos.column,
            });
        }
    }
    paths
}

#[must_use]
pub(crate) fn find_source_folder(module_path: &str) -> String {
    // The folder, relative to the package, of the .nra file of `<package>/<path>`
    let Some((_, rest)) = module_path.split_once('/') else {
        return String::new();
    };
    let parts: Vec<&str> = rest.split('/').collect();
    let mut kept = vec!["src"];
    kept.extend_from_slice(&parts[..parts.len() - 1]);
    kept.join("/")
}

fn resolve_extern_path(folder: &str, written: &str) -> Option<String> {
    normalize_inside(&join_relative(folder, written))
}

#[must_use]
pub(crate) fn check_extern_files(
    owner: &PackageC,
    file: &str,
    ast: &File,
    folder: &str,
) -> Vec<LoadError> {
    let mut errors = Vec::new();
    for written in find_extern_paths(ast, false) {
        let inside = resolve_extern_path(folder, &written.path).unwrap_or_default();
        if inside.is_empty()
            || !find_escaping_link(&owner.directory, std::slice::from_ref(&inside)).is_empty()
        {
            errors.push(create_outside_error(
                owner,
                &written.path,
                file,
                written.line,
                written.column,
            ));
            continue;
        }
        let path = join_path(&owner.directory, &inside);
        let meta_path = Path::new(&path);
        if !meta_path.exists() || meta_path.is_dir() {
            errors.push(create_missing_error(
                owner,
                &written.path,
                file,
                written.line,
                written.column,
            ));
        }
    }
    errors
}

fn split_package_file(written: &str) -> (&str, &str) {
    written.split_once('/').unwrap_or((written, ""))
}

fn create_undeclared_error(
    owner_name: &str,
    written: &ExternPath,
    target_name: &str,
    file: &str,
) -> LoadError {
    LoadError::new(
        "E1663",
        file,
        written.line,
        written.column,
        format!(
            "package {owner_name} binds {}, but its narra.toml has no [dependencies] entry for {target_name}",
            written.path
        ),
    )
}

#[must_use]
pub(crate) fn check_package_files(
    owners: &[PackageC],
    owner_name: &str,
    file: &str,
    ast: &File,
) -> Vec<LoadError> {
    let mut errors = Vec::new();
    for written in find_extern_paths(ast, true) {
        let (target_name, inside) = split_package_file(&written.path);
        let binder = owners
            .iter()
            .rfind(|candidate| candidate.name == owner_name);
        let target = find_owner(owners, target_name);
        let is_declared = target_name != owner_name
            && binder.is_some_and(|b| b.declared.iter().any(|name| name == target_name));
        let (Some(target), true) = (target, is_declared) else {
            errors.push(create_undeclared_error(
                owner_name,
                &written,
                target_name,
                file,
            ));
            continue;
        };
        if target.tables.is_empty() {
            errors.push(LoadError::new(
                "E1664",
                file,
                written.line,
                written.column,
                format!(
                    "package {target_name} has no [c] table, so {} names no C file of it",
                    written.path
                ),
            ));
            continue;
        }
        let Some(normalized) = normalize_inside(inside) else {
            errors.push(create_outside_error(
                target,
                inside,
                file,
                written.line,
                written.column,
            ));
            continue;
        };
        if !find_escaping_link(find_c_root(target), std::slice::from_ref(&normalized)).is_empty() {
            errors.push(create_outside_error(
                target,
                inside,
                file,
                written.line,
                written.column,
            ));
            continue;
        }
        let path = find_file_path(target, &normalized);
        let meta_path = Path::new(&path);
        if !meta_path.exists() || meta_path.is_dir() {
            errors.push(create_missing_error(
                target,
                inside,
                file,
                written.line,
                written.column,
            ));
        }
    }
    errors
}

#[must_use]
pub(crate) fn find_real_paths(directory: &str, relatives: &[String]) -> Vec<String> {
    let Some(root) = resolve_real_path(Path::new(directory)) else {
        return Vec::new();
    };
    let mut lines = Vec::with_capacity(1 + relatives.len());
    lines.push(textops::clean_windows_path(&root.to_string_lossy()));
    for relative in relatives {
        let full = join_path(directory, relative);
        let real = resolve_real_path(Path::new(&full)).map_or_else(String::new, |path| {
            textops::clean_windows_path(&path.to_string_lossy())
        });
        lines.push(real);
    }
    lines
}

enum PathStep {
    Prefix(OsString),
    Root,
    Parent,
    Normal(OsString),
}

fn clean_for_components(path: &Path) -> Option<String> {
    cfg!(windows).then(|| textops::clean_windows_path(&path.to_string_lossy()))
}

fn push_steps_front(queue: &mut VecDeque<PathStep>, parsed: &Path) {
    let mut steps = Vec::new();
    for component in parsed.components() {
        match component {
            Component::Prefix(prefix) => {
                steps.push(PathStep::Prefix(prefix.as_os_str().to_owned()));
            }
            Component::RootDir => steps.push(PathStep::Root),
            Component::CurDir => {}
            Component::ParentDir => steps.push(PathStep::Parent),
            Component::Normal(segment) => steps.push(PathStep::Normal(segment.to_owned())),
        }
    }
    for step in steps.into_iter().rev() {
        queue.push_front(step);
    }
}

/// Resolves symlinks component-by-component (up to 40 hops) before collapsing `..` so Windows
/// matches POSIX `realpath` / `cd -P` semantics instead of lexically collapsing `symlink/..`
pub(crate) fn resolve_real_path(path: &Path) -> Option<PathBuf> {
    let mut queue = VecDeque::new();
    let cleaned = clean_for_components(path);
    let initial = cleaned.as_deref().map_or(path, Path::new);
    push_steps_front(&mut queue, initial);
    let mut resolved = if initial.is_absolute() {
        PathBuf::new()
    } else {
        let cwd = std::fs::canonicalize(".").ok()?;
        clean_for_components(&cwd).map_or(cwd, PathBuf::from)
    };
    let mut hops = 0_usize;
    while let Some(step) = queue.pop_front() {
        match step {
            PathStep::Prefix(prefix) => resolved.push(prefix),
            PathStep::Root => resolved.push(std::path::MAIN_SEPARATOR_STR),
            PathStep::Parent => {
                resolved.pop();
            }
            PathStep::Normal(segment) => {
                resolved.push(segment);
                match std::fs::symlink_metadata(&resolved) {
                    Ok(meta) if meta.file_type().is_symlink() => {
                        if hops >= 40 {
                            return None;
                        }
                        hops += 1;
                        let target = std::fs::read_link(&resolved).ok()?;
                        let target_clean = clean_for_components(&target);
                        let target_path =
                            target_clean.as_deref().map_or(target.as_path(), Path::new);
                        if target_path.is_absolute() {
                            resolved.clear();
                        } else {
                            resolved.pop();
                        }
                        push_steps_front(&mut queue, target_path);
                    }
                    Ok(meta) => {
                        if !queue.is_empty() && !meta.is_dir() {
                            return None;
                        }
                    }
                    Err(_) => {
                        if !queue.is_empty() {
                            return None;
                        }
                    }
                }
            }
        }
    }
    if resolved.is_dir() {
        std::fs::canonicalize(&resolved).ok()
    } else {
        let parent = resolved
            .parent()
            .filter(|parent| !parent.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        let name = resolved.file_name()?;
        let canon_parent = std::fs::canonicalize(parent).ok()?;
        Some(canon_parent.join(name))
    }
}

fn find_escaping_link(directory: &str, relatives: &[String]) -> String {
    let Some(root) = resolve_real_path(Path::new(directory)) else {
        return String::new();
    };
    for relative in relatives {
        let full = join_path(directory, relative);
        if let Some(real) = resolve_real_path(Path::new(&full))
            && real != root
            && !real.starts_with(&root)
        {
            return relative.clone();
        }
    }
    String::new()
}

fn find_owner<'a>(owners: &'a [PackageC], module_name: &str) -> Option<&'a PackageC> {
    let name = module_name.split('/').next().unwrap_or(module_name);
    owners.iter().rfind(|owner| owner.name == name)
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::time::{SystemTime, UNIX_EPOCH};

    use super::*;

    struct TempDir(PathBuf);

    impl Drop for TempDir {
        fn drop(&mut self) {
            drop(fs::remove_dir_all(&self.0));
        }
    }

    fn temp_dir(name: &str) -> TempDir {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let dir = std::env::temp_dir().join(format!(
            "nox_csources_{name}_{}_{nanos}",
            std::process::id()
        ));
        fs::create_dir_all(&dir).expect("create temp dir");
        TempDir(dir)
    }

    #[cfg(unix)]
    fn create_dir_link(target: &Path, link: &Path) -> std::io::Result<()> {
        std::os::unix::fs::symlink(target, link)
    }

    #[cfg(windows)]
    fn create_dir_link(target: &Path, link: &Path) -> std::io::Result<()> {
        std::os::windows::fs::symlink_dir(target, link)
    }

    #[cfg(unix)]
    fn create_file_link(target: &Path, link: &Path) -> std::io::Result<()> {
        std::os::unix::fs::symlink(target, link)
    }

    #[cfg(windows)]
    fn create_file_link(target: &Path, link: &Path) -> std::io::Result<()> {
        std::os::windows::fs::symlink_file(target, link)
    }

    #[test]
    fn resolve_real_path_follows_symlink_before_parent_dir() {
        let tmp = temp_dir("dotdot_link");
        let outside = tmp.0.join("outside");
        let outside_sub = outside.join("sub");
        let pkg = tmp.0.join("pkg");
        let pkg_src = pkg.join("src");
        fs::create_dir_all(&outside_sub).expect("create outside/sub");
        fs::create_dir_all(&pkg_src).expect("create pkg/src");
        let target = outside.join("lib.nra");
        fs::write(&target, "export const x = 1\n").expect("write target");

        let dir_link = pkg_src.join("d");
        if let Err(err) = create_dir_link(Path::new("../../outside/sub"), &dir_link) {
            if cfg!(windows) && err.raw_os_error() == Some(1314) {
                return;
            }
            panic!("create dir symlink: {err}");
        }
        let file_link = pkg_src.join("x.nra");
        create_file_link(Path::new("d/../lib.nra"), &file_link).expect("create file symlink");

        let expected = fs::canonicalize(&target).expect("canonical target");
        assert_eq!(resolve_real_path(&file_link), Some(expected));
    }
}
