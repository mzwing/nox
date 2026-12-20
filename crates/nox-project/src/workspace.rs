//! Workspaces: finding the workspace of a package and listing its members

use std::path::Path;

use nox_syntax::parser;

use crate::manifest::{self, LoadError, Manifest};
use crate::textops;

/// A directory whose `narra.toml` contains a `[workspace]` table
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Workspace {
    /// The directory of the root `narra.toml`, as written by the caller
    pub root: String,
    /// Parsed root `narra.toml` manifest
    pub manifest: Manifest,
}

/// One member package belonging to a [`Workspace`]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Member {
    /// The root joined with the member's path
    pub directory: String,
    /// Package name from the member's `narra.toml`
    pub name: String,
}

fn create_workspace_error(file: &str, code: &str, message: String) -> LoadError {
    LoadError::new(code, file, 0, 1, message)
}

/// Joins `root` and `relative`, collapsing `.` on either side
#[must_use]
pub fn join_directory(root: &str, relative: &str) -> String {
    if relative == "." {
        root.to_owned()
    } else if root == "." {
        relative.to_owned()
    } else {
        format!("{root}/{relative}")
    }
}

/// Normalizes `.`, `..`, and duplicate slashes in `path`
#[must_use]
pub fn normalize_directory(path: &str) -> String {
    textops::normalize_directory(path)
}

/// Resolves `path` against the current working directory and normalizes it
#[must_use]
pub fn make_absolute(path: &str) -> String {
    normalize_directory(&textops::join_cwd(path))
}

fn get_parent_directory(path: &str) -> String {
    if Path::new(path).is_absolute() {
        return textops::path_dirname(path).to_owned();
    }
    // `a/b` gives `a`, `a` gives `.`, `.` gives `..` and `..` gives `../..`
    if path == "." {
        return "..".to_owned();
    }
    let parts: Vec<&str> = path.split('/').collect();
    if parts.last() == Some(&"..") {
        return format!("{path}/..");
    }
    if parts.len() == 1 {
        return ".".to_owned();
    }
    parts[..parts.len() - 1].join("/")
}

fn split_entry(entry: &str) -> Vec<&str> {
    entry
        .split('/')
        .filter(|segment| !segment.is_empty() && *segment != ".")
        .collect()
}

fn is_valid_entry(entry: &str, segments: &[&str]) -> bool {
    !entry.starts_with('/')
        && !segments.is_empty()
        && segments
            .iter()
            .all(|&segment| segment != ".." && (!segment.contains('*') || segment == "*"))
}

fn expand_segments(root: &str, segments: &[&str]) -> Vec<String> {
    let mut paths = vec![".".to_owned()];
    for &segment in segments {
        paths = expand_segment(root, &paths, segment);
    }
    paths
}

fn expand_segment(root: &str, paths: &[String], segment: &str) -> Vec<String> {
    let mut next = Vec::new();
    for path in paths {
        if segment != "*" {
            next.push(join_directory(path, segment));
            continue;
        }
        // `*` takes every child directory that has a `narra.toml`
        let Ok(entries) = std::fs::read_dir(join_directory(root, path)) else {
            continue;
        };
        let mut names: Vec<String> = entries
            .filter_map(Result::ok)
            .filter_map(|entry| entry.file_name().into_string().ok())
            .collect();
        names.sort();
        for name in names {
            let child = join_directory(path, &name);
            let manifest = textops::path_join(&join_directory(root, &child), "narra.toml");
            if Path::new(&manifest).exists() {
                next.push(child);
            }
        }
    }
    next
}

fn matches_pattern(path: &str, pattern: &[&str]) -> bool {
    let parts = split_entry(path);
    parts.len() == pattern.len()
        && parts
            .iter()
            .zip(pattern.iter())
            .all(|(&part, &pat)| pat == "*" || pat == part)
}

fn collect_member_paths(workspace: &Workspace) -> Result<Vec<String>, LoadError> {
    let file = textops::path_join(&workspace.root, "narra.toml");
    let mut excluded = Vec::new();
    let mut include_patterns = Vec::new();
    for entry in &workspace.manifest.members {
        let (is_exclusion, text) = entry
            .strip_prefix('!')
            .map_or((false, entry.as_str()), |s| (true, s));
        let segments = split_entry(text);
        if !is_valid_entry(text, &segments) {
            return Err(create_workspace_error(
                &file,
                "E0480",
                format!(
                    "the member entry {} must be a relative path, with `*` only as a whole segment and no `..`",
                    parser::quote_go(entry)
                ),
            ));
        }
        if is_exclusion {
            excluded.push(segments);
        } else {
            include_patterns.push(segments);
        }
    }
    let mut included: Vec<String> = Vec::new();
    for segments in include_patterns {
        for path in expand_segments(&workspace.root, &segments) {
            let skipped = excluded
                .iter()
                .any(|pattern| matches_pattern(&path, pattern));
            let repeated = included.iter().any(|known| known == &path);
            if !skipped && !repeated && path != "." {
                included.push(path);
            }
        }
    }
    Ok(included)
}

/// Lists every member of `workspace` in declaration/sorted expansion order
///
/// # Errors
///
/// Returns `E0480` on invalid member patterns, `E0481` if a member lacks `narra.toml` or declares
/// its own `[workspace]`, `E0482` on duplicate member names, or manifest parse errors
pub fn list_members(workspace: &Workspace) -> Result<Vec<Member>, Vec<LoadError>> {
    let paths = collect_member_paths(workspace).map_err(|error| vec![error])?;
    let mut members = Vec::new();
    // A root with a [package] table is a member of its own workspace
    if !workspace.manifest.name.is_empty() {
        members.push(Member {
            directory: workspace.root.clone(),
            name: workspace.manifest.name.clone(),
        });
    }
    for path in paths {
        let directory = join_directory(&workspace.root, &path);
        let manifest_path = textops::path_join(&directory, "narra.toml");
        if !Path::new(&manifest_path).exists() {
            return Err(vec![create_workspace_error(
                &textops::path_join(&workspace.root, "narra.toml"),
                "E0481",
                format!("the member {} has no narra.toml", parser::quote_go(&path)),
            )]);
        }
        let text = std::fs::read_to_string(&manifest_path).map_err(|error| {
            vec![create_workspace_error(
                &manifest_path,
                "",
                textops::format_io_error(&error),
            )]
        })?;
        let parsed = manifest::parse_manifest(&text).map_err(|mut error| {
            error.file.clone_from(&manifest_path);
            vec![error]
        })?;
        if parsed.is_workspace {
            return Err(vec![create_workspace_error(
                &manifest_path,
                "E0481",
                format!(
                    "the member {} has its own [workspace]",
                    parser::quote_go(&path)
                ),
            )]);
        }
        if let Some(member) = members.iter().find(|member| member.name == parsed.name) {
            return Err(vec![create_workspace_error(
                &manifest_path,
                "E0482",
                format!(
                    "two members are named {}: {} and {directory}",
                    parser::quote_go(&member.name),
                    member.directory
                ),
            )]);
        }
        members.push(Member {
            directory,
            name: parsed.name,
        });
    }
    Ok(members)
}

/// Reads and parses `narra.toml` inside `directory`
///
/// # Errors
///
/// Returns `E0458` if `narra.toml` cannot be read, or the manifest parse error with its file path
pub fn read_manifest_at(directory: &str) -> Result<Manifest, LoadError> {
    let manifest_path = textops::path_join(directory, "narra.toml");
    let text = std::fs::read_to_string(&manifest_path).map_err(|error| {
        LoadError::new(
            "E0458",
            &manifest_path,
            0,
            1,
            format!(
                "cannot read or write {manifest_path}: {}",
                textops::format_io_error(&error)
            ),
        )
    })?;
    manifest::parse_manifest(&text).map_err(|mut error| {
        error.file = manifest_path;
        error
    })
}

/// A manifest with no `[package]` is a workspace root that is not a package of its own
#[must_use]
pub const fn is_root_without_package(manifest: &Manifest) -> bool {
    manifest.name.is_empty()
}

/// Returns `Some(Workspace)` if `path` has a `narra.toml` with a `[workspace]` table
#[must_use]
pub fn find_workspace_root(path: &str) -> Option<Workspace> {
    let manifest = read_manifest_at(path).ok()?;
    manifest.is_workspace.then(|| Workspace {
        root: normalize_directory(path),
        manifest,
    })
}

/// Searches upwards from `package_directory` for the enclosing workspace of which it is a member
#[must_use]
pub fn find_workspace(package_directory: &str) -> Option<Workspace> {
    let mut current_absolute = make_absolute(package_directory);
    let package_absolute = current_absolute.clone();
    let mut current = normalize_directory(package_directory);
    for _ in 0..64 {
        let manifest_path = textops::path_join(&current, "narra.toml");
        if Path::new(&manifest_path).exists()
            && let Ok(text) = std::fs::read_to_string(&manifest_path)
            && let Ok(manifest) = manifest::parse_manifest(&text)
            && manifest.is_workspace
        {
            let workspace = Workspace {
                root: current,
                manifest,
            };
            return find_membership(workspace, &current_absolute, &package_absolute);
        }
        let parent = get_parent_directory(&current);
        let parent_absolute = get_parent_directory(&current_absolute);
        if parent == current || parent_absolute == current_absolute {
            break;
        }
        current = parent;
        current_absolute = parent_absolute;
    }
    None
}

fn find_membership(
    workspace: Workspace,
    root_absolute: &str,
    package_absolute: &str,
) -> Option<Workspace> {
    let Ok(paths) = collect_member_paths(&workspace) else {
        // Entries that cannot be read make the root the workspace; list_members reports them
        return Some(workspace);
    };
    let relative = if package_absolute == root_absolute {
        "."
    } else {
        let tail = &package_absolute[root_absolute.len()..];
        tail.strip_prefix('/').unwrap_or(tail)
    };
    if relative == "." && !workspace.manifest.name.is_empty() {
        return Some(workspace);
    }
    paths
        .iter()
        .any(|path| path == relative)
        .then_some(workspace)
}

/// Formats `workspace` and its members in the `narrac pkg --codes --workspace` format
///
/// # Errors
///
/// Propagates member discovery errors from [`list_members`]
pub fn format_workspace(workspace: &Workspace) -> Result<String, Vec<LoadError>> {
    use std::fmt::Write as _;
    let members = list_members(workspace)?;
    let mut output = format!("workspace {}\n", workspace.root);
    for member in members {
        writeln!(output, "member {} {}", member.directory, member.name).expect("writing to String");
    }
    Ok(output)
}

/// Formats workspace loader errors as `error <code> <file>:<line>:<column>: <message>` lines
#[must_use]
pub fn format_workspace_errors(errors: &[LoadError]) -> String {
    use std::fmt::Write as _;
    let mut output = String::new();
    for error in errors {
        writeln!(
            output,
            "error {} {}:{}:{}: {}",
            error.code, error.file, error.line, error.column, error.message
        )
        .expect("writing to String");
    }
    output
}

/// Runs the workspace inspection command (`narrac pkg --codes --workspace <dir>`)
///
/// # Errors
///
/// Returns formatted error text when a manifest or member configuration is invalid
pub fn run_workspace_command(directory: &str) -> Result<String, String> {
    // A manifest that does not parse is the only error; a missing one means no workspace
    if Path::new(&textops::path_join(directory, "narra.toml")).exists()
        && let Err(error) = read_manifest_at(directory)
    {
        return Err(format_workspace_errors(&[error]));
    }
    // A directory whose narra.toml has [workspace] but no [package] is listed as the root
    let found = find_workspace(directory).or_else(|| find_workspace_root(directory));
    found.map_or_else(
        || Ok("none\n".to_owned()),
        |workspace| format_workspace(&workspace).map_err(|errors| format_workspace_errors(&errors)),
    )
}
