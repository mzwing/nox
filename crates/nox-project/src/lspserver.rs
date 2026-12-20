//! Package and workspace member discovery for the LSP (`tools/lspserver.nra`)

use std::path::Path;

use crate::{textops, workspace, workspaceselect};

/// Walks upwards up to 64 levels from `path`'s parent directory to find the enclosing package
/// directory, skipping pure `[workspace]` roots without `[package]`
#[must_use]
pub fn find_package_directory(path: &str) -> Option<String> {
    let cleaned = textops::clean_path_key(path);
    let path = cleaned.as_ref();
    let mut directory = textops::path_dirname(path).to_owned();
    for _ in 0..64 {
        let manifest_path = textops::path_join(&directory, "narra.toml");
        // A manifest with no [package] (a workspace root) is not a package; keep looking up
        if Path::new(&manifest_path).exists() && !is_root_without_package_at(&directory) {
            return Some(directory);
        }
        let parent = textops::path_dirname(&directory).to_owned();
        if parent == directory {
            break;
        }
        directory = parent;
    }
    None
}

fn is_root_without_package_at(directory: &str) -> bool {
    // A manifest that does not parse stays a package, so the loader reports its error
    workspace::read_manifest_at(directory)
        .is_ok_and(|manifest| workspace::is_root_without_package(&manifest))
}

/// Lists `directory` first, then every workspace member that depends on it through
/// `workspace = true` (directly or transitively)
#[must_use]
pub fn list_dependent_programs(directory: &str) -> Vec<String> {
    let mut programs = vec![directory.to_owned()];
    let Ok(Some(members)) = workspaceselect::select_members(directory, true, false, false) else {
        return programs;
    };
    let absolute = workspace::make_absolute(directory);
    for member in members {
        if workspace::make_absolute(&member.directory) != absolute {
            programs.push(member.directory);
        }
    }
    programs
}

/// Lists the names of other workspace members for the workspace enclosing `directory`
#[must_use]
pub fn list_member_names(directory: &str) -> Vec<String> {
    let Some(workspace) = workspace::find_workspace(directory) else {
        return Vec::new();
    };
    let Ok(members) = workspace::list_members(&workspace) else {
        return Vec::new();
    };
    let normalized = workspace::normalize_directory(directory);
    members
        .into_iter()
        .filter(|member| member.directory != normalized)
        .map(|member| member.name)
        .collect()
}

/// Whether `file` (`<member>/...`) belongs to another workspace member
#[must_use]
pub fn is_member_file(member_names: &[String], file: &str) -> bool {
    file.split_once('/')
        .is_some_and(|(member, _)| member_names.iter().any(|name| name == member))
}
