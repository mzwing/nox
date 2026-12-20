//! Choosing the workspace members a command or LSP check works on

use std::path::Path;

use crate::manifest::LoadError;
use crate::textops;
use crate::workspace::{self, Member, Workspace};

fn create_selection_error(code: &str, file: String, message: String) -> LoadError {
    LoadError::new(code, file, 0, 1, message)
}

fn find_selection_file(path: &str) -> String {
    // The workspace root's manifest when the path is a root; otherwise the path as given
    workspace::find_workspace_root(path).map_or_else(
        || path.to_owned(),
        |workspace| textops::path_join(&workspace.root, "narra.toml"),
    )
}

fn list_dependency_indexes(members: &[Member]) -> Vec<Vec<usize>> {
    members
        .iter()
        .map(|member| {
            let mut targets = Vec::new();
            if let Ok(found) = workspace::read_manifest_at(&member.directory) {
                for dependency in &found.dependencies {
                    if !dependency.workspace {
                        continue;
                    }
                    for (index, candidate) in members.iter().enumerate() {
                        if candidate.name == dependency.name {
                            targets.push(index);
                        }
                    }
                }
            }
            targets
        })
        .collect()
}

fn collect_reachable(start: usize, edges: &[Vec<usize>]) -> Vec<bool> {
    let mut reached = vec![false; edges.len()];
    let mut pending = vec![start];
    let mut cursor = 0;
    while cursor < pending.len() {
        let current = pending[cursor];
        cursor += 1;
        for &next in &edges[current] {
            if !reached[next] {
                reached[next] = true;
                pending.push(next);
            }
        }
    }
    reached
}

fn find_cycle(
    workspace: &Workspace,
    members: &[Member],
    edges: &[Vec<usize>],
) -> Option<LoadError> {
    for (index, member) in members.iter().enumerate() {
        if collect_reachable(index, edges)[index] {
            return Some(create_selection_error(
                "E0490",
                textops::path_join(&workspace.root, "narra.toml"),
                format!(
                    "the member {} depends on itself through workspace = true dependencies",
                    member.name
                ),
            ));
        }
    }
    None
}

const fn describe_flags(dependents: bool, dependencies: bool) -> &'static str {
    if dependents && dependencies {
        "-dependents and -dependencies"
    } else if dependents {
        "-dependents"
    } else {
        "-dependencies"
    }
}

fn select_every_member(
    workspace: &Workspace,
    checks_cycles: bool,
) -> Result<Option<Vec<Member>>, Vec<LoadError>> {
    let listed = workspace::list_members(workspace)?;
    if checks_cycles {
        let edges = list_dependency_indexes(&listed);
        if let Some(cycle) = find_cycle(workspace, &listed, &edges) {
            return Err(vec![cycle]);
        }
    }
    Ok(Some(listed))
}

fn describe_not_member(flag_names: &str, path: &str) -> LoadError {
    create_selection_error(
        "E0489",
        find_selection_file(path),
        format!("{flag_names} needs the directory of a workspace member; {path} is not one"),
    )
}

/// Selects workspace members related to `path` via `workspace = true` dependencies
///
/// # Errors
///
/// Returns `E0489` if relation flags are requested on a non-member, `E0490` on a workspace
/// dependency cycle, or member listing errors
pub(crate) fn select_members(
    path: &str,
    dependents: bool,
    dependencies: bool,
    checks_cycles: bool,
) -> Result<Option<Vec<Member>>, Vec<LoadError>> {
    let wants_related = dependents || dependencies;
    let flag_names = describe_flags(dependents, dependencies);
    if !Path::new(path).is_dir() {
        if wants_related {
            return Err(vec![describe_not_member(flag_names, path)]);
        }
        return Ok(None);
    }
    // The workspace root selects every member
    if let Some(workspace) = workspace::find_workspace_root(path) {
        if wants_related {
            return Err(vec![create_selection_error(
                "E0489",
                find_selection_file(path),
                format!(
                    "{flag_names} needs the directory of a workspace member; {path} is the workspace root, which covers every member"
                ),
            )]);
        }
        return select_every_member(&workspace, checks_cycles);
    }
    let Some(found) = workspace::find_workspace(path) else {
        if wants_related {
            return Err(vec![describe_not_member(flag_names, path)]);
        }
        return Ok(None);
    };
    // Without a flag the member folder is the whole selection
    if !wants_related {
        return Ok(None);
    }
    let members = workspace::list_members(&found)?;
    // The member whose directory is the path. The working directory is read once
    let working = workspace::make_absolute(".");
    let absolute_path = workspace::make_absolute(path);
    let mut self_index = None;
    for (index, member) in members.iter().enumerate() {
        let member_path = if Path::new(&member.directory).is_absolute() {
            workspace::normalize_directory(&member.directory)
        } else {
            workspace::normalize_directory(&format!("{working}/{}", member.directory))
        };
        if member_path == absolute_path {
            self_index = Some(index);
        }
    }
    let Some(self_index) = self_index else {
        return Err(vec![describe_not_member(flag_names, path)]);
    };
    let edges = list_dependency_indexes(&members);
    if let Some(cycle) = find_cycle(&found, &members, &edges) {
        return Err(vec![cycle]);
    }
    // The member itself, then what it depends on, then what depends on it
    let mut selected = vec![false; members.len()];
    selected[self_index] = true;
    if dependencies {
        for (index, &reached) in collect_reachable(self_index, &edges).iter().enumerate() {
            if reached {
                selected[index] = true;
            }
        }
    }
    if dependents {
        for (index, is_selected) in selected.iter_mut().enumerate() {
            if collect_reachable(index, &edges)[self_index] {
                *is_selected = true;
            }
        }
    }
    let chosen = members
        .into_iter()
        .zip(selected)
        .filter_map(|(member, keep)| keep.then_some(member))
        .collect();
    Ok(Some(chosen))
}
