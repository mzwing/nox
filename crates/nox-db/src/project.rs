//! Package and workspace discovery helpers re-exported from `nox-project`

pub use nox_project::depload::is_dependency_path;
pub use nox_project::lspserver::{
    find_package_directory, is_member_file, list_dependent_programs, list_member_names,
};
pub use nox_project::manifest::LoadError;
pub use nox_project::modules::{Package, SourceModule};
pub use nox_project::workspace::{Workspace, find_workspace};
