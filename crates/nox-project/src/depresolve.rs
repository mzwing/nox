//! Dependency checkout resolution helpers used by the no-fetch package loader

use crate::manifest::{self, LoadError, Manifest};
use crate::workspace::{self, Member, Workspace};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CheckoutPackage {
    /// The folder of the package: the checkout, or a member inside it
    pub directory: String,
    pub manifest: Manifest,
    /// The members of the checkout's workspace; empty without `[workspace]`
    pub members: Vec<Member>,
}

fn create_resolve_error(code: &str, message: String) -> LoadError {
    LoadError::new(code, "", 0, 1, message)
}

fn read_checkout_manifest(
    directory: &str,
    name: &str,
    version: &str,
) -> Result<Manifest, LoadError> {
    let manifest_path = format!("{directory}/narra.toml");
    let text = std::fs::read_to_string(&manifest_path).map_err(|_| {
        create_resolve_error("E0457", format!("{name} {version} has no narra.toml"))
    })?;
    manifest::parse_manifest(&text).map_err(|mut error| {
        error.file = format!("{name} {version}/narra.toml");
        error
    })
}

/// Locates package `name` at `version` inside a cached checkout directory
///
/// # Errors
///
/// Returns `E0457` if `narra.toml` is missing, `E0453` if the package name mismatches, `E0486` if
/// the workspace checkout has no member named `name`, or manifest/workspace errors
pub(crate) fn find_checkout_package(
    checkout: &str,
    name: &str,
    version: &str,
) -> Result<CheckoutPackage, LoadError> {
    // The root package wins; otherwise the member of the root's [workspace] with that name
    let root = read_checkout_manifest(checkout, name, version)?;
    if !root.is_workspace {
        if root.name != name {
            return Err(create_resolve_error(
                "E0453",
                format!(
                    "the manifest of {name} {version} names the package \"{}\"",
                    root.name
                ),
            ));
        }
        return Ok(CheckoutPackage {
            directory: checkout.to_owned(),
            manifest: root,
            members: Vec::new(),
        });
    }

    // The root is a workspace: list its members, the root package included when it has one
    let members = workspace::list_members(&Workspace {
        root: checkout.to_owned(),
        manifest: root.clone(),
    })
    .map_err(|errors| {
        errors
            .into_iter()
            .next()
            .unwrap_or_else(|| LoadError::plain(String::new()))
    })?;
    if root.name == name {
        return Ok(CheckoutPackage {
            directory: checkout.to_owned(),
            manifest: root,
            members,
        });
    }
    for member in &members {
        if member.name == name {
            let manifest = read_checkout_manifest(&member.directory, name, version)?;
            return Ok(CheckoutPackage {
                directory: member.directory.clone(),
                manifest,
                members,
            });
        }
    }
    Err(create_resolve_error(
        "E0486",
        format!("the checkout of {name} {version} has no package named {name}"),
    ))
}

#[must_use]
pub(crate) fn find_line_key(name: &str, version: &str) -> String {
    format!("{name}@{}", manifest::find_compatibility_line(version))
}

#[must_use]
pub(crate) fn find_package_name(build_name: &str) -> &str {
    // `name@line` is the key of a line and the name of a package on several lines
    build_name
        .split_once('@')
        .map_or(build_name, |(name, _)| name)
}

#[must_use]
pub(crate) fn read_sibling_version(members: &[Member], name: &str) -> String {
    members
        .iter()
        .find(|member| member.name == name)
        .and_then(|member| workspace::read_manifest_at(&member.directory).ok())
        .map_or_default(|manifest| manifest.version)
}
