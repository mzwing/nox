//! The module paths a package exposes (`[exports]` and `std/` visibility)

use std::sync::Arc;

use nox_syntax::ast::ImportDecl;
use nox_syntax::parser;
use smol_str::SmolStr;

use crate::manifest::{ExportEntry, LoadError};

/// The `[exports]` entries belonging to one package
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExportTable {
    /// Package name in the build (or `name@line`)
    pub name: String,
    /// Export mappings declared in `[exports]`
    pub entries: Vec<ExportEntry>,
}

/// Result of rewriting imports through dependency `[exports]` tables
#[derive(Debug, Clone, Default)]
pub struct RewrittenImports {
    /// Resulting import declarations (shared with the input when unchanged)
    pub imports: Arc<[ImportDecl]>,
    /// Whether at least one import path was rewritten
    pub changed: bool,
    /// `E0473` errors for imports not exposed by a dependency's `[exports]` table
    pub errors: Vec<LoadError>,
}

/// Every `std/` module is exposed except `std/internal/` and `std/ext/`
#[must_use]
pub fn is_std_path_exposed(path: &str) -> bool {
    !path.starts_with("std/internal/") && !path.starts_with("std/ext/")
}

/// Converts an `[exports]` entry's `src/<rel>.nra` path to `<package_name>/<rel>`
#[must_use]
pub fn build_module_path(package_name: &str, entry: &ExportEntry) -> String {
    // "src/streaming/reader.nra" of package lib is the module lib/streaming/reader
    format!("{package_name}/{}", &entry.file[4..entry.file.len() - 4])
}

/// Reports `E0471` for every `[exports]` entry whose target module is missing from `module_paths`
#[must_use]
pub fn check_export_files(
    package_name: &str,
    manifest_file: &str,
    entries: &[ExportEntry],
    module_paths: &[String],
) -> Vec<LoadError> {
    let mut errors = Vec::new();
    for entry in entries {
        let wanted = build_module_path(package_name, entry);
        if !module_paths
            .iter()
            .any(|module_path| module_path == &wanted)
        {
            errors.push(LoadError::new(
                "E0471",
                manifest_file,
                entry.line,
                1,
                format!(
                    "export {} names {}, but the package has no such file",
                    parser::quote_go(&entry.key),
                    parser::quote_go(&entry.file)
                ),
            ));
        }
    }
    errors
}

fn find_table<'a>(tables: &'a [ExportTable], name: &str) -> &'a [ExportEntry] {
    tables
        .iter()
        .find(|table| table.name == name)
        .map_or(&[], |table| table.entries.as_slice())
}

fn list_keys(entries: &[ExportEntry]) -> String {
    entries
        .iter()
        .map(|entry| parser::quote_go(&entry.key))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Rewrites dependency imports through their `[exports]` tables and reports `E0473` for unexposed paths
#[must_use]
pub fn rewrite_imports(
    file: &str,
    imports: &Arc<[ImportDecl]>,
    own_name: &str,
    declared: &[String],
    tables: &[ExportTable],
) -> RewrittenImports {
    let mut errors = Vec::new();
    let mut updated: Option<Vec<ImportDecl>> = None;
    for (index, import_decl) in imports.iter().enumerate() {
        let segment = import_decl
            .path
            .split('/')
            .next()
            .unwrap_or(import_decl.path.as_str());
        let entries = find_table(tables, segment);
        let target = if segment == own_name
            || !declared.iter().any(|name| name == segment)
            || entries.is_empty()
        {
            None
        } else if let Some(entry) = entries
            .iter()
            .rfind(|entry| entry.key == import_decl.path.as_str())
        {
            // Another package is imported only through the keys of its table
            Some(build_module_path(segment, entry))
        } else {
            errors.push(LoadError::new(
                "E0473",
                file,
                import_decl.pos.line,
                import_decl.pos.column,
                format!(
                    "package {segment} does not expose {}; it exposes {}",
                    parser::quote_go(&import_decl.path),
                    list_keys(entries)
                ),
            ));
            None
        };
        if let Some(target_path) = target {
            let vec = updated.get_or_insert_with(|| imports[..index].to_vec());
            let mut rewritten = import_decl.clone();
            rewritten.path = SmolStr::from(target_path);
            vec.push(rewritten);
        } else if let Some(vec) = updated.as_mut() {
            vec.push(import_decl.clone());
        }
    }
    let changed = updated.is_some();
    let imports = updated.map_or_else(|| Arc::clone(imports), Arc::from);
    RewrittenImports {
        imports,
        changed,
        errors,
    }
}
