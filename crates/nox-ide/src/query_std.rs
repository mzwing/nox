//! Std module interface queries (`tools/querystd.nra`)

use nox_check::std::builtins::{Registry, StdFunc};
use nox_check::std::stdlib;
use nox_project::{modules, stdtext};
use nox_syntax::parser;

use crate::query_json::{self, InterfaceEntry, Location};
use crate::signature;
use crate::sites::{self, SiteKind};

#[must_use]
pub(crate) fn is_std_module_path(path: &str) -> bool {
    path.starts_with("std/")
}

fn write_builtin_signature(builtin: &StdFunc) -> String {
    let mut text = format!("export function {}{}", builtin.key, builtin.signature);
    if builtin.signature.is_empty() {
        let mut parameters = Vec::new();
        if !builtin.check.is_empty() && builtin.check != "fixed" {
            parameters.push("...".to_owned());
        }
        for (index, param_ty) in builtin.parameters.iter().enumerate() {
            let flag = if builtin.mutables.get(index).copied().unwrap_or(false) {
                "mutable "
            } else {
                ""
            };
            let name = builtin
                .parameter_names
                .get(index)
                .map_or(String::new(), |n| format!("{n}: "));
            parameters.push(format!("{flag}{name}{param_ty}"));
        }
        text.push('(');
        text.push_str(&parameters.join(", "));
        text.push(')');
        if !builtin.result.is_empty() && builtin.result != "void" {
            text.push_str(": ");
            text.push_str(&builtin.result);
        }
    }
    if !builtin.effects.is_empty() {
        let effects: Vec<&str> = builtin
            .effects
            .iter()
            .map(smol_str::SmolStr::as_str)
            .collect();
        text.push_str(" uses ");
        text.push_str(&effects.join(", "));
    }
    if !builtin.note.is_empty() {
        text.push_str(" // ");
        text.push_str(&builtin.note);
    }
    text
}

fn list_type_entries(registry: &Registry, path: &str) -> Vec<InterfaceEntry> {
    let Some(module) = registry.modules.get(path) else {
        return Vec::new();
    };
    module
        .types
        .iter()
        .map(|builtin_type| InterfaceEntry {
            name: builtin_type.name.to_string(),
            kind: "struct".to_owned(),
            signature: format!(
                "export opaque struct {}{}",
                builtin_type.name, builtin_type.type_parameters
            ),
            doc: builtin_type.doc.clone(),
            location: None,
            functions: builtin_type
                .functions
                .iter()
                .map(ToString::to_string)
                .collect(),
        })
        .collect()
}

fn list_builtin_entries(registry: &Registry, path: &str) -> Vec<InterfaceEntry> {
    let Some(module) = registry.modules.get(path) else {
        return Vec::new();
    };
    let mut names: Vec<&str> = module
        .functions
        .keys()
        .map(smol_str::SmolStr::as_str)
        .collect();
    names.sort_unstable();
    names
        .into_iter()
        .filter_map(|name| {
            let index = *module.functions.get(name)?;
            let builtin = &registry.functions[index];
            Some(InterfaceEntry {
                name: name.to_owned(),
                kind: "function".to_owned(),
                signature: write_builtin_signature(builtin),
                doc: builtin.doc.clone(),
                location: None,
                functions: Vec::new(),
            })
        })
        .collect()
}

fn list_source_entries(path: &str) -> Result<Vec<InterfaceEntry>, String> {
    let Some(text) = stdtext::std_source_for(path) else {
        return Ok(Vec::new());
    };
    if text.is_empty() {
        return Ok(Vec::new());
    }
    let file = format!("std/src/{}.nra", path[4..].replace('/', "__"));
    let parsed =
        parser::parse(text, 0).map_err(|diag| format!("std source {path}: {}", diag.message))?;
    let lines = query_json::split_lines(text);
    let mut entries = Vec::new();
    for site in sites::collect_sites(&parsed.file, &parsed.tokens) {
        if site.kind != SiteKind::DeclarationSite || site.member >= 0 {
            continue;
        }
        let declaration = &parsed.file.declarations[usize::try_from(site.declaration).unwrap_or(0)];
        let signature = signature::write_declaration(&parsed.file.arena, declaration, "");
        if signature.is_empty() {
            continue;
        }
        entries.push(InterfaceEntry {
            name: site.name.to_string(),
            kind: signature::describe_declaration_kind(declaration).to_owned(),
            signature,
            doc: query_json::find_doc_comment(&lines, site.start.line),
            location: Some(Location {
                file: file.clone(),
                start: site.start,
                end: site.end,
            }),
            functions: Vec::new(),
        });
    }
    Ok(entries)
}

/// Formats the exported interface of a standard library module
///
/// # Errors
/// Returns a message when `path` is internal, unknown, or fails to parse
pub(crate) fn query_std_interface(json: bool, path: &str) -> Result<String, String> {
    if path.starts_with("std/internal/") || path.starts_with("std/ext/") {
        return Err(format!("unknown module \"{path}\""));
    }
    let registry = stdlib::shared_std_registry();
    let has_module = registry.modules.contains_key(path);
    let extension = modules::extension_path(path);
    if !has_module && stdtext::std_source_for(path).is_none_or(str::is_empty) {
        return Err(format!("unknown module \"{path}\""));
    }
    let mut entries = list_type_entries(&registry, path);
    entries.extend(list_builtin_entries(&registry, path));
    for part in [extension.as_str(), path] {
        if !part.is_empty() {
            entries.extend(list_source_entries(part)?);
        }
    }
    Ok(query_json::write_interface(json, path, &entries))
}
