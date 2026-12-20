use std::fs;
use std::path::{Path, PathBuf};

use lsp_types::{Diagnostic, DiagnosticSeverity, DiagnosticTag, NumberOrString, Range};
use nox_db::uri::{self, PositionEncoding};
use nox_db::{Analysis, project};
use nox_flycheck::{CheckSpec, FileDiagnostic, Severity};
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::Value;

use crate::diagnostics;

/// Build a `CheckSpec` for a saved `.nra` file (package root or standalone file)
pub(crate) fn build_check_spec(file_path: &str) -> CheckSpec {
    let path = Path::new(file_path);
    if let Some(pkg_dir) = project::find_package_directory(file_path) {
        let dependents = project::list_dependent_programs(&pkg_dir).len() > 1;
        let pkg_path = PathBuf::from(&pkg_dir);
        let hash_roots = project::find_workspace(&pkg_dir)
            .map_or_else(|| vec![pkg_path.clone()], |ws| vec![PathBuf::from(ws.root)]);
        return CheckSpec {
            key: pkg_dir,
            target: pkg_path.clone(),
            dependents,
            hash_roots,
            base_dir: pkg_path,
            is_single_file: false,
            fallback_path: Some(path.to_path_buf()),
        };
    }
    let parent = path
        .parent()
        .map_or_else(|| PathBuf::from("."), Path::to_path_buf);
    CheckSpec {
        key: file_path.to_owned(),
        target: path.to_path_buf(),
        dependents: false,
        hash_roots: vec![path.to_path_buf()],
        base_dir: parent,
        is_single_file: true,
        fallback_path: Some(path.to_path_buf()),
    }
}

/// Format flycheck diagnostics into `textDocument/publishDiagnostics` notifications
#[expect(
    clippy::too_many_arguments,
    reason = "bridges flycheck results with both saved and current snapshots"
)]
pub(crate) fn build_publish_notifications(
    key: &str,
    diagnostics: Vec<FileDiagnostic>,
    saved_uri: Option<&str>,
    saved_snapshot: Option<&Analysis>,
    current_snapshot: &Analysis,
    encoding: PositionEncoding,
    attach_tags: bool,
    reported: &mut FxHashMap<String, Vec<String>>,
) -> Vec<Value> {
    let mut order: Vec<(String, PathBuf)> = Vec::new();
    let mut seen: FxHashSet<String> = FxHashSet::default();
    let mut grouped: FxHashMap<String, Vec<FileDiagnostic>> = FxHashMap::default();

    for diag in diagnostics {
        let path_str = diag.path.to_string_lossy();
        let uri = current_snapshot
            .document_by_path(&path_str)
            .map_or_else(|| uri::path_to_uri(&path_str), |doc| doc.uri.clone());
        if seen.insert(uri.clone()) {
            order.push((uri.clone(), diag.path.clone()));
        }
        grouped.entry(uri).or_default().push(diag);
    }

    if let Some(uri) = saved_uri
        && seen.insert(uri.to_owned())
        && let Some(path) = uri::uri_to_path(uri)
    {
        order.push((uri.to_owned(), PathBuf::from(path)));
    }

    let mut notifications = Vec::new();
    let mut non_empty = Vec::new();
    let mut order_uris = FxHashSet::default();

    for (uri, file_path) in order {
        order_uris.insert(uri.clone());
        let items = grouped.remove(&uri).unwrap_or_default();
        if items.is_empty() {
            notifications.push(make_publish(
                &uri,
                Vec::new(),
                saved_snapshot,
                current_snapshot,
            ));
            continue;
        }
        // Flycheck checks files on disk, so read line text from disk rather than any newer unsaved edit
        let text = fs::read_to_string(&file_path).unwrap_or_default();
        let lines: Vec<&str> = text.split('\n').collect();
        let converted = items
            .into_iter()
            .map(|diag| to_lsp_diagnostic(&diag, &lines, encoding, attach_tags))
            .collect::<Vec<_>>();
        non_empty.push(uri.clone());
        notifications.push(make_publish(
            &uri,
            converted,
            saved_snapshot,
            current_snapshot,
        ));
    }

    if let Some(old_uris) = reported.get(key) {
        for old_uri in old_uris {
            if !order_uris.contains(old_uri) {
                notifications.push(make_publish(
                    old_uri,
                    Vec::new(),
                    saved_snapshot,
                    current_snapshot,
                ));
            }
        }
    }
    reported.insert(key.to_owned(), non_empty);
    notifications
}

pub(crate) fn clear_closed_uri(
    uri: &str,
    reported: &mut FxHashMap<String, Vec<String>>,
) -> Option<Value> {
    diagnostics::clear_reported_uri(uri, reported)
        .then(|| diagnostics::make_publish_raw(uri, Vec::new(), None))
}

fn to_lsp_diagnostic(
    diag: &FileDiagnostic,
    lines: &[&str],
    encoding: PositionEncoding,
    attach_tags: bool,
) -> Diagnostic {
    let start = diagnostics::to_lsp_position(diag.line, diag.column, lines, encoding);
    let end = if diag.end_line == diag.line && diag.end_column == diag.column {
        start
    } else {
        diagnostics::to_lsp_position(diag.end_line, diag.end_column, lines, encoding)
    };
    let severity = match diag.severity {
        Severity::Error => DiagnosticSeverity::ERROR,
        Severity::Warning => DiagnosticSeverity::WARNING,
        Severity::Information => DiagnosticSeverity::INFORMATION,
        Severity::Hint => DiagnosticSeverity::HINT,
    };
    let tags = (attach_tags && diagnostics::is_unnecessary_compiler_code(&diag.code))
        .then(|| vec![DiagnosticTag::UNNECESSARY]);
    Diagnostic {
        range: Range { start, end },
        severity: Some(severity),
        code: Some(NumberOrString::String(diag.code.clone())),
        code_description: None,
        source: Some("narrac".to_owned()),
        message: diag.message.clone(),
        related_information: None,
        tags,
        data: None,
    }
}

fn make_publish(
    uri: &str,
    diagnostics: Vec<Diagnostic>,
    saved_snapshot: Option<&Analysis>,
    current_snapshot: &Analysis,
) -> Value {
    let version = current_snapshot.document(uri).and_then(|cur| {
        let saved = saved_snapshot.and_then(|snap| snap.document(uri))?;
        (cur.version == saved.version && cur.hash == saved.hash).then_some(cur.version)
    });
    diagnostics::make_publish_raw(uri, diagnostics, version)
}
