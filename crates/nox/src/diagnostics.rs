use lsp_types::{Diagnostic, DiagnosticSeverity, DiagnosticTag, NumberOrString, Position, Range};
use nox_db::uri::{self, PositionEncoding};
use nox_db::{Analysis, Cancellable, project};
use nox_lint::{LintDiagnostic, Severity};
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::{Map, Value};

use crate::protocol;

#[derive(Debug, Clone)]
pub(crate) struct DiagTrigger {
    pub(crate) uri: String,
    pub(crate) is_close: bool,
}

pub(crate) struct PublishEntry {
    pub(crate) uri: String,
    pub(crate) diagnostics: Vec<Diagnostic>,
    pub(crate) version: Option<i32>,
}

pub(crate) struct ProgramBatch {
    pub(crate) package_key: String,
    pub(crate) entries: Vec<PublishEntry>,
    pub(crate) non_empty_uris: Vec<String>,
}

pub(crate) struct DiagnosticsUpdate {
    pub(crate) batches: Vec<ProgramBatch>,
    pub(crate) closed_uri: Option<String>,
}

struct Problem {
    file: String,
    start_line: i32,
    start_col: i32,
    end_line: i32,
    end_col: i32,
    severity: DiagnosticSeverity,
    source: &'static str,
    code: String,
    message: String,
    unnecessary: bool,
}

impl Problem {
    fn compiler(file: String, line: i32, column: i32, code: String, message: String) -> Self {
        let unnecessary = is_unnecessary_compiler_code(&code);
        Self {
            file,
            start_line: line,
            start_col: column,
            end_line: line,
            end_col: column,
            severity: DiagnosticSeverity::ERROR,
            source: "narrac",
            code,
            message,
            unnecessary,
        }
    }

    fn lint(file: String, diag: &LintDiagnostic) -> Self {
        let severity = match diag.severity {
            Severity::Error => DiagnosticSeverity::ERROR,
            Severity::Warn | Severity::Off => DiagnosticSeverity::WARNING,
        };
        let message = diag.hint.as_ref().map_or_else(
            || diag.message.clone(),
            |hint| format!("{}\nhint: {hint}", diag.message),
        );
        Self {
            file,
            start_line: diag.pos.line,
            start_col: diag.pos.column,
            end_line: diag.end.line,
            end_col: diag.end.column,
            severity,
            source: "nox",
            code: diag.rule.to_string(),
            message,
            unnecessary: diag.unnecessary,
        }
    }
}

pub(crate) fn compute_diagnostics(
    snapshot: &Analysis,
    triggers: &[DiagTrigger],
    encoding: PositionEncoding,
    serial: bool,
) -> Cancellable<Vec<DiagnosticsUpdate>> {
    let sequential = serial;
    let attach_tags = !serial;
    let mut updates = Vec::with_capacity(triggers.len());
    for trigger in triggers {
        snapshot.check_cancelled()?;
        let Some(path) = uri::uri_to_path(&trigger.uri) else {
            continue;
        };
        let programs: Vec<(String, String)> = project::find_package_directory(&path).map_or_else(
            || vec![(path.clone(), String::new())],
            |dir| {
                project::list_dependent_programs(&dir)
                    .into_iter()
                    .map(|d| (d.clone(), d))
                    .collect()
            },
        );

        let outcomes = if sequential || snapshot.config().trace || programs.len() <= 1 {
            let mut out = Vec::with_capacity(programs.len());
            for (load_path, _) in &programs {
                out.push(snapshot.check_package(load_path)?);
            }
            out
        } else {
            let refs: Vec<&str> = programs.iter().map(|(lp, _)| lp.as_str()).collect();
            snapshot.check_packages(&refs)?
        };

        let mut batches = Vec::with_capacity(programs.len());
        for ((load_path, directory), outcome) in programs.into_iter().zip(outcomes) {
            let mut problems = Vec::new();
            let mut module_files = Vec::new();

            match outcome {
                Err(load_errors) => {
                    let member_names = project::list_member_names(&load_path);
                    for err in load_errors {
                        if project::is_member_file(&member_names, &err.file) {
                            continue;
                        }
                        problems.push(Problem::compiler(
                            err.file,
                            err.line,
                            err.column,
                            err.code,
                            err.message,
                        ));
                    }
                    if !trigger.is_close
                        && let Some(Ok(doc_lints)) = snapshot.lint_document(&trigger.uri)?
                    {
                        for diag in doc_lints.diagnostics.iter() {
                            problems.push(Problem::lint(String::new(), diag));
                        }
                    }
                }
                Ok(pkg_check) => {
                    for module in &pkg_check.package.modules {
                        if !module.path.starts_with("std/")
                            && !project::is_dependency_path(
                                &pkg_check.package.dependency_names,
                                &module.path,
                            )
                        {
                            module_files.push(module.file.clone());
                        }
                    }
                    for err in &pkg_check.errors {
                        if project::is_dependency_path(
                            &pkg_check.package.dependency_names,
                            &err.file,
                        ) {
                            continue;
                        }
                        problems.push(Problem::compiler(
                            err.file.clone(),
                            err.pos.line,
                            err.pos.column,
                            err.code.clone(),
                            err.message.clone(),
                        ));
                    }
                    match snapshot.lint_package(&load_path)? {
                        Ok(pkg_lints) => {
                            for module_lint in &pkg_lints.modules {
                                for diag in module_lint.diagnostics.iter() {
                                    problems.push(Problem::lint(module_lint.file.clone(), diag));
                                }
                            }
                        }
                        Err(lint_errors) => {
                            for err in lint_errors {
                                problems.push(Problem::compiler(
                                    err.file,
                                    err.line,
                                    err.column,
                                    err.code,
                                    err.message,
                                ));
                            }
                        }
                    }
                }
            }

            let mut order = Vec::new();
            let mut seen_uris = FxHashSet::default();
            let mut grouped: FxHashMap<String, Vec<Problem>> = FxHashMap::default();
            for file in &module_files {
                let target = choose_target(&directory, file, &trigger.uri, &path, snapshot);
                if seen_uris.insert(target.0.clone()) {
                    order.push(target);
                }
            }
            for problem in problems {
                let target =
                    choose_target(&directory, &problem.file, &trigger.uri, &path, snapshot);
                if seen_uris.insert(target.0.clone()) {
                    order.push(target.clone());
                }
                grouped.entry(target.0).or_default().push(problem);
            }

            let mut entries = Vec::with_capacity(order.len());
            let mut non_empty_uris = Vec::new();

            for (target_uri, target_path) in order {
                let matching = grouped.remove(&target_uri).unwrap_or_default();
                let diagnostics = if matching.is_empty() {
                    Vec::new()
                } else {
                    let text = snapshot.read_path(&target_path)?.unwrap_or_default();
                    let lines: Vec<&str> = text.split('\n').collect();
                    matching
                        .iter()
                        .map(|problem| make_diagnostic(problem, &lines, encoding, attach_tags))
                        .collect()
                };

                if !diagnostics.is_empty() {
                    non_empty_uris.push(target_uri.clone());
                }
                let version = snapshot.document(&target_uri).map(|doc| doc.version);
                entries.push(PublishEntry {
                    uri: target_uri,
                    diagnostics,
                    version,
                });
            }

            batches.push(ProgramBatch {
                package_key: load_path,
                entries,
                non_empty_uris,
            });
        }

        updates.push(DiagnosticsUpdate {
            batches,
            closed_uri: trigger.is_close.then(|| trigger.uri.clone()),
        });
    }
    Ok(updates)
}

pub(crate) fn apply_diagnostics_updates(
    updates: Vec<DiagnosticsUpdate>,
    reported: &mut FxHashMap<String, Vec<String>>,
    open_version: impl Fn(&str) -> Option<i32>,
) -> Vec<Value> {
    let mut notifications = Vec::new();
    for update in updates {
        for batch in update.batches {
            let mut order_uris = FxHashSet::default();
            for entry in batch.entries {
                order_uris.insert(entry.uri.clone());
                if update.closed_uri.as_deref() == Some(entry.uri.as_str()) {
                    continue;
                }
                notifications.push(make_publish_raw(
                    &entry.uri,
                    entry.diagnostics,
                    entry.version,
                ));
            }
            if let Some(old_uris) = reported.get(&batch.package_key) {
                for old_uri in old_uris {
                    if !order_uris.contains(old_uri)
                        && update.closed_uri.as_deref() != Some(old_uri.as_str())
                    {
                        notifications.push(make_publish_raw(
                            old_uri,
                            Vec::new(),
                            open_version(old_uri),
                        ));
                    }
                }
            }
            reported.insert(batch.package_key, batch.non_empty_uris);
        }
        if let Some(closed_uri) = update.closed_uri {
            notifications.push(make_publish_raw(&closed_uri, Vec::new(), None));
            clear_reported_uri(&closed_uri, reported);
        }
    }
    notifications
}

pub(crate) fn clear_reported_uri(uri: &str, reported: &mut FxHashMap<String, Vec<String>>) -> bool {
    let mut removed = false;
    for uris in reported.values_mut() {
        let before = uris.len();
        uris.retain(|u| u != uri);
        if uris.len() != before {
            removed = true;
        }
    }
    removed
}

fn choose_target(
    directory: &str,
    file: &str,
    trigger_uri: &str,
    trigger_path: &str,
    snapshot: &Analysis,
) -> (String, String) {
    if directory.is_empty() || file.is_empty() {
        return (trigger_uri.to_owned(), trigger_path.to_owned());
    }
    let file_path = format!("{directory}/{file}");
    let uri = snapshot
        .document_by_path(&file_path)
        .map_or_else(|| uri::path_to_uri(&file_path), |doc| doc.uri.clone());
    (uri, file_path)
}

pub(crate) fn is_unnecessary_compiler_code(code: &str) -> bool {
    matches!(code, "E0921" | "E0922" | "E0946" | "E0947" | "E1500")
}

fn make_diagnostic(
    problem: &Problem,
    lines: &[&str],
    encoding: PositionEncoding,
    attach_tags: bool,
) -> Diagnostic {
    let start_line_1 = u32::try_from(problem.start_line).unwrap_or(0);
    let start_col_1 = u32::try_from(problem.start_col).unwrap_or(0);
    let start = to_lsp_position(start_line_1, start_col_1, lines, encoding);
    let end = if problem.end_line == problem.start_line && problem.end_col == problem.start_col {
        start
    } else {
        let end_line_1 = u32::try_from(problem.end_line).unwrap_or(0);
        let end_col_1 = u32::try_from(problem.end_col).unwrap_or(0);
        to_lsp_position(end_line_1, end_col_1, lines, encoding)
    };
    let code = if problem.code.is_empty() {
        "E0000".to_owned()
    } else {
        problem.code.clone()
    };
    let tags = (attach_tags && problem.unnecessary).then(|| vec![DiagnosticTag::UNNECESSARY]);
    Diagnostic {
        range: Range { start, end },
        severity: Some(problem.severity),
        code: Some(NumberOrString::String(code)),
        code_description: None,
        source: Some(problem.source.to_owned()),
        message: problem.message.clone(),
        related_information: None,
        tags,
        data: None,
    }
}

pub(crate) fn to_lsp_position(
    line_1based: u32,
    col_1based: u32,
    lines: &[&str],
    encoding: PositionEncoding,
) -> Position {
    if line_1based < 1 {
        return Position {
            line: 0,
            character: 0,
        };
    }
    let line = line_1based - 1;
    let character = if col_1based > 1 {
        let line_text = lines.get(line as usize).copied().unwrap_or("");
        uri::count_units(line_text, (col_1based - 1) as usize, encoding)
    } else {
        0
    };
    Position { line, character }
}

pub(crate) fn make_publish_raw(
    uri: &str,
    diagnostics: Vec<Diagnostic>,
    version: Option<i32>,
) -> Value {
    let mut params = Map::new();
    params.insert("uri".to_owned(), Value::String(uri.to_owned()));
    if let Some(ver) = version {
        params.insert("version".to_owned(), Value::from(ver));
    }
    params.insert(
        "diagnostics".to_owned(),
        serde_json::to_value(diagnostics).unwrap_or_else(|_| Value::Array(Vec::new())),
    );
    protocol::make_notification("textDocument/publishDiagnostics", Value::Object(params))
}
