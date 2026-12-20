//! Target-aware diagnostics driver (`driver/driver.nra` non-build check passes)

use std::fmt::Write as _;

use nox_project::manifest::LoadError;
use nox_project::modules::{Package, entry_module, load};
use nox_syntax::ast::Pos;
use nox_syntax::fixes::Fix;
use nox_syntax::parser::quote_go;

use crate::check::body::check_program_with;
use crate::check::buildconditions::{choose_target, imports_build_module};
use crate::check::check::{CheckError, Checker};
use crate::collections::{Map, Set};
use crate::driver::buildtarget::{
    BuildTarget, create_target, create_unknown_target, describe_target, find_target_row,
    list_targets,
};
use crate::driver::diagnostics::write_diagnostic_json;

/// A diagnostic or load error formatted for `check` text or `--json` output
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    /// Diagnostic code (such as `"E0419"`)
    pub code: String,
    /// Source file path, or empty for fileless diagnostics
    pub file: String,
    /// 1-based line number, or `0` when no source location applies
    pub line: i32,
    /// 1-based column number, or `0` when no source location applies
    pub column: i32,
    /// Human-readable error message
    pub message: String,
    /// Machine-applicable quick fixes attached to the diagnostic
    pub fixes: Vec<Fix>,
}

struct TargetRun {
    name: String,
    debug: bool,
}

/// Formats one diagnostic as `<file>:<line>:<column>: <message>`
#[must_use]
pub fn format_diagnostic(diagnostic: &Diagnostic) -> String {
    if diagnostic.file.is_empty() && diagnostic.line == 0 {
        return diagnostic.message.clone();
    }
    let position = format!("{}:{}", diagnostic.line, diagnostic.column);
    if diagnostic.file.is_empty() {
        format!("{position}: {}", diagnostic.message)
    } else {
        format!("{}:{position}: {}", diagnostic.file, diagnostic.message)
    }
}

/// Formats diagnostics separated by newlines
#[must_use]
pub fn format_diagnostics(diagnostics: &[Diagnostic]) -> String {
    diagnostics
        .iter()
        .map(format_diagnostic)
        .collect::<Vec<_>>()
        .join("\n")
}

/// Formats diagnostics as newline-delimited JSON objects
#[must_use]
pub fn format_diagnostics_json(diagnostics: &[Diagnostic]) -> String {
    let mut lines = String::new();
    for diagnostic in diagnostics {
        let pos = Pos {
            line: diagnostic.line,
            column: diagnostic.column,
        };
        let _ = writeln!(
            lines,
            "{}",
            write_diagnostic_json(
                &diagnostic.file,
                pos,
                &diagnostic.code,
                &diagnostic.message,
                &diagnostic.fixes,
            )
        );
    }
    lines
}

/// Converts package loader errors into [`Diagnostic`] entries
#[must_use]
pub fn convert_load_errors(errors: &[LoadError]) -> Vec<Diagnostic> {
    errors
        .iter()
        .map(|error| {
            let message = if error.file.is_empty() && error.message.starts_with("error ") {
                error.message[6..].to_owned()
            } else {
                error.message.clone()
            };
            Diagnostic {
                code: error.code.clone(),
                file: error.file.clone(),
                line: error.line,
                column: error.column,
                message,
                fixes: error.fixes.clone(),
            }
        })
        .collect()
}

fn convert_check_errors(errors: &[CheckError]) -> Vec<Diagnostic> {
    errors
        .iter()
        .map(|error| Diagnostic {
            code: error.code.clone(),
            file: error.file.clone(),
            line: error.pos.line,
            column: error.pos.column,
            message: error.message.clone(),
            fixes: error.fixes.clone(),
        })
        .collect()
}

/// Checks `package` for `target` through bodies, effects, shared writes, and const eval
///
/// # Errors
/// Returns formatted diagnostics if checking reports any errors
pub fn check_for_target(
    package: &Package,
    target: &BuildTarget,
    interrupt: &dyn Fn(),
) -> Result<Checker, Vec<Diagnostic>> {
    let checker = check_program_with(package, target, interrupt);
    if !checker.errors.is_empty() {
        return Err(convert_check_errors(&checker.errors));
    }
    Ok(checker)
}

/// Checks `package` for `target` and returns diagnostics plus missing binary entries
#[must_use]
pub fn find_target_diagnostics(
    package: &Package,
    target: &BuildTarget,
    interrupt: &dyn Fn(),
) -> Vec<Diagnostic> {
    match check_for_target(package, target, interrupt) {
        Err(diagnostics) => diagnostics,
        Ok(checker) => find_missing_entries(package, &checker),
    }
}

/// Selects the target named by `target_name` when valid, or falls back to host detection
#[must_use]
pub fn choose_named_target(package: &Package, release: bool, target_name: &str) -> BuildTarget {
    if let Some(row) = find_target_row(target_name) {
        if imports_build_module(package) || row.os == "Wasi" {
            return create_target(&row, !release);
        }
        return create_unknown_target(!release);
    }
    choose_target(package, release)
}

/// Loads `path` and returns diagnostics for `target_name`
#[must_use]
pub fn find_path_diagnostics(path: &str, target_name: &str) -> Vec<Diagnostic> {
    let package = match load(path) {
        Ok(package) => package,
        Err(errors) => return convert_load_errors(&errors),
    };
    let target = choose_named_target(&package, false, target_name);
    find_target_diagnostics(&package, &target, &|| {})
}

/// Checks `package` across all relevant targets and deduplicates diagnostics
#[must_use]
pub fn check_every_package_target(package: &Package, interrupt: &dyn Fn()) -> Vec<Diagnostic> {
    let mut targets = vec![choose_target(package, false)];
    if imports_build_module(package) {
        targets = list_targets(true);
        targets.extend(list_targets(false));
    } else if let Some(wasi_row) = find_target_row("Wasi-Wasm32") {
        targets.push(create_target(&wasi_row, true));
    }

    let mut diagnostics = Vec::new();
    let mut seen: Set<String> = Set::default();
    let mut e0991_runs: Map<String, (usize, String, Vec<TargetRun>)> = Map::default();

    for target in &targets {
        let found = find_target_diagnostics(package, target, interrupt);
        let target_name = describe_target(target);
        for diagnostic in found {
            let is_e0991 = diagnostic.code == "E0991";
            let message = if is_e0991 {
                diagnostic
                    .message
                    .replace(&format!("compiled for {target_name};"), "compiled for ;")
            } else {
                diagnostic.message.clone()
            };
            let key = format!(
                "{}:{}:{}:{}:{message}",
                diagnostic.file, diagnostic.line, diagnostic.column, diagnostic.code
            );
            let run = TargetRun {
                name: target_name.clone(),
                debug: target.debug,
            };
            if is_e0991 {
                let entry = e0991_runs.entry(key).or_insert_with(|| {
                    let diag_index = diagnostics.len();
                    diagnostics.push(diagnostic);
                    (diag_index, target_name.clone(), Vec::new())
                });
                entry.2.push(run);
            } else if seen.insert(key) {
                diagnostics.push(diagnostic);
            }
        }
    }

    for (_, (diag_index, first_name, target_runs)) in e0991_runs {
        diagnostics[diag_index].message = diagnostics[diag_index].message.replace(
            &format!("compiled for {first_name};"),
            &format!("compiled for {};", describe_target_runs(&target_runs)),
        );
    }

    sort_diagnostics(&mut diagnostics);
    diagnostics
}

/// Loads `path` and checks it across all relevant targets
#[must_use]
pub fn check_every_target(path: &str) -> Vec<Diagnostic> {
    let package = match load(path) {
        Ok(package) => package,
        Err(errors) => return convert_load_errors(&errors),
    };
    check_every_package_target(&package, &|| {})
}

/// Reports `E0419` diagnostics for binaries whose entry function could not be resolved
#[must_use]
pub fn find_missing_entries(package: &Package, checker: &Checker) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    for binary in &package.binaries {
        let found = checker
            .entries
            .iter()
            .any(|entry| entry.binary == binary.name && entry.func_index >= 0);
        if found {
            continue;
        }
        if package.single {
            let file = package
                .modules
                .last()
                .map_or_else(String::new, |module| module.file.clone());
            diagnostics.push(Diagnostic {
                code: "E0419".to_owned(),
                file,
                line: 0,
                column: 0,
                message:
                    "no entry function; declare `export function run(args: Array<string>): int`"
                        .to_owned(),
                fixes: Vec::new(),
            });
        } else {
            let (module_path, function_name) = entry_module(package, &binary.entry);
            diagnostics.push(Diagnostic {
                code: "E0420".to_owned(),
                file: "narra.toml".to_owned(),
                line: 0,
                column: 0,
                message: format!(
                    "binary {}: no entry function {}; declare `export function {function_name}(args: Array<string>): int` in module {}",
                    quote_go(&binary.name),
                    quote_go(&binary.entry),
                    quote_go(&module_path),
                ),
                fixes: Vec::new(),
            });
        }
    }
    diagnostics
}

fn describe_target_runs(target_runs: &[TargetRun]) -> String {
    let mut names: Vec<&str> = Vec::new();
    for run in target_runs {
        if !names.contains(&run.name.as_str()) {
            names.push(&run.name);
        }
    }
    let mut parts = Vec::with_capacity(names.len());
    for name in names {
        let mut in_debug = false;
        let mut in_release = false;
        for run in target_runs {
            if run.name == name {
                if run.debug {
                    in_debug = true;
                } else {
                    in_release = true;
                }
            }
        }
        if in_debug && in_release {
            parts.push(name.to_owned());
        } else if in_debug {
            parts.push(format!("{name} (debug)"));
        } else {
            parts.push(format!("{name} (release)"));
        }
    }
    parts.join(", ")
}

fn sort_diagnostics(diagnostics: &mut [Diagnostic]) {
    diagnostics.sort_by(|left, right| {
        left.file
            .cmp(&right.file)
            .then_with(|| left.line.cmp(&right.line))
            .then_with(|| left.column.cmp(&right.column))
    });
}
