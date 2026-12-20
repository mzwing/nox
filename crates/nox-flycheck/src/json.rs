use std::path::{Path, PathBuf};

use serde::Deserialize;

use crate::CheckSpec;

/// Diagnostic severity parsed from `narrac check --json`
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    /// Fatal or regular compiler error
    Error,
    /// Non-fatal compiler warning
    Warning,
    /// Informational diagnostic
    Information,
    /// Subtle editor hint
    Hint,
}

/// 1-based line and character column range emitted by `narrac check --json`
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
pub struct JsonRange {
    /// Start `[line, column]` pair (1-based)
    pub start: [u32; 2],
    /// End `[line, column]` pair (1-based)
    pub end: [u32; 2],
}

/// Single text edit inside a diagnostic fix
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
pub struct JsonEdit {
    /// File path reported by the compiler for this edit
    pub file: String,
    /// Span replaced by `text`
    pub range: JsonRange,
    /// Replacement text inserted over `range`
    pub text: String,
}

/// Quick fix attached to a compiler diagnostic
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
pub struct JsonFix {
    /// User-facing fix label
    pub title: String,
    /// Text edits that apply the fix
    #[serde(default)]
    pub edits: Vec<JsonEdit>,
}

/// Raw NDJSON diagnostic line produced by `narrac check --json`
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
pub struct JsonDiagnostic {
    /// Diagnostic code such as `"E0203"`, or empty when unset
    pub code: String,
    /// Raw severity string from `narrac`
    pub severity: String,
    /// Diagnostic message text
    pub message: String,
    /// Reported file path, or empty when omitted
    pub file: String,
    /// 1-based source range
    pub range: JsonRange,
    /// Optional quick fixes suggested by `narrac`
    #[serde(default)]
    pub fixes: Vec<JsonFix>,
}

/// Normalized diagnostic with a resolved filesystem path
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FileDiagnostic {
    /// Resolved filesystem path for the diagnostic
    pub path: PathBuf,
    /// 1-based start line
    pub line: u32,
    /// 1-based start column
    pub column: u32,
    /// 1-based end line
    pub end_line: u32,
    /// 1-based end column
    pub end_column: u32,
    /// Diagnostic code (defaults to `"E0000"` when empty)
    pub code: String,
    /// Diagnostic message text
    pub message: String,
    /// Normalized severity level
    pub severity: Severity,
}

/// Parse NDJSON output from `narrac check --json`
///
/// # Errors
/// Returns an error if any non-empty line fails JSON decoding
pub fn parse_json_lines(stdout: &str) -> Result<Vec<JsonDiagnostic>, String> {
    let mut diagnostics = Vec::new();
    for line in stdout.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let diag = serde_json::from_str::<JsonDiagnostic>(trimmed)
            .map_err(|err| format!("invalid flycheck json line: {err}"))?;
        diagnostics.push(diag);
    }
    Ok(diagnostics)
}

pub(crate) fn convert_diagnostics(
    raw: Vec<JsonDiagnostic>,
    spec: &CheckSpec,
) -> Vec<FileDiagnostic> {
    raw.into_iter()
        .filter_map(|diag| {
            let path = resolve_diagnostic_path(&diag.file, spec)?;
            let code = if diag.code.is_empty() {
                "E0000".to_owned()
            } else {
                diag.code
            };
            let severity = match diag.severity.as_str() {
                "warning" => Severity::Warning,
                "info" | "information" => Severity::Information,
                "hint" => Severity::Hint,
                _ => Severity::Error,
            };
            Some(FileDiagnostic {
                path,
                line: diag.range.start[0],
                column: diag.range.start[1],
                end_line: diag.range.end[0],
                end_column: diag.range.end[1],
                code,
                message: diag.message,
                severity,
            })
        })
        .collect()
}

fn resolve_diagnostic_path(raw_file: &str, spec: &CheckSpec) -> Option<PathBuf> {
    if raw_file.is_empty() {
        return spec.fallback_path.clone();
    }
    let path = Path::new(raw_file);
    if path.is_absolute() {
        return Some(path.to_path_buf());
    }
    if spec.is_single_file {
        return Some(spec.target.clone());
    }
    // Dependency diagnostics use `<dep>/src/...` and stay hidden from package diagnostics
    if raw_file == "narra.toml"
        || raw_file == "narra.lock"
        || raw_file.starts_with("src/")
        || raw_file.starts_with("src\\")
    {
        return Some(spec.base_dir.join(path));
    }
    None
}
