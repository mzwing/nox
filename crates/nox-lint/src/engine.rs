//! Main linting entrypoints and autofix application

use nox_check::check::analysis::effects::EffectState;
use nox_check::check::check::Checker;
use nox_project::modules::{ParsedSource, SourceModule};
use nox_syntax::ast::Pos;
use nox_syntax::line_index::LineIndex;
use smol_str::SmolStr;

use crate::config::{
    AST_RULES_MASK, FixFilter, LintCategory, LintConfig, SEMANTIC_RULES_MASK, Severity,
};
use crate::directives;
use crate::rules::{AstLintContext, LintFix, SemanticContext, ast_rules};

/// Final lint diagnostic emitted after configuration overrides and directive filtering
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LintDiagnostic {
    /// Canonical rule name that produced this diagnostic
    pub rule: SmolStr,
    /// Rule category looked up from the rule catalog
    pub category: LintCategory,
    /// Effective severity after config and override resolution
    pub severity: Severity,
    /// 1-based inclusive start position
    pub pos: Pos,
    /// 1-based exclusive end position
    pub end: Pos,
    /// Human-readable diagnostic summary
    pub message: String,
    /// Optional remediation hint shown alongside the diagnostic
    pub hint: Option<String>,
    /// Whether the flagged code is unnecessary (for editor fade-out hints)
    pub unnecessary: bool,
    /// Optional autofix attached to this diagnostic
    pub fix: Option<LintFix>,
}

/// Lints a standalone parsed source using AST, directive, and AST-only semantic rules
#[must_use]
pub fn lint_file(
    parsed: &ParsedSource,
    rel_path: &str,
    config: &LintConfig,
) -> Vec<LintDiagnostic> {
    if !config.enable || config.is_ignored(rel_path) {
        return Vec::new();
    }
    run_lint(parsed, rel_path, config, None)
}

/// Lints one module using type-aware semantic analysis when `config.type_aware` is enabled
#[must_use]
pub fn lint_module(
    checker: &Checker,
    effects: &EffectState,
    module: &SourceModule,
    config: &LintConfig,
) -> Vec<LintDiagnostic> {
    if !config.enable || module.path.starts_with("std/") || config.is_ignored(&module.file) {
        return Vec::new();
    }
    let semantic = config.type_aware.then_some(SemanticContext {
        checker,
        effects,
        module,
    });
    run_lint(&module.parsed, &module.file, config, semantic)
}

fn run_lint(
    parsed: &ParsedSource,
    rel_path: &str,
    config: &LintConfig,
    semantic: Option<SemanticContext<'_>>,
) -> Vec<LintDiagnostic> {
    let (mask, severities) = config.resolved_rules(rel_path);
    if mask == 0 {
        return Vec::new();
    }
    let line_index = parsed.line_index();
    let user_line_count = i32::try_from(line_index.line_count()).unwrap_or(i32::MAX);
    let ctx = AstLintContext {
        file: &parsed.ast,
        text: &parsed.text,
        tokens: &parsed.tokens,
        comments: parsed.comments(),
        line_index,
        file_path: rel_path,
        user_line_count,
    };
    let raw = if (mask & (AST_RULES_MASK | SEMANTIC_RULES_MASK)) == 0 {
        Vec::new()
    } else {
        ast_rules::check_with_mask(&ctx, semantic, mask)
    };
    directives::apply_directives(&ctx, mask, &severities, raw)
}

/// Applies non-overlapping fixes matching `filter` in one pass, returning updated source and fix count
#[must_use]
pub fn apply_fixes(
    text: &str,
    diagnostics: &[LintDiagnostic],
    filter: FixFilter,
) -> (String, usize) {
    let line_index = LineIndex::new(text);
    let mut selected: Vec<(&LintFix, usize, usize)> = Vec::new();
    for diagnostic in diagnostics {
        let Some(fix) = &diagnostic.fix else {
            continue;
        };
        if !filter.allows(fix.kind) || fix.edits.is_empty() {
            continue;
        }
        let mut min_start = usize::MAX;
        let mut max_end = 0_usize;
        for edit in &fix.edits {
            let start = line_index.pos_to_offset(text, edit.start);
            let end = line_index.pos_to_offset(text, edit.end).max(start);
            min_start = min_start.min(start);
            max_end = max_end.max(end);
        }
        selected.push((fix, min_start, max_end));
    }
    selected.sort_by(|left, right| {
        left.1
            .cmp(&right.1)
            .then_with(|| left.0.kind.cmp(&right.0.kind))
            .then_with(|| left.2.cmp(&right.2))
    });

    let mut chosen_edits: Vec<(usize, usize, &str)> = Vec::new();
    let mut applied_count = 0_usize;
    let mut cursor = 0_usize;
    for (fix, min_start, _) in selected {
        let mut ordered_fix_edits: Vec<(usize, usize, &str)> = fix
            .edits
            .iter()
            .map(|edit| {
                let start = line_index.pos_to_offset(text, edit.start);
                let end = line_index.pos_to_offset(text, edit.end).max(start);
                (start, end, edit.text.as_str())
            })
            .collect();
        ordered_fix_edits.sort_by_key(|&(start, end, _)| (start, end));
        let overlaps_internal = ordered_fix_edits
            .windows(2)
            .any(|pair| pair[0].1 > pair[1].0);
        if overlaps_internal || min_start < cursor {
            continue;
        }
        let fix_max_end = ordered_fix_edits
            .iter()
            .map(|&(_, end, _)| end)
            .max()
            .unwrap_or(min_start);
        cursor = fix_max_end;
        applied_count += 1;
        chosen_edits.extend(ordered_fix_edits);
    }
    if applied_count == 0 {
        return (text.to_owned(), 0);
    }

    chosen_edits.sort_by(|left, right| right.0.cmp(&left.0).then_with(|| right.1.cmp(&left.1)));
    let mut updated = text.to_owned();
    for (start, end, replacement) in chosen_edits {
        updated.replace_range(start..end, replacement);
    }
    (updated, applied_count)
}

/// Repeatedly runs `lint_fn` and applies fixes until convergence or `max_passes`
#[must_use]
pub fn apply_convergent_fixes(
    initial_text: &str,
    filter: FixFilter,
    max_passes: usize,
    mut lint_fn: impl FnMut(&str) -> Vec<LintDiagnostic>,
) -> (String, usize) {
    let mut current = initial_text.to_owned();
    let mut total_applied = 0_usize;
    for _ in 0..max_passes {
        let diags = lint_fn(&current);
        let (next, applied) = apply_fixes(&current, &diags, filter);
        if applied == 0 || next == current {
            break;
        }
        current = next;
        total_applied += applied;
    }
    (current, total_applied)
}
