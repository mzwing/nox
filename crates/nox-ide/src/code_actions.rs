//! Quick-fix, `source.fixAll`, and `source.organizeImports` code actions (`textDocument/codeAction`) for Narra

use std::collections::HashMap;
use std::path::Path;

use lsp_types::{
    CodeAction, CodeActionKind, Diagnostic, DiagnosticSeverity, DiagnosticTag, NumberOrString,
    Position, Range, TextEdit, Uri, WorkspaceEdit,
};
use nox_db::{Analysis, Cancellable, DocumentLints, project, uri};
use nox_fmt::LineEdit;
use nox_lint::{FixKind, LintDiagnostic, Severity};
use nox_syntax::ast::Pos;
use nox_syntax::fixes::Fix;
use nox_syntax::line_index::{LineIndex, PositionEncoding};

use crate::convert;

const FIX_ALL_KIND: &str = "source.fixAll.nox";
const ORGANIZE_IMPORTS_KIND: &str = "source.organizeImports.nox";

fn ranges_intersect(left: Range, right: Range) -> bool {
    left.start <= right.end && right.start <= left.end
}

fn error_touches_range(diag_range: Range, edits: &[TextEdit], range: Range) -> bool {
    ranges_intersect(range, diag_range)
        || edits.iter().any(|edit| ranges_intersect(range, edit.range))
}

fn kind_matches(requested: &CodeActionKind, candidate: &CodeActionKind) -> bool {
    let req = requested.as_str();
    let cand = candidate.as_str();
    cand == req
        || cand
            .strip_prefix(req)
            .is_some_and(|rest| rest.starts_with('.'))
}

fn kind_requested(only: Option<&[CodeActionKind]>, candidate: &CodeActionKind) -> bool {
    only.is_none_or(|wanted| wanted.iter().any(|req| kind_matches(req, candidate)))
}

fn single_file_workspace_edit(parsed_uri: &Uri, edits: Vec<TextEdit>) -> WorkspaceEdit {
    #[expect(
        clippy::mutable_key_type,
        reason = "lsp_types::WorkspaceEdit::changes keys on lsp_types::Uri"
    )]
    let mut changes = HashMap::new();
    changes.insert(parsed_uri.clone(), edits);
    WorkspaceEdit {
        changes: Some(changes),
        ..WorkspaceEdit::default()
    }
}

fn line_edit_offset(index: &LineIndex, text: &str, line: u32, byte_col: usize) -> usize {
    let line_idx = line as usize;
    let base = if line_idx < index.line_count() {
        index.line_range(line_idx).start
    } else {
        text.len()
    };
    (base + byte_col).min(text.len())
}

fn line_edits_to_text_edits(
    text: &str,
    index: &LineIndex,
    edits: &[LineEdit],
    encoding: PositionEncoding,
) -> Vec<TextEdit> {
    edits
        .iter()
        .map(|edit| {
            let start_off = line_edit_offset(index, text, edit.start_line, edit.start_col);
            let end_off = line_edit_offset(index, text, edit.end_line, edit.end_col);
            let (sl, sc) = index.offset_to_lsp(text, start_off, encoding);
            let (el, ec) = index.offset_to_lsp(text, end_off, encoding);
            TextEdit {
                range: Range::new(Position::new(sl, sc), Position::new(el, ec)),
                new_text: edit.new_text.clone(),
            }
        })
        .collect()
}

fn lint_to_lsp_diagnostic(
    text: &str,
    index: &LineIndex,
    diag: &LintDiagnostic,
    encoding: PositionEncoding,
) -> Diagnostic {
    let range = convert::to_lsp_range(index, text, diag.pos, diag.end, encoding);
    let severity = Some(match diag.severity {
        Severity::Error => DiagnosticSeverity::ERROR,
        Severity::Warn | Severity::Off => DiagnosticSeverity::WARNING,
    });
    let message = diag.hint.as_ref().map_or_else(
        || diag.message.clone(),
        |hint| format!("{}\nhint: {hint}", diag.message),
    );
    Diagnostic {
        range,
        severity,
        code: Some(NumberOrString::String(diag.rule.to_string())),
        source: Some("nox".to_owned()),
        message,
        tags: diag.unnecessary.then(|| vec![DiagnosticTag::UNNECESSARY]),
        ..Diagnostic::default()
    }
}

/// Returns code actions in `uri` intersecting `range` without `context.only` filtering
///
/// # Errors
/// Returns [`nox_db::Cancelled`] if a newer edit superseded `analysis`
pub fn code_actions(
    analysis: &Analysis,
    uri: &str,
    range: Range,
    encoding: PositionEncoding,
) -> Cancellable<Vec<CodeAction>> {
    code_actions_for_kinds(analysis, uri, range, None, encoding)
}

/// Returns quick-fix, `source.fixAll.nox`, and `source.organizeImports.nox` actions filtered by `only`
///
/// # Errors
/// Returns [`nox_db::Cancelled`] if a newer edit superseded `analysis`
pub fn code_actions_for_kinds(
    analysis: &Analysis,
    uri: &str,
    range: Range,
    only: Option<&[CodeActionKind]>,
    encoding: PositionEncoding,
) -> Cancellable<Vec<CodeAction>> {
    let Some(syntax) = analysis.parse_document(uri)? else {
        return Ok(Vec::new());
    };
    let Some(parsed_uri) = uri.parse::<Uri>().ok() else {
        return Ok(Vec::new());
    };

    let fix_all_kind = CodeActionKind::new(FIX_ALL_KIND);
    let organize_kind = CodeActionKind::new(ORGANIZE_IMPORTS_KIND);
    let want_quickfix = kind_requested(only, &CodeActionKind::QUICKFIX);
    let want_fix_all = kind_requested(only, &fix_all_kind);
    let want_organize = kind_requested(only, &organize_kind);
    if !want_quickfix && !want_fix_all && !want_organize {
        return Ok(Vec::new());
    }

    let mut actions = Vec::new();
    let path = uri::uri_to_path(uri);

    if want_quickfix {
        if let Err(diag) = &syntax.parsed
            && !diag.fixes.is_empty()
        {
            actions.extend(collect_fix_actions(
                &syntax.text,
                &syntax.line_index,
                &parsed_uri,
                range,
                encoding,
                std::iter::once((diag.pos, diag.fixes.as_slice())),
            ));
        }

        if let Some(path) = path.as_deref()
            && let Some(checked) = analysis.check_document_package(uri)?
        {
            match checked {
                Ok(pkg_check) => {
                    let file = pkg_check
                        .package
                        .modules
                        .iter()
                        .find(|m| m.source == path)
                        .map(|m| m.file.as_str());
                    if let Some(module_file) = file {
                        let matching = pkg_check
                            .errors
                            .iter()
                            .filter(|err| err.file == module_file && !err.fixes.is_empty())
                            .map(|err| (err.pos, err.fixes.as_slice()));
                        actions.extend(collect_fix_actions(
                            &syntax.text,
                            &syntax.line_index,
                            &parsed_uri,
                            range,
                            encoding,
                            matching,
                        ));
                    }
                }
                Err(load_errors) => {
                    let matching = load_errors
                        .iter()
                        .filter(|err| {
                            !err.fixes.is_empty()
                                && (err.file == path
                                    || path.ends_with(&format!("/{}", err.file))
                                    || err.file.is_empty())
                        })
                        .map(|err| {
                            (
                                Pos {
                                    line: err.line,
                                    column: err.column,
                                },
                                err.fixes.as_slice(),
                            )
                        });
                    actions.extend(collect_fix_actions(
                        &syntax.text,
                        &syntax.line_index,
                        &parsed_uri,
                        range,
                        encoding,
                        matching,
                    ));
                }
            }
        }
    }

    if (want_quickfix || want_fix_all)
        && let Some(Ok(doc_lints)) = analysis.lint_document(uri)?
    {
        if want_quickfix {
            collect_lint_quickfixes(
                &syntax.text,
                &syntax.line_index,
                &parsed_uri,
                range,
                encoding,
                &doc_lints,
                &mut actions,
            );
        }
        if want_fix_all
            && let Some(action) = build_fix_all_action(
                &syntax.text,
                &syntax.line_index,
                &parsed_uri,
                encoding,
                &doc_lints,
            )
        {
            actions.push(action);
        }
    }

    if want_organize
        && let Some(action) = build_organize_imports_action(
            &syntax.text,
            &syntax.line_index,
            &parsed_uri,
            path.as_deref(),
            encoding,
        )
    {
        actions.push(action);
    }

    analysis.check_cancelled()?;
    Ok(actions)
}

fn collect_lint_quickfixes(
    text: &str,
    index: &LineIndex,
    parsed_uri: &Uri,
    range: Range,
    encoding: PositionEncoding,
    doc_lints: &DocumentLints,
    actions: &mut Vec<CodeAction>,
) {
    let filter = doc_lints.config.fix_kind;
    for diag in doc_lints.diagnostics.iter() {
        let Some(fix) = &diag.fix else {
            continue;
        };
        if !filter.allows(fix.kind) || fix.edits.is_empty() {
            continue;
        }
        let text_edits: Vec<TextEdit> = fix
            .edits
            .iter()
            .map(|edit| TextEdit {
                range: convert::to_lsp_range(index, text, edit.start, edit.end, encoding),
                new_text: edit.text.clone(),
            })
            .collect();
        let lsp_diag = lint_to_lsp_diagnostic(text, index, diag, encoding);
        if !error_touches_range(lsp_diag.range, &text_edits, range) {
            continue;
        }
        actions.push(CodeAction {
            title: fix.title.clone(),
            kind: Some(CodeActionKind::QUICKFIX),
            diagnostics: Some(vec![lsp_diag]),
            edit: Some(single_file_workspace_edit(parsed_uri, text_edits)),
            is_preferred: (fix.kind == FixKind::SafeFix).then_some(true),
            ..CodeAction::default()
        });
    }
}

#[derive(Clone, Copy)]
struct SourceActionMeta {
    title: &'static str,
    kind: &'static str,
    is_preferred: Option<bool>,
}

fn build_diff_workspace_action(
    text: &str,
    updated: &str,
    index: &LineIndex,
    parsed_uri: &Uri,
    encoding: PositionEncoding,
    meta: SourceActionMeta,
) -> Option<CodeAction> {
    let line_edits = nox_fmt::diff_line_edits(text, updated);
    if line_edits.is_empty() {
        return None;
    }
    let edits = line_edits_to_text_edits(text, index, &line_edits, encoding);
    Some(CodeAction {
        title: meta.title.to_owned(),
        kind: Some(CodeActionKind::new(meta.kind)),
        edit: Some(single_file_workspace_edit(parsed_uri, edits)),
        is_preferred: meta.is_preferred,
        ..CodeAction::default()
    })
}

fn build_fix_all_action(
    text: &str,
    index: &LineIndex,
    parsed_uri: &Uri,
    encoding: PositionEncoding,
    doc_lints: &DocumentLints,
) -> Option<CodeAction> {
    if !doc_lints.config.enable {
        return None;
    }
    let (updated, applied) =
        nox_lint::apply_fixes(text, &doc_lints.diagnostics, doc_lints.config.fix_kind);
    if applied == 0 || updated == text {
        return None;
    }
    build_diff_workspace_action(
        text,
        &updated,
        index,
        parsed_uri,
        encoding,
        SourceActionMeta {
            title: "Fix all auto-fixable Narra lint issues",
            kind: FIX_ALL_KIND,
            is_preferred: Some(true),
        },
    )
}

fn build_organize_imports_action(
    text: &str,
    index: &LineIndex,
    parsed_uri: &Uri,
    path: Option<&str>,
    encoding: PositionEncoding,
) -> Option<CodeAction> {
    let dir = path
        .and_then(|p| Path::new(p).parent())
        .map(|p| p.to_string_lossy().into_owned())
        .filter(|d| !d.is_empty())
        .unwrap_or_else(|| ".".to_owned());
    let (fmt_config, _) =
        nox_fmt::find_config_with_dir(&dir, |d| project::find_workspace(d).map(|w| w.root))
            .unwrap_or_default();
    let organized = nox_fmt::organize_imports(text, fmt_config).ok()?;
    let unchanged = if text.contains('\r') {
        organized == text.replace("\r\n", "\n")
    } else {
        organized == text
    };
    if unchanged {
        return None;
    }
    build_diff_workspace_action(
        text,
        &organized,
        index,
        parsed_uri,
        encoding,
        SourceActionMeta {
            title: "Organize imports",
            kind: ORGANIZE_IMPORTS_KIND,
            is_preferred: None,
        },
    )
}

fn collect_fix_actions<'a>(
    text: &str,
    index: &LineIndex,
    parsed_uri: &Uri,
    range: Range,
    encoding: PositionEncoding,
    diagnostics: impl Iterator<Item = (Pos, &'a [Fix])>,
) -> Vec<CodeAction> {
    let mut actions = Vec::new();
    for (pos, fixes) in diagnostics {
        let error_pos = convert::to_lsp_position(index, text, pos, encoding);
        for fix in fixes {
            if fix.edits.is_empty() {
                continue;
            }
            let text_edits: Vec<TextEdit> = fix
                .edits
                .iter()
                .map(|edit| TextEdit {
                    range: convert::to_lsp_range(index, text, edit.start, edit.end, encoding),
                    new_text: edit.text.clone(),
                })
                .collect();
            if !error_touches_range(Range::new(error_pos, error_pos), &text_edits, range) {
                continue;
            }
            actions.push(CodeAction {
                title: fix.title.clone(),
                kind: Some(CodeActionKind::QUICKFIX),
                edit: Some(single_file_workspace_edit(parsed_uri, text_edits)),
                ..CodeAction::default()
            });
        }
    }
    actions
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;
    use std::time::{SystemTime, UNIX_EPOCH};

    use lsp_types::{CodeActionKind, Position, Range, TextEdit, Uri};
    use nox_check::check::check::CheckError;
    use nox_db::{AnalysisHost, Cancelled, LintConfigOverride, uri};
    use nox_lint::FixFilter;
    use nox_syntax::ast::Pos;
    use nox_syntax::fixes;
    use nox_syntax::line_index::{LineIndex, PositionEncoding};

    use super::{code_actions, code_actions_for_kinds, collect_fix_actions};

    fn code_actions_from_errors(
        text: &str,
        uri: &str,
        errors: &[CheckError],
        range: Range,
        encoding: PositionEncoding,
    ) -> Vec<lsp_types::CodeAction> {
        let Ok(parsed_uri) = uri.parse::<Uri>() else {
            return Vec::new();
        };
        let index = LineIndex::new(text);
        collect_fix_actions(
            text,
            &index,
            &parsed_uri,
            range,
            encoding,
            errors
                .iter()
                .filter(|err| !err.fixes.is_empty())
                .map(|err| (err.pos, err.fixes.as_slice())),
        )
    }

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(name: &str) -> Self {
            let stamp = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .expect("clock after epoch")
                .as_nanos();
            let dir = std::env::temp_dir()
                .join(format!("nox-ide-ca-{name}-{}-{stamp}", std::process::id()));
            fs::create_dir_all(&dir).expect("create temp dir");
            Self(dir)
        }

        fn write(&self, rel: &str, text: &str) -> String {
            let full = self.0.join(rel);
            if let Some(parent) = full.parent() {
                fs::create_dir_all(parent).expect("create parent");
            }
            fs::write(&full, text).expect("write file");
            full.to_string_lossy().into_owned()
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            drop(fs::remove_dir_all(&self.0));
        }
    }

    fn apply_text_edits(text: &str, edits: &[TextEdit]) -> String {
        let index = LineIndex::new(text);
        let mut byte_edits: Vec<(usize, usize, &str)> = edits
            .iter()
            .map(|edit| {
                let start = index.lsp_to_offset(
                    text,
                    edit.range.start.line,
                    edit.range.start.character,
                    PositionEncoding::Utf16,
                );
                let end = index.lsp_to_offset(
                    text,
                    edit.range.end.line,
                    edit.range.end.character,
                    PositionEncoding::Utf16,
                );
                (start, end, edit.new_text.as_str())
            })
            .collect();
        byte_edits.sort_by(|left, right| right.0.cmp(&left.0).then_with(|| right.1.cmp(&left.1)));
        let mut updated = text.to_owned();
        for (start, end, new_text) in byte_edits {
            updated.replace_range(start..end, new_text);
        }
        updated
    }

    fn edits_for<'a>(action: &'a lsp_types::CodeAction, uri: &Uri) -> &'a [TextEdit] {
        action
            .edit
            .as_ref()
            .and_then(|edit| edit.changes.as_ref())
            .and_then(|changes| changes.get(uri))
            .expect("action edits")
    }

    fn make_error(pos: Pos, fixes: Vec<fixes::Fix>) -> CheckError {
        CheckError {
            code: String::from("E0001"),
            file: String::from("main.nra"),
            pos,
            message: String::from("syntax fix"),
            fixes,
        }
    }

    #[test]
    fn converts_multi_edit_fixes_and_filters_by_range_with_utf16_positions() {
        // Emoji before `'hi'` is 1 Narra column but 2 UTF-16 code units
        let source = "const s = \"😀\" + 'hi'\nlet x = 1;\n";
        let quote_error = make_error(
            Pos {
                line: 1,
                column: 18,
            },
            fixes::build_quote_fix(
                Pos {
                    line: 1,
                    column: 18,
                },
                Pos {
                    line: 1,
                    column: 21,
                },
                "hi",
            ),
        );
        let semi_error = make_error(
            Pos {
                line: 2,
                column: 10,
            },
            fixes::build_remove_semicolon_fix(Pos {
                line: 2,
                column: 10,
            }),
        );
        let no_fix_error = make_error(
            Pos {
                line: 1,
                column: 22,
            },
            Vec::new(),
        );
        let errors = [quote_error, semi_error, no_fix_error];

        // Request on line 0 near the closing single quote matches only the quote fix
        let line0_actions = code_actions_from_errors(
            source,
            "file:///tmp/main.nra",
            &errors,
            Range::new(Position::new(0, 21), Position::new(0, 22)),
            PositionEncoding::Utf16,
        );
        assert_eq!(line0_actions.len(), 1);
        assert_eq!(line0_actions[0].title, "use double quotes");
        assert_eq!(line0_actions[0].kind, Some(CodeActionKind::QUICKFIX));
        let uri: Uri = "file:///tmp/main.nra".parse().expect("valid uri");
        let edits = line0_actions[0]
            .edit
            .as_ref()
            .and_then(|edit| edit.changes.as_ref())
            .and_then(|changes| changes.get(&uri))
            .expect("edits for uri");
        assert_eq!(edits.len(), 2);
        assert_eq!(
            edits[0].range,
            Range::new(Position::new(0, 18), Position::new(0, 19))
        );
        assert_eq!(edits[0].new_text, "\"");
        assert_eq!(
            edits[1].range,
            Range::new(Position::new(0, 21), Position::new(0, 22))
        );
        assert_eq!(edits[1].new_text, "\"");

        // Line 1 matches only the semicolon removal fix
        let line1_actions = code_actions_from_errors(
            source,
            "file:///tmp/main.nra",
            &errors,
            Range::new(Position::new(1, 9), Position::new(1, 9)),
            PositionEncoding::Utf16,
        );
        assert_eq!(line1_actions.len(), 1);
        assert_eq!(line1_actions[0].title, "remove the semicolon");
        let semi_edits = line1_actions[0]
            .edit
            .as_ref()
            .and_then(|edit| edit.changes.as_ref())
            .and_then(|changes| changes.get(&uri))
            .expect("semicolon edits");
        assert_eq!(semi_edits.len(), 1);
        assert_eq!(
            semi_edits[0].range,
            Range::new(Position::new(1, 9), Position::new(1, 10))
        );
        assert_eq!(semi_edits[0].new_text, "");
    }

    #[test]
    fn converts_zero_width_insert_fix_at_cursor() {
        let source = "const v = Some(1)\n";
        let error = make_error(
            Pos {
                line: 1,
                column: 11,
            },
            vec![fixes::build_qualify_fix(
                Pos {
                    line: 1,
                    column: 11,
                },
                "Option",
            )],
        );

        let actions = code_actions_from_errors(
            source,
            "file:///tmp/main.nra",
            &[error],
            Range::new(Position::new(0, 10), Position::new(0, 10)),
            PositionEncoding::Utf16,
        );
        assert_eq!(actions.len(), 1);
        assert_eq!(actions[0].title, "qualify the constructor with Option");
        let uri: Uri = "file:///tmp/main.nra".parse().expect("valid uri");
        let edits = actions[0]
            .edit
            .as_ref()
            .and_then(|edit| edit.changes.as_ref())
            .and_then(|changes| changes.get(&uri))
            .expect("qualify edits");
        assert_eq!(
            edits[0].range,
            Range::new(Position::new(0, 10), Position::new(0, 10))
        );
        assert_eq!(edits[0].new_text, "Option.");
    }

    #[test]
    fn lint_quickfixes_respect_fix_kind_preferred_flag_and_diagnostics() {
        let pkg = TempDir::new("fixkind");
        pkg.write("narra.toml", "[package]\nname = \"app\"\n");
        let source = "export function check(x: int): string {\n  if (1 == x) {\n    return \"hi ${x}\"\n  }\n  return \"ok\"\n}\n";
        let main_path = pkg.write("src/main.nra", source);
        let uri_str = uri::path_to_uri(&main_path);
        let full_range = Range::new(Position::new(0, 0), Position::new(5, 0));

        let mut host = AnalysisHost::new();
        host.open_document(&uri_str, 1, source);

        // Default SafeFix emits yoda (preferred + attached diagnostic) and hides Suggestion
        let safe_actions = code_actions(
            &host.snapshot(),
            &uri_str,
            full_range,
            PositionEncoding::Utf16,
        )
        .expect("not cancelled");
        let yoda = safe_actions
            .iter()
            .find(|a| {
                a.title.contains("flip")
                    || a.diagnostics.as_ref().is_some_and(|d| {
                        d.iter().any(|item| {
                            item.code == Some(lsp_types::NumberOrString::String("yoda".to_owned()))
                        })
                    })
            })
            .expect("yoda quickfix present");
        assert_eq!(yoda.is_preferred, Some(true), "SafeFix marked preferred");
        let attached = yoda.diagnostics.as_ref().expect("attached diagnostics");
        assert_eq!(attached[0].source.as_deref(), Some("nox"));
        assert!(
            !safe_actions.iter().any(|a| {
                a.diagnostics.as_ref().is_some_and(|d| {
                    d.iter().any(|item| {
                        item.code
                            == Some(lsp_types::NumberOrString::String(
                                "no-template-curly-in-string".to_owned(),
                            ))
                    })
                })
            }),
            "Suggestion excluded under default FixFilter::SafeFix"
        );

        // SafeFixOrSuggestion enables Suggestion quickfix without is_preferred
        host.set_lint_override(LintConfigOverride {
            fix_kind: Some(FixFilter::SafeFixOrSuggestion),
            ..LintConfigOverride::default()
        });
        let both_actions = code_actions(
            &host.snapshot(),
            &uri_str,
            full_range,
            PositionEncoding::Utf16,
        )
        .expect("not cancelled");
        let suggestion = both_actions
            .iter()
            .find(|a| {
                a.diagnostics.as_ref().is_some_and(|d| {
                    d.iter().any(|item| {
                        item.code
                            == Some(lsp_types::NumberOrString::String(
                                "no-template-curly-in-string".to_owned(),
                            ))
                    })
                })
            })
            .expect("suggestion quickfix present when enabled");
        assert_eq!(suggestion.is_preferred, None, "Suggestion is not preferred");

        // FixFilter::None filters out all lint fixes
        host.set_lint_override(LintConfigOverride {
            fix_kind: Some(FixFilter::None),
            ..LintConfigOverride::default()
        });
        let none_actions = code_actions_for_kinds(
            &host.snapshot(),
            &uri_str,
            full_range,
            Some(&[CodeActionKind::QUICKFIX]),
            PositionEncoding::Utf16,
        )
        .expect("not cancelled");
        assert!(
            none_actions.iter().all(|a| a.diagnostics.is_none()),
            "FixFilter::None suppresses lint quickfixes"
        );
    }

    #[test]
    fn source_fix_all_and_organize_imports_produce_workspace_edits_and_cancel() {
        let pkg = TempDir::new("source-actions");
        pkg.write("narra.toml", "[package]\nname = \"app\"\n");
        pkg.write(
            "src/helpers.nra",
            "export const a = 1\nexport const b = 2\n",
        );
        let source = concat!(
            "// café\n",
            "import { b } from \"app/helpers\"\n",
            "import * as Str from \"std/string\"\n",
            "import { a } from \"app/helpers\"\n",
            "\n",
            "export function run(_args: Array<string>): int {\n",
            "  const n = Str.length(\"😀\")\n",
            "  if (1 == n) {\n",
            "    return a + b\n",
            "  }\n",
            "  return\n",
            "}\n",
        );
        let main_path = pkg.write("src/main.nra", source);
        let uri_str = uri::path_to_uri(&main_path);
        let parsed_uri: Uri = uri_str.parse().expect("valid uri");
        let cursor_range = Range::new(Position::new(0, 0), Position::new(0, 0));

        let mut host = AnalysisHost::new();
        host.open_document(&uri_str, 1, source);
        let snap1 = host.snapshot();

        // source.fixAll.nox applies SafeFix edits as a single WorkspaceEdit
        let fix_all_actions = code_actions_for_kinds(
            &snap1,
            &uri_str,
            cursor_range,
            Some(&[CodeActionKind::new("source.fixAll")]),
            PositionEncoding::Utf16,
        )
        .expect("not cancelled");
        assert_eq!(fix_all_actions.len(), 1, "one source.fixAll.nox action");
        assert_eq!(
            fix_all_actions[0].kind,
            Some(CodeActionKind::new("source.fixAll.nox"))
        );
        let fixed_text = apply_text_edits(source, edits_for(&fix_all_actions[0], &parsed_uri));
        assert!(fixed_text.contains("n == 1"), "yoda flipped cleanly");

        // source.organizeImports.nox sorts & merges using package_name ("app")
        let organize_actions = code_actions_for_kinds(
            &snap1,
            &uri_str,
            cursor_range,
            Some(&[CodeActionKind::new("source.organizeImports")]),
            PositionEncoding::Utf16,
        )
        .expect("not cancelled");
        assert_eq!(
            organize_actions.len(),
            1,
            "one source.organizeImports.nox action"
        );
        assert_eq!(
            organize_actions[0].kind,
            Some(CodeActionKind::new("source.organizeImports.nox"))
        );
        let organized_text = apply_text_edits(source, edits_for(&organize_actions[0], &parsed_uri));
        let std_pos = organized_text
            .find("import * as Str from \"std/string\"")
            .expect("std");
        let app_pos = organized_text
            .find("import { a, b } from \"app/helpers\"")
            .expect("merged internal imports");
        assert!(
            std_pos < app_pos,
            "std/* grouped before app/helpers:\n{organized_text}"
        );

        // Already-organized CRLF text emits no organizeImports edit
        let crlf_sorted = organized_text.replace('\n', "\r\n");
        host.change_document(&uri_str, 2, crlf_sorted);
        let snap2 = host.snapshot();
        let no_org = code_actions_for_kinds(
            &snap2,
            &uri_str,
            cursor_range,
            Some(&[CodeActionKind::new("source.organizeImports.nox")]),
            PositionEncoding::Utf16,
        )
        .expect("not cancelled");
        assert!(
            no_org.is_empty(),
            "already-sorted CRLF file emits no organizeImports action"
        );

        // Superseded snapshot cancels cleanly
        assert_eq!(
            code_actions_for_kinds(
                &snap1,
                &uri_str,
                cursor_range,
                Some(&[CodeActionKind::new("source.fixAll.nox")]),
                PositionEncoding::Utf16,
            )
            .err(),
            Some(Cancelled),
            "superseded snapshot returns Cancelled"
        );
    }
}
