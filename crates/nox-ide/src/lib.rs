//! Narra IDE features: hover, navigation, symbols and more

#![forbid(unsafe_code)]

mod code_actions;
pub mod completion;
mod convert;
mod folding;
pub mod hover;
pub mod inlay_hints;
mod navigation;
mod query;
mod query_graph;
mod query_json;
mod query_std;
pub mod rename;
mod selection_range;
pub mod semantic_tokens;
mod signature;
pub mod signature_help;
mod sites;
mod symbols;

use std::sync::Arc;

use lsp_types::{
    DocumentSymbol, FoldingRange, Hover, Location as LspLocation, Position, PrepareRenameResponse,
    SelectionRange, SemanticTokens, WorkspaceEdit,
};
use nox_check::check::check::CheckError;
use nox_db::project::LoadError;
use nox_db::{Analysis, Cancellable, CheckedProgram, uri};
use nox_project::modules::error_text as load_error_text;
use nox_syntax::ast::Pos;
use nox_syntax::line_index::PositionEncoding;

pub use self::code_actions::{code_actions, code_actions_for_kinds};
pub use self::completion::completion;
pub use self::inlay_hints::inlay_hints;
pub use self::semantic_tokens::semantic_tokens_legend;
pub use self::signature_help::signature_help;

/// Failure returned by `query_*` functions, distinguishing lookup failures from package errors
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QueryError {
    /// Symbol or query target could not be resolved uniquely
    Lookup(String),
    /// Package manifest or source loading failed
    Load(Vec<LoadError>),
    /// Type checking produced blocking errors
    Check(Vec<CheckError>),
}

fn format_diagnostics_json<'a>(
    items: impl Iterator<Item = (&'a str, Pos, &'a str, &'a str)>,
) -> String {
    let parts: Vec<String> = items
        .map(|(file, pos, code, message)| query_json::write_diagnostic(file, pos, code, message))
        .collect();
    format!("{{\"errors\": [{}]}}\n", parts.join(", "))
}

impl QueryError {
    /// Formats a query failure into `(stdout, stderr)` matching `narrac query`
    #[must_use]
    pub fn format_failure(&self, json: bool) -> (String, String) {
        match self {
            Self::Lookup(message) => {
                if json {
                    (
                        format!("{{\"error\": {}}}\n", query_json::quote_json(message)),
                        String::new(),
                    )
                } else {
                    (String::new(), format!("error {message}\n"))
                }
            }
            Self::Load(errors) => {
                if json {
                    let stdout = format_diagnostics_json(errors.iter().map(|err| {
                        (
                            err.file.as_str(),
                            Pos {
                                line: err.line,
                                column: err.column,
                            },
                            err.code.as_str(),
                            err.message.as_str(),
                        )
                    }));
                    (stdout, String::new())
                } else {
                    (String::new(), load_error_text(errors))
                }
            }
            Self::Check(errors) => {
                if json {
                    let stdout = format_diagnostics_json(errors.iter().map(|err| {
                        (
                            err.file.as_str(),
                            err.pos,
                            err.code.as_str(),
                            err.message.as_str(),
                        )
                    }));
                    (stdout, String::new())
                } else {
                    (String::new(), nox_check::check::check::error_text(errors))
                }
            }
        }
    }
}

fn load_checked_document(
    analysis: &Analysis,
    uri: &str,
) -> Cancellable<Option<(Arc<CheckedProgram>, String)>> {
    let Some(path) = uri::uri_to_path(uri) else {
        return Ok(None);
    };
    let Some(result) = analysis.program_for_document(uri)? else {
        return Ok(None);
    };
    let Ok(program) = result else {
        return Ok(None);
    };
    Ok(Some((program, path)))
}

/// Top-level symbols and fields/variants for `uri`
///
/// # Errors
/// Returns [`nox_db::Cancelled`] if a newer edit superseded `analysis`
pub fn document_symbols(
    analysis: &Analysis,
    uri: &str,
    encoding: PositionEncoding,
) -> Cancellable<Option<Vec<DocumentSymbol>>> {
    let Some(syntax) = analysis.parse_document(uri)? else {
        return Ok(None);
    };
    analysis.run_cancellable(|| {
        let Ok(parsed) = &syntax.parsed else {
            return None;
        };
        Some(symbols::document_symbols_with_index(
            &parsed.file,
            &parsed.tokens,
            &syntax.text,
            &syntax.line_index,
            encoding,
        ))
    })
}

/// Syntax-only folding ranges for `uri`
///
/// # Errors
/// Returns [`nox_db::Cancelled`] if a newer edit superseded `analysis`
pub fn folding_ranges(
    analysis: &Analysis,
    uri: &str,
    encoding: PositionEncoding,
) -> Cancellable<Option<Vec<FoldingRange>>> {
    let Some(syntax) = analysis.parse_document(uri)? else {
        return Ok(None);
    };
    analysis.run_cancellable(|| {
        if let Ok(parsed) = &syntax.parsed {
            let comments = nox_syntax::lexer::lex_comments(&syntax.text);
            Some(folding::collect_folding_ranges_with_index(
                &syntax.text,
                &syntax.line_index,
                &parsed.tokens,
                &comments,
                Some(&parsed.file),
                encoding,
            ))
        } else {
            let Ok((tokens, comments)) = nox_syntax::lexer::lex_with_comments(&syntax.text) else {
                return None;
            };
            Some(folding::collect_folding_ranges_with_index(
                &syntax.text,
                &syntax.line_index,
                &tokens,
                &comments,
                None,
                encoding,
            ))
        }
    })
}

/// Hierarchical syntax selection ranges for each `position` in `uri`
///
/// # Errors
/// Returns [`nox_db::Cancelled`] if a newer edit superseded `analysis`
pub fn selection_ranges(
    analysis: &Analysis,
    uri: &str,
    positions: &[Position],
    encoding: PositionEncoding,
) -> Cancellable<Option<Vec<SelectionRange>>> {
    let Some(syntax) = analysis.parse_document(uri)? else {
        return Ok(None);
    };
    analysis.run_cancellable(|| {
        let Ok(parsed) = &syntax.parsed else {
            return None;
        };
        Some(selection_range::selection_ranges_with_index(
            &parsed.file,
            &parsed.tokens,
            &syntax.text,
            &syntax.line_index,
            positions,
            encoding,
        ))
    })
}

/// Syntax-only full semantic tokens for `uri`
///
/// # Errors
/// Returns [`nox_db::Cancelled`] if a newer edit superseded `analysis`
pub fn semantic_tokens(
    analysis: &Analysis,
    uri: &str,
    encoding: PositionEncoding,
) -> Cancellable<Option<SemanticTokens>> {
    let Some(syntax) = analysis.parse_document(uri)? else {
        return Ok(None);
    };
    analysis.run_cancellable(|| {
        let Ok(parsed) = &syntax.parsed else {
            return None;
        };
        Some(semantic_tokens::semantic_tokens_with_index(
            &parsed.file,
            &parsed.tokens,
            &syntax.text,
            &syntax.line_index,
            encoding,
        ))
    })
}

fn cached_views_in_program<'a>(
    analysis: &Analysis,
    program: &'a CheckedProgram,
) -> &'a query::CachedPackageViews {
    let is_cancelled = || analysis.is_cancelled();
    let interrupt = || analysis.interrupt();
    query::cached_package_views_for(program, &is_cancelled, &interrupt)
}

fn with_document_name<T>(
    analysis: &Analysis,
    uri: &str,
    position: Position,
    encoding: PositionEncoding,
    handle: impl FnOnce(
        &nox_check::check::check::Checker,
        &query::CachedPackageViews,
        &[query::ModuleView<'_>],
        &navigation::NameAt,
    ) -> T,
) -> Cancellable<Option<T>> {
    let Some((program, path)) = load_checked_document(analysis, uri)? else {
        return Ok(None);
    };
    analysis.run_cancellable(|| {
        let cached = cached_views_in_program(analysis, &program);
        let views = cached.views(&program);
        let view_index = cached.view_index_for_source(&path)?;
        let cursor = navigation::cursor_pos(&views[view_index], position, encoding);
        let found =
            navigation::find_name_at_cached(&program.checker, cached, &views, view_index, cursor);
        Some(handle(&program.checker, cached, &views, &found))
    })
}

/// Type and effect markdown hover for `uri` at `position`
///
/// # Errors
/// Returns [`nox_db::Cancelled`] if a newer edit superseded `analysis`
pub fn hover(
    analysis: &Analysis,
    uri: &str,
    position: Position,
    encoding: PositionEncoding,
) -> Cancellable<Option<Hover>> {
    let Some((program, path)) = load_checked_document(analysis, uri)? else {
        return Ok(None);
    };
    analysis.run_cancellable(|| {
        let cached = cached_views_in_program(analysis, &program);
        let view = cached.view_for_source(&program, &path)?;
        let cursor = navigation::cursor_pos(&view, position, encoding);
        navigation::lsp_hover_at(
            &program.checker,
            &program.effects,
            program.effects_known,
            &view,
            cursor,
            encoding,
        )
    })
}

/// Checked go-to-definition for `uri` at `position`
///
/// # Errors
/// Returns [`nox_db::Cancelled`] if a newer edit superseded `analysis`
pub fn definition(
    analysis: &Analysis,
    uri: &str,
    position: Position,
    encoding: PositionEncoding,
) -> Cancellable<Option<LspLocation>> {
    Ok(with_document_name(
        analysis,
        uri,
        position,
        encoding,
        |_, cached, views, found| match found {
            navigation::NameAt::Declaration(entry) => views.get(entry.view).and_then(|view| {
                navigation::to_lsp_location_in_view(analysis, view, &entry.location, encoding)
            }),
            navigation::NameAt::Local(location) => cached
                .view_index_for_file(&location.file)
                .and_then(|index| views.get(index))
                .and_then(|view| {
                    navigation::to_lsp_location_in_view(analysis, view, location, encoding)
                }),
            navigation::NameAt::None => None,
        },
    )?
    .flatten())
}

/// Checked find-references for `uri` at `position`
///
/// # Errors
/// Returns [`nox_db::Cancelled`] if a newer edit superseded `analysis`
pub fn references(
    analysis: &Analysis,
    uri: &str,
    position: Position,
    include_declaration: bool,
    encoding: PositionEncoding,
) -> Cancellable<Option<Vec<LspLocation>>> {
    with_document_name(
        analysis,
        uri,
        position,
        encoding,
        |checker, cached, views, found| {
            navigation::list_references_cached(
                analysis,
                checker,
                cached,
                views,
                found,
                include_declaration,
                encoding,
            )
        },
    )
}

fn with_checked_query<F>(
    analysis: &Analysis,
    load_path: &str,
    handle: F,
) -> Cancellable<Result<String, QueryError>>
where
    F: FnOnce(
        &CheckedProgram,
        &[query::ModuleView<'_>],
        &query::CachedPackageViews,
    ) -> Result<String, String>,
{
    let program = match analysis.program_for_package(load_path)? {
        Ok(program) => program,
        Err(errors) => return Ok(Err(QueryError::Load(errors))),
    };
    let check_errors = &program.checker.errors[..program.effects_end];
    if !check_errors.is_empty() {
        return Ok(Err(QueryError::Check(check_errors.to_vec())));
    }
    analysis.run_cancellable(|| {
        let cached = cached_views_in_program(analysis, &program);
        let views = cached.views(&program);
        handle(&program, &views, cached).map_err(QueryError::Lookup)
    })
}

/// Runs `narrac query def <name>` over `load_path`
///
/// # Errors
/// Returns [`nox_db::Cancelled`] if a newer edit superseded `analysis`
pub fn query_def(
    analysis: &Analysis,
    load_path: &str,
    json: bool,
    name: &str,
) -> Cancellable<Result<String, QueryError>> {
    with_checked_query(analysis, load_path, |_, views, _| {
        query::query_def(views, json, name)
    })
}

/// Runs `narrac query interface <module_path>` for `std/*` or a checked package
///
/// # Errors
/// Returns [`nox_db::Cancelled`] if a newer edit superseded `analysis`
pub fn query_interface(
    analysis: &Analysis,
    load_path: Option<&str>,
    json: bool,
    module_path: &str,
) -> Cancellable<Result<String, QueryError>> {
    if query_std::is_std_module_path(module_path) {
        return analysis.run_cancellable(|| {
            query_std::query_std_interface(json, module_path).map_err(QueryError::Lookup)
        });
    }
    let Some(load_path) = load_path else {
        return Ok(Err(QueryError::Lookup(format!(
            "unknown module \"{module_path}\""
        ))));
    };
    with_checked_query(analysis, load_path, |program, views, _| {
        query::query_interface(Some(&program.checker), views, json, module_path)
    })
}

/// Runs `narrac query type-of FILE:LINE:COL` over `load_path`
///
/// # Errors
/// Returns [`nox_db::Cancelled`] if a newer edit superseded `analysis`
pub fn query_type(
    analysis: &Analysis,
    load_path: &str,
    json: bool,
    operand: &str,
) -> Cancellable<Result<String, QueryError>> {
    with_checked_query(analysis, load_path, |program, views, _| {
        hover::query_type(
            &program.checker,
            &program.effects,
            program.effects_known,
            views,
            json,
            operand,
        )
    })
}

/// Runs `narrac query refs <name>` over `load_path`
///
/// # Errors
/// Returns [`nox_db::Cancelled`] if a newer edit superseded `analysis`
pub fn query_refs(
    analysis: &Analysis,
    load_path: &str,
    json: bool,
    name: &str,
) -> Cancellable<Result<String, QueryError>> {
    with_checked_query(analysis, load_path, |program, views, cached| {
        query::query_refs_cached(&program.checker, views, cached, json, name)
    })
}

/// Runs `narrac query callers <name>` over `load_path`
///
/// # Errors
/// Returns [`nox_db::Cancelled`] if a newer edit superseded `analysis`
pub fn query_callers(
    analysis: &Analysis,
    load_path: &str,
    json: bool,
    name: &str,
) -> Cancellable<Result<String, QueryError>> {
    with_checked_query(analysis, load_path, |program, views, _| {
        query::query_callers(&program.checker, &program.effects, views, json, name)
    })
}

/// Runs `narrac query recursion <module_path>` over `load_path`
///
/// # Errors
/// Returns [`nox_db::Cancelled`] if a newer edit superseded `analysis`
pub fn query_recursion(
    analysis: &Analysis,
    load_path: &str,
    json: bool,
    module_path: &str,
) -> Cancellable<Result<String, QueryError>> {
    with_checked_query(analysis, load_path, |program, views, _| {
        query::query_recursion(&program.checker, &program.effects, views, json, module_path)
    })
}

/// Runs `narrac query hovers <file>` over `load_path`, including diagnostics when checks fail
///
/// # Errors
/// Returns [`nox_db::Cancelled`] if a newer edit superseded `analysis`
pub fn query_hovers(
    analysis: &Analysis,
    load_path: &str,
    json: bool,
    file: &str,
) -> Cancellable<Result<String, QueryError>> {
    let program = match analysis.program_for_package(load_path)? {
        Ok(program) => program,
        Err(errors) => {
            let file_errors: Vec<hover::HoverDiagnostic> = errors
                .iter()
                .filter(|err| err.file == file)
                .map(|err| hover::HoverDiagnostic {
                    line: err.line,
                    column: err.column,
                    length: 1,
                    code: err.code.clone(),
                    message: err.message.clone(),
                })
                .collect();
            if file_errors.is_empty() {
                return Ok(Err(QueryError::Load(errors)));
            }
            return Ok(Ok(hover::write_hovers(json, file, &[], &file_errors)));
        }
    };
    analysis.run_cancellable(|| {
        let cached = cached_views_in_program(analysis, &program);
        let Some(view) = cached.view_for_file(&program, file) else {
            return Err(QueryError::Lookup(format!(
                "no module has the file \"{file}\""
            )));
        };
        hover::query_hovers(
            &program.checker,
            &program.effects,
            program.effects_known,
            &[view],
            json,
            file,
        )
        .map_err(QueryError::Lookup)
    })
}

/// Dispatches any `narrac query` subcommand over `load_path`
///
/// # Errors
/// Returns [`nox_db::Cancelled`] if a newer edit superseded `analysis`
pub fn run_query(
    analysis: &Analysis,
    load_path: Option<&str>,
    json: bool,
    command: &str,
    operand: &str,
) -> Cancellable<Result<String, QueryError>> {
    if command == "interface" && query_std::is_std_module_path(operand) {
        return query_interface(analysis, load_path, json, operand);
    }
    let dir = load_path.unwrap_or(".");
    match command {
        "def" => query_def(analysis, dir, json, operand),
        "interface" => query_interface(analysis, Some(dir), json, operand),
        "type-of" => query_type(analysis, dir, json, operand),
        "refs" => query_refs(analysis, dir, json, operand),
        "callers" => query_callers(analysis, dir, json, operand),
        "recursion" => query_recursion(analysis, dir, json, operand),
        "hovers" => query_hovers(analysis, dir, json, operand),
        other => Ok(Err(QueryError::Lookup(format!(
            "unknown query command \"{other}\""
        )))),
    }
}

/// Validates and locates the renameable symbol span for `uri` at `position`
///
/// # Errors
/// Returns [`nox_db::Cancelled`] if a newer edit superseded `analysis`
pub fn prepare_rename(
    analysis: &Analysis,
    uri: &str,
    position: Position,
    encoding: PositionEncoding,
) -> Cancellable<Option<PrepareRenameResponse>> {
    let Some((program, path)) = load_checked_document(analysis, uri)? else {
        return Ok(None);
    };
    analysis.run_cancellable(|| {
        let cached = cached_views_in_program(analysis, &program);
        let views = cached.views(&program);
        let view_index = cached.view_index_for_source(&path)?;
        let cursor = navigation::cursor_pos(&views[view_index], position, encoding);
        rename::prepare_rename_at_cached(
            &program.checker,
            cached,
            &views,
            view_index,
            cursor,
            encoding,
        )
    })
}

/// Renames the symbol in `uri` at `position` to `new_name` across the checked package
///
/// # Errors
/// Returns [`nox_db::Cancelled`] if a newer edit superseded `analysis`
pub fn rename(
    analysis: &Analysis,
    uri: &str,
    position: Position,
    new_name: &str,
    encoding: PositionEncoding,
) -> Cancellable<Result<Option<WorkspaceEdit>, String>> {
    if !rename::is_valid_ident(new_name) {
        return Ok(Err(format!("\"{new_name}\" is not a valid identifier")));
    }
    let Some((program, path)) = load_checked_document(analysis, uri)? else {
        return Ok(Ok(None));
    };
    analysis.run_cancellable(|| {
        let cached = cached_views_in_program(analysis, &program);
        let views = cached.views(&program);
        let Some(view_index) = cached.view_index_for_source(&path) else {
            return Ok(None);
        };
        let cursor = navigation::cursor_pos(&views[view_index], position, encoding);
        rename::rename_at_cached(
            analysis,
            &program.checker,
            cached,
            &views,
            view_index,
            cursor,
            new_name,
            encoding,
        )
    })
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;
    use std::time::{SystemTime, UNIX_EPOCH};

    use lsp_types::{CompletionResponse, Position, Range};
    use nox_db::{AnalysisHost, uri};
    use nox_syntax::line_index::PositionEncoding;

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(name: &str) -> Self {
            let stamp = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .expect("clock after epoch")
                .as_nanos();
            let dir = std::env::temp_dir()
                .join(format!("nox-ide-m6-{name}-{}-{stamp}", std::process::id()));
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

    #[test]
    fn m6_entrypoints_work_end_to_end_against_checked_analysis() {
        let dir = TempDir::new("e2e");
        dir.write("narra.toml", "[package]\nname = \"app\"\n");
        let main_path = dir.write(
            "src/main.nra",
            "function add(left: int, right: int): int { return left + right }\n\nexport function run(_args: Array<string>): int {\n  const total = add(1, 2)\n  return total\n}\n",
        );
        let uri = uri::path_to_uri(&main_path);
        let mut host = AnalysisHost::new();

        // Inlay hints: `total: int` and `left: `, `right: `
        let snap = host.snapshot();
        let hints = crate::inlay_hints(
            &snap,
            &uri,
            Range::new(Position::new(0, 0), Position::new(10, 0)),
            PositionEncoding::Utf16,
        )
        .expect("not cancelled")
        .expect("hints");
        let labels: Vec<String> = hints
            .iter()
            .filter_map(|h| match &h.label {
                lsp_types::InlayHintLabel::String(s) => Some(s.clone()),
                lsp_types::InlayHintLabel::LabelParts(_) => None,
            })
            .collect();
        assert!(
            labels.contains(&": int".to_owned()),
            "expected `: int` in {labels:?}"
        );
        assert!(
            labels.contains(&"left: ".to_owned()),
            "expected `left: ` in {labels:?}"
        );

        // Hover via CachedPackageViews resolves `total: int`
        let hovered = crate::hover(&snap, &uri, Position::new(3, 9), PositionEncoding::Utf16)
            .expect("not cancelled")
            .expect("hover");
        assert!(format!("{:?}", hovered.contents).contains("int"));

        // Prepare rename & cross-body rename of `total`
        assert!(
            crate::prepare_rename(&snap, &uri, Position::new(3, 9), PositionEncoding::Utf16)
                .expect("not cancelled")
                .is_some()
        );
        let edit = crate::rename(
            &snap,
            &uri,
            Position::new(3, 9),
            "sum",
            PositionEncoding::Utf16,
        )
        .expect("not cancelled")
        .expect("valid name")
        .expect("workspace edit");
        let parsed_uri: lsp_types::Uri = uri.parse().expect("uri");
        assert_eq!(
            edit.changes
                .as_ref()
                .and_then(|c| c.get(&parsed_uri))
                .map(Vec::len),
            Some(2),
            "both declaration and use renamed"
        );
        assert!(
            crate::rename(
                &snap,
                &uri,
                Position::new(3, 9),
                "function",
                PositionEncoding::Utf16
            )
            .expect("not cancelled")
            .is_err(),
            "keyword rejected"
        );

        // Signature help inside `add(1, 2)`
        let sig = crate::signature_help(&snap, &uri, Position::new(3, 23), PositionEncoding::Utf16)
            .expect("not cancelled")
            .expect("signature help");
        assert_eq!(sig.active_parameter, Some(1));

        // Completion for `tot`
        host.open_document(
            &uri,
            1,
            "function add(left: int, right: int): int { return left + right }\n\nexport function run(_args: Array<string>): int {\n  const total = add(1, 2)\n  return tot\n}\n",
        );
        let comp = crate::completion(
            &host.snapshot(),
            &uri,
            Position::new(4, 12),
            PositionEncoding::Utf16,
        )
        .expect("not cancelled")
        .expect("completion");
        let CompletionResponse::Array(items) = comp else {
            panic!("expected completion array");
        };
        assert!(
            items.iter().any(|item| item.label == "total"),
            "items: {items:?}"
        );

        // Code actions for syntax single-quote fix
        host.change_document(
            &uri,
            2,
            "export function run(_args: Array<string>): int {\n  const s = 'xy'\n  return 0\n}\n",
        );
        let actions = crate::code_actions(
            &host.snapshot(),
            &uri,
            Range::new(Position::new(1, 12), Position::new(1, 16)),
            PositionEncoding::Utf16,
        )
        .expect("not cancelled");
        assert!(actions.iter().any(|a| a.title == "use double quotes"));

        // Code actions for checker unused-import fix
        host.change_document(
            &uri,
            3,
            "import * as Str from \"std/string\"\nexport function run(_args: Array<string>): int { return 0 }\n",
        );
        let check_actions = crate::code_actions(
            &host.snapshot(),
            &uri,
            Range::new(Position::new(0, 12), Position::new(0, 15)),
            PositionEncoding::Utf16,
        )
        .expect("not cancelled");
        assert!(check_actions.iter().any(|a| a.title == "remove the import"));
    }
}
