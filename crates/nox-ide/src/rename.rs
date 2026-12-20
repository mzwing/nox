//! Symbol rename (`prepareRename` and `rename`) across workspace declarations, bodies, and imports

use std::borrow::Cow;
use std::collections::HashMap;

#[cfg(test)]
use lsp_types::Position;
use lsp_types::{PrepareRenameResponse, TextEdit, Uri, WorkspaceEdit};
use nox_check::check::check::{self, BodyRef, BodyRoot, Checker};
use nox_db::{Analysis, uri};
use nox_syntax::ast::{Expr, Pos};
use nox_syntax::lexer::{self, TokenKind};
use nox_syntax::line_index::PositionEncoding;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::navigation::{self, NameAt};
use crate::query::{self, CachedPackageViews, Declared, ModuleView};
use crate::sites::{self, SiteKind};
use crate::{convert, symbols};

#[derive(Clone, Debug, PartialEq, Eq)]
struct PendingEdit {
    view_index: usize,
    start: Pos,
    end: Pos,
    replacement: String,
}

#[must_use]
pub(crate) fn is_valid_ident(name: &str) -> bool {
    let Ok(tokens) = lexer::lex(name) else {
        return false;
    };
    let rest = match tokens.as_slice() {
        [ident, nl, rest @ ..] if nl.kind == TokenKind::TokNewline => (ident, rest),
        [ident, rest @ ..] => (ident, rest),
        _ => return false,
    };
    let (ident, [eof]) = rest else {
        return false;
    };
    ident.kind == TokenKind::TokIdent && eof.kind == TokenKind::TokEof && ident.text == name
}

fn token_span_at_cursor(view: &ModuleView<'_>, cursor: Pos) -> Option<(Pos, Pos, String)> {
    let tokens = &view.module.parsed.tokens;
    let index = symbols::find_token_index(tokens, cursor);
    let token = tokens.get(index)?;
    let start = Pos {
        line: token.line,
        column: token.column,
    };
    if sites::is_before(cursor, start) || token.kind != TokenKind::TokIdent {
        return None;
    }
    let end = Pos {
        line: token.end_line,
        column: token.end_column,
    };
    Some((start, end, token.text.to_string()))
}

fn cursor_placeholder(view: &ModuleView<'_>, cursor: Pos) -> Option<(Pos, Pos, String)> {
    if let Some(span) = token_span_at_cursor(view, cursor) {
        return Some(span);
    }
    for site in view.sites.iter().rev() {
        let covers = !sites::is_before(cursor, site.start) && sites::is_before(cursor, site.end);
        if covers && !site.name.is_empty() && site.kind != SiteKind::LabelSite {
            return Some((site.start, site.end, site.name.to_string()));
        }
    }
    None
}

/// Validates and locates the renameable symbol span at `cursor`
#[must_use]
#[cfg(test)]
pub(crate) fn prepare_rename_at(
    checker: &Checker,
    views: &[ModuleView<'_>],
    view_index: usize,
    declared: &[Declared],
    cursor: Pos,
    encoding: PositionEncoding,
) -> Option<PrepareRenameResponse> {
    let found = navigation::find_name_at(checker, views, view_index, declared, cursor);
    prepare_rename_with_found(&views[view_index], &found, cursor, encoding)
}

/// Validates and locates the renameable symbol span at `cursor` using cached package views
#[must_use]
pub(crate) fn prepare_rename_at_cached(
    checker: &Checker,
    cached: &CachedPackageViews,
    views: &[ModuleView<'_>],
    view_index: usize,
    cursor: Pos,
    encoding: PositionEncoding,
) -> Option<PrepareRenameResponse> {
    let found = navigation::find_name_at_cached(checker, cached, views, view_index, cursor);
    prepare_rename_with_found(&views[view_index], &found, cursor, encoding)
}

fn prepare_rename_with_found(
    view: &ModuleView<'_>,
    found: &NameAt,
    cursor: Pos,
    encoding: PositionEncoding,
) -> Option<PrepareRenameResponse> {
    if matches!(found, NameAt::None) {
        return None;
    }
    let (start, end, placeholder) = cursor_placeholder(view, cursor)?;
    let range = convert::to_lsp_range(
        &view.line_index,
        &view.module.parsed.text,
        start,
        end,
        encoding,
    );
    Some(PrepareRenameResponse::RangeWithPlaceholder { range, placeholder })
}

fn find_local_at(checker: &Checker, view: &ModuleView<'_>, cursor: Pos) -> Option<(i32, i32)> {
    for site in view.sites.iter().rev() {
        let covers = !sites::is_before(cursor, site.start) && sites::is_before(cursor, site.end);
        if !covers {
            continue;
        }
        let body_index = query::find_node_body(view, site.node_id)?;
        let body = &checker.bodies[body_index];
        let slot = check::find_body_slot(body, site.node_id);
        if slot < 0 {
            continue;
        }
        match site.kind {
            SiteKind::LocalSite => {
                let local_index = body.declared[slot];
                if local_index >= 0 {
                    return Some((body_index, local_index));
                }
            }
            SiteKind::ExpressionSite => {
                if let BodyRef::Local(local_index) = body.refs[slot] {
                    return Some((body_index, local_index));
                }
            }
            _ => {}
        }
    }
    None
}

fn collect_shorthand_field_positions(view: &ModuleView<'_>) -> FxHashSet<Pos> {
    let arena = &view.module.parsed.ast.arena;
    let mut positions = FxHashSet::default();
    for site in view.sites.iter() {
        if let Some(expr_id) = site.expression
            && let Expr::StructLit { data, .. } = &arena[expr_id]
        {
            for field in &data.fields {
                if field.is_shorthand {
                    positions.insert(field.pos);
                }
            }
        }
    }
    positions
}

fn collect_local_edits(
    checker: &Checker,
    views: &[ModuleView<'_>],
    view_index: usize,
    body_index: i32,
    local_index: i32,
    new_name: &str,
) -> Vec<PendingEdit> {
    let mut edits = Vec::new();
    let view = &views[view_index];
    let body = &checker.bodies[body_index];
    let old_name = body.locals[local_index].name.as_str();
    let expr_shorthands = collect_shorthand_field_positions(view);
    let pat_shorthands = &view.module.parsed.ast.facts.shorthand_ids;

    for site in view.sites.iter() {
        let Some(site_body) = query::find_node_body(view, site.node_id) else {
            continue;
        };
        if site_body != body_index {
            continue;
        }
        let slot = check::find_body_slot(&checker.bodies[site_body], site.node_id);
        if slot < 0 {
            continue;
        }
        let is_shorthand = match site.kind {
            SiteKind::LocalSite if body.declared[slot] == local_index => {
                pat_shorthands.contains(&site.node_id)
            }
            SiteKind::ExpressionSite if matches!(body.refs[slot], BodyRef::Local(i) if i == local_index) => {
                expr_shorthands.contains(&site.start)
            }
            _ => continue,
        };
        let replacement = if is_shorthand {
            format!("{}: {new_name}", site.name)
        } else {
            new_name.to_owned()
        };
        edits.push(PendingEdit {
            view_index,
            start: site.start,
            end: site.end,
            replacement,
        });
    }

    if body.locals[local_index].param
        && body.kind == "func"
        && let BodyRoot::RootFunc(decl) = &body.root
        && let Some(func_index) = query::find_function_index(checker, &body.module, decl.pos)
    {
        for (v_idx, caller_view) in views.iter().enumerate() {
            for site in caller_view.sites.iter() {
                if site.kind == SiteKind::LabelSite
                    && site.name == old_name
                    && matches!(query::find_site_ref(checker, caller_view, site), BodyRef::Function(i) if *i == func_index)
                {
                    edits.push(PendingEdit {
                        view_index: v_idx,
                        start: site.start,
                        end: site.end,
                        replacement: new_name.to_owned(),
                    });
                }
            }
        }
    }
    edits
}

fn push_unique_edit(
    edits: &mut Vec<PendingEdit>,
    seen: &mut FxHashSet<(usize, Pos)>,
    edit: PendingEdit,
) {
    if seen.insert((edit.view_index, edit.start)) {
        edits.push(edit);
    }
}

fn collect_declaration_edits(
    checker: &Checker,
    cached: Option<&CachedPackageViews>,
    views: &[ModuleView<'_>],
    declared: &[Declared],
    target_decl: &Declared,
    new_name: &str,
) -> Vec<PendingEdit> {
    let mut edits = Vec::new();
    let mut seen = FxHashSet::default();
    push_unique_edit(
        &mut edits,
        &mut seen,
        PendingEdit {
            view_index: target_decl.view,
            start: target_decl.location.start,
            end: target_decl.location.end,
            replacement: new_name.to_owned(),
        },
    );

    if let Ok(target) = query::find_target(checker, views, target_decl) {
        let uses = cached.map_or_else(
            || Cow::Owned(query::find_uses(checker, views, &target)),
            |cache| Cow::Borrowed(cache.uses_for(&target)),
        );
        for use_item in uses.iter() {
            push_unique_edit(
                &mut edits,
                &mut seen,
                PendingEdit {
                    view_index: use_item.view,
                    start: use_item.location.start,
                    end: use_item.location.end,
                    replacement: new_name.to_owned(),
                },
            );
        }
    }

    let decl_module = &views[target_decl.view].module.path;
    let short_name = target_decl
        .qualified
        .rsplit('.')
        .next()
        .unwrap_or(&target_decl.qualified);

    for (v_idx, view) in views.iter().enumerate() {
        if target_decl.member < 0 {
            for import_decl in view.module.imports.iter() {
                if import_decl.path != *decl_module {
                    continue;
                }
                for imported in &import_decl.names {
                    if imported.name == short_name {
                        let start = imported.pos;
                        let end = symbols::pos_plus_chars(start, &imported.name);
                        push_unique_edit(
                            &mut edits,
                            &mut seen,
                            PendingEdit {
                                view_index: v_idx,
                                start,
                                end,
                                replacement: new_name.to_owned(),
                            },
                        );
                    }
                }
            }
        }
        for token in &view.module.parsed.tokens {
            if token.kind != TokenKind::TokIdent || token.text != short_name {
                continue;
            }
            let pos = Pos {
                line: token.line,
                column: token.column,
            };
            let found = cached.map_or_else(
                || navigation::find_name_at(checker, views, v_idx, declared, pos),
                |cache| navigation::find_name_at_cached(checker, cache, views, v_idx, pos),
            );
            if matches!(
                found,
                NameAt::Declaration(ref candidate) if candidate.qualified == target_decl.qualified
            ) {
                push_unique_edit(
                    &mut edits,
                    &mut seen,
                    PendingEdit {
                        view_index: v_idx,
                        start: pos,
                        end: Pos {
                            line: token.end_line,
                            column: token.end_column,
                        },
                        replacement: new_name.to_owned(),
                    },
                );
            }
        }
    }

    edits
}

/// Computes all workspace edits required to rename the symbol at `cursor` to `new_name`
///
/// # Errors
/// Returns a user-facing error if `new_name` is not a valid Narra identifier
#[cfg(test)]
pub(crate) fn rename_at(
    analysis: &Analysis,
    checker: &Checker,
    views: &[ModuleView<'_>],
    view_index: usize,
    cursor: Pos,
    new_name: &str,
    encoding: PositionEncoding,
) -> Result<Option<WorkspaceEdit>, String> {
    let declared = query::list_declarations(views);
    rename_in_views(
        analysis, checker, None, views, &declared, view_index, cursor, new_name, encoding,
    )
}

/// Computes all workspace edits required to rename the symbol at `cursor` using cached views
///
/// # Errors
/// Returns a user-facing error if `new_name` is not a valid Narra identifier
#[expect(
    clippy::too_many_arguments,
    reason = "extends rename_at with cached package indices"
)]
pub(crate) fn rename_at_cached(
    analysis: &Analysis,
    checker: &Checker,
    cached: &CachedPackageViews,
    views: &[ModuleView<'_>],
    view_index: usize,
    cursor: Pos,
    new_name: &str,
    encoding: PositionEncoding,
) -> Result<Option<WorkspaceEdit>, String> {
    rename_in_views(
        analysis,
        checker,
        Some(cached),
        views,
        &cached.declared,
        view_index,
        cursor,
        new_name,
        encoding,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "shared cached and uncached rename path"
)]
fn rename_in_views(
    analysis: &Analysis,
    checker: &Checker,
    cached: Option<&CachedPackageViews>,
    views: &[ModuleView<'_>],
    declared: &[Declared],
    view_index: usize,
    cursor: Pos,
    new_name: &str,
    encoding: PositionEncoding,
) -> Result<Option<WorkspaceEdit>, String> {
    if !is_valid_ident(new_name) {
        return Err(format!("\"{new_name}\" is not a valid identifier"));
    }
    let edits = if let Some((body_index, local_index)) =
        find_local_at(checker, &views[view_index], cursor)
    {
        collect_local_edits(
            checker,
            views,
            view_index,
            body_index,
            local_index,
            new_name,
        )
    } else if let NameAt::Declaration(target_decl) = cached.map_or_else(
        || navigation::find_name_at(checker, views, view_index, declared, cursor),
        |cache| navigation::find_name_at_cached(checker, cache, views, view_index, cursor),
    ) {
        collect_declaration_edits(checker, cached, views, declared, &target_decl, new_name)
    } else {
        return Ok(None);
    };
    if edits.is_empty() {
        return Ok(None);
    }

    let mut by_view: FxHashMap<usize, Vec<PendingEdit>> = FxHashMap::default();
    for edit in edits {
        by_view.entry(edit.view_index).or_default().push(edit);
    }

    #[expect(
        clippy::mutable_key_type,
        reason = "lsp_types::WorkspaceEdit::changes keys are Uri"
    )]
    let mut changes: HashMap<Uri, Vec<TextEdit>> = HashMap::new();
    for (v_idx, mut view_edits) in by_view {
        view_edits.sort_by_key(|e| (e.start, e.end));
        view_edits.dedup_by(|a, b| a.start == b.start && a.end == b.end);
        let view = &views[v_idx];
        let source = view.module.source.as_str();
        let uri_string = analysis
            .document_by_path(source)
            .map_or_else(|| uri::path_to_uri(source), |doc| doc.uri.clone());
        let Some(uri) = uri_string.parse::<Uri>().ok() else {
            continue;
        };
        let lsp_edits: Vec<TextEdit> = view_edits
            .into_iter()
            .map(|e| TextEdit {
                range: convert::to_lsp_range(
                    &view.line_index,
                    &view.module.parsed.text,
                    e.start,
                    e.end,
                    encoding,
                ),
                new_text: e.replacement,
            })
            .collect();
        changes.insert(uri, lsp_edits);
    }

    Ok((!changes.is_empty()).then_some(WorkspaceEdit {
        changes: Some(changes),
        document_changes: None,
        change_annotations: None,
    }))
}

/// Resolves cursor position in `uri` using `views[view_index]` and invokes `prepare_rename_at`
#[must_use]
#[cfg(test)]
pub(crate) fn prepare_rename_in_views(
    checker: &Checker,
    views: &[ModuleView<'_>],
    view_index: usize,
    declared: &[Declared],
    position: Position,
    encoding: PositionEncoding,
) -> Option<PrepareRenameResponse> {
    let cursor = navigation::cursor_pos(&views[view_index], position, encoding);
    prepare_rename_at(checker, views, view_index, declared, cursor, encoding)
}

#[cfg(test)]
mod tests {
    use lsp_types::{Position, PrepareRenameResponse};
    use nox_db::{AnalysisHost, uri};
    use nox_syntax::line_index::PositionEncoding;

    use super::{is_valid_ident, prepare_rename_in_views, rename_at};
    use crate::{navigation, query};

    #[test]
    fn validates_identifiers_and_renames_cross_file_declarations() {
        assert!(is_valid_ident("computeTotal"));
        assert!(!is_valid_ident("function"));
        assert!(!is_valid_ident("123bad"));
        assert!(!is_valid_ident(""));

        let narra_src = uri::clean_windows_path(&std::env::var("NARRA_SRC").expect("NARRA_SRC"));
        let pkg_dir = format!("{narra_src}/testdata/lsp/nav_definition");
        let main_path = format!("{pkg_dir}/src/main.nra");
        let text_path = format!("{pkg_dir}/src/text.nra");

        let mut host = AnalysisHost::new();
        let snap = host.snapshot();
        let package = snap.load_package(&pkg_dir).expect("ok").expect("pkg");
        let decl = snap.declare_package(&pkg_dir).expect("ok").expect("decl");
        let interrupt = || ();
        let views = query::build_views_for(Some(&decl.checker), &package, &interrupt);
        let declared = query::list_declarations(&views);
        let main_idx = views
            .iter()
            .position(|v| v.module.source == main_path)
            .expect("main view");

        // Prepare rename on `Point` in `const point: Point = ...` (line 13, col 15)
        let prep = prepare_rename_in_views(
            &decl.checker,
            &views,
            main_idx,
            &declared,
            Position::new(13, 15),
            PositionEncoding::Utf16,
        )
        .expect("prepare rename");
        match prep {
            PrepareRenameResponse::RangeWithPlaceholder { range, placeholder } => {
                assert_eq!(range.start, Position::new(13, 15));
                assert_eq!(range.end, Position::new(13, 20));
                assert_eq!(placeholder, "Point");
            }
            _ => panic!("unexpected prepare response"),
        }

        // Rename `Point` -> `Coord` across text.nra and main.nra
        let cursor = navigation::cursor_pos(
            &views[main_idx],
            Position::new(13, 15),
            PositionEncoding::Utf16,
        );
        let edit = rename_at(
            &snap,
            &decl.checker,
            &views,
            main_idx,
            cursor,
            "Coord",
            PositionEncoding::Utf16,
        )
        .expect("valid rename")
        .expect("workspace edit");
        #[expect(
            clippy::mutable_key_type,
            reason = "lsp_types::WorkspaceEdit::changes keys are Uri"
        )]
        let changes = edit.changes.expect("changes");
        let main_uri: lsp_types::Uri = uri::path_to_uri(&main_path).parse().expect("uri");
        let text_uri: lsp_types::Uri = uri::path_to_uri(&text_path).parse().expect("uri");
        assert!(
            changes[&main_uri].len() >= 3,
            "main imports, annotation, literal"
        );
        assert!(changes[&text_uri].len() >= 2, "text decl and impl");
        assert!(
            rename_at(
                &snap,
                &decl.checker,
                &views,
                main_idx,
                cursor,
                "return",
                PositionEncoding::Utf16,
            )
            .is_err(),
            "keyword rejected"
        );
    }

    #[test]
    fn cached_rename_preserves_struct_and_pattern_shorthands() {
        struct OwnedDir(std::path::PathBuf);
        impl Drop for OwnedDir {
            fn drop(&mut self) {
                drop(std::fs::remove_dir_all(&self.0));
            }
        }
        let dir = OwnedDir(
            std::env::temp_dir().join(format!("nox-ide-rename-short-{}", std::process::id())),
        );
        drop(std::fs::remove_dir_all(&dir.0));
        std::fs::create_dir_all(dir.0.join("src")).expect("create dir");
        std::fs::write(dir.0.join("nox.toml"), "[package]\nname = \"app\"\n")
            .expect("write nox.toml");
        let main_path = dir.0.join("src/main.nra");
        let source = "\
struct Boxed { val: int }
export function run(_args: Array<string>): int {
  const val = 10
  const b = Boxed { val }
  const { val: _x } = b
  return val
}
";
        std::fs::write(&main_path, source).expect("write main.nra");
        let uri = uri::path_to_uri(&main_path.to_string_lossy());
        let mut host = AnalysisHost::new();
        let snap = host.snapshot();
        // Rename `val` local at `const val = 10` (line 2, col 8)
        let edit = crate::rename(
            &snap,
            &uri,
            Position::new(2, 8),
            "amount",
            PositionEncoding::Utf16,
        )
        .expect("not cancelled")
        .expect("valid name")
        .expect("workspace edit");
        let parsed_uri: lsp_types::Uri = uri.parse().expect("uri");
        #[expect(
            clippy::mutable_key_type,
            reason = "lsp_types::WorkspaceEdit::changes keys are Uri"
        )]
        let changes = edit.changes.expect("changes");
        let file_edits = &changes[&parsed_uri];
        assert!(
            file_edits.iter().any(|e| e.new_text == "val: amount"),
            "struct literal shorthand expands to `val: amount`: {file_edits:?}"
        );
        assert_eq!(
            file_edits.len(),
            3,
            "decl, struct literal shorthand, return"
        );
    }
}
