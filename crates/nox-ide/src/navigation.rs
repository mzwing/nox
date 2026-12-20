//! Hover, definition, and references (`tools/lspnavigation.nra`)

use std::borrow::Cow;

use lsp_types::{
    Hover, HoverContents, Location as LspLocation, MarkupContent, MarkupKind, Position,
};
use nox_check::check::analysis::effects::EffectState;
use nox_check::check::check::{BodyRef, Checker};
use nox_check::types::Type;
use nox_db::{Analysis, uri};
use nox_syntax::ast::Pos;
use nox_syntax::lexer::TokenKind;
use nox_syntax::line_index::PositionEncoding;
use rustc_hash::FxHashMap;

use crate::query::{self, CachedPackageViews, Declared, ModuleView};
use crate::query_json::Location;
use crate::sites::{self, SiteKind};
use crate::{convert, hover, symbols};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum NameAt {
    Declaration(Declared),
    Local(Location),
    None,
}

fn lookup_declared_qualified<'a>(
    declared: &'a [Declared],
    qualified_index: Option<&FxHashMap<String, usize>>,
    qualified: &str,
) -> Option<&'a Declared> {
    qualified_index.map_or_else(
        || {
            declared
                .iter()
                .find(|candidate| candidate.qualified == qualified)
        },
        |map| map.get(qualified).map(|&index| &declared[index]),
    )
}

fn find_token_name(
    checker: &Checker,
    view: &ModuleView<'_>,
    declared: &[Declared],
    qualified_index: Option<&FxHashMap<String, usize>>,
    cursor: Pos,
) -> NameAt {
    let tokens = &view.module.parsed.tokens;
    let index = symbols::find_token_index(tokens, cursor);
    let Some(token) = tokens.get(index) else {
        return NameAt::None;
    };
    let token_start = Pos {
        line: token.line,
        column: token.column,
    };
    if sites::is_before(cursor, token_start) || token.kind != TokenKind::TokIdent {
        return NameAt::None;
    }
    let Some(&scope_index) = checker.scope_index.get(view.module.path.as_str()) else {
        return NameAt::None;
    };
    let scope = &checker.scopes[scope_index];
    let name = token.text.as_str();
    let mut qualified = String::new();
    if index >= 2 && tokens[index - 1].text == "." {
        let prefix = tokens[index - 2].text.as_str();
        if let Some(module) = scope.modules.get(prefix) {
            qualified = format!("{module}.{name}");
        } else if let Some(Type::TEnum(enum_index)) = scope.types.get(prefix) {
            let info = &checker.enums[*enum_index];
            let enum_name = if info.generic >= 0 {
                checker.generics[info.generic].name.as_str()
            } else {
                info.name.as_str()
            };
            qualified = format!("{}.{enum_name}.{name}", info.module);
        }
    } else if let Some(ty) = scope.types.get(name) {
        qualified = query::describe_type(checker, ty);
    } else if let Some(&generic_index) = scope.generics.get(name) {
        qualified = format!("{}.{name}", checker.generics[generic_index].module);
    } else if let Some(&alias_index) = scope.aliases.get(name) {
        qualified = format!("{}.{name}", checker.aliases[alias_index].module);
    } else if let Some(&trait_index) = scope.traits.get(name) {
        qualified = format!("{}.{name}", checker.traits[trait_index].module);
    } else if let Some(&func_index) = scope.functions.get(name) {
        qualified = query::describe_function(checker, func_index);
    } else if let Some(&const_index) = scope.consts.get(name) {
        let info = &checker.consts[const_index];
        qualified = format!("{}.{}", info.module, info.name);
    }
    lookup_declared_qualified(declared, qualified_index, &qualified)
        .cloned()
        .map_or(NameAt::None, NameAt::Declaration)
}

#[must_use]
pub(crate) fn find_name_at(
    checker: &Checker,
    views: &[ModuleView<'_>],
    view_index: usize,
    declared: &[Declared],
    cursor: Pos,
) -> NameAt {
    find_name_at_with_lookup(checker, views, view_index, declared, None, cursor)
}

#[must_use]
pub(crate) fn find_name_at_cached(
    checker: &Checker,
    cached: &CachedPackageViews,
    views: &[ModuleView<'_>],
    view_index: usize,
    cursor: Pos,
) -> NameAt {
    find_name_at_with_lookup(
        checker,
        views,
        view_index,
        &cached.declared,
        Some(&cached.declared_by_qualified),
        cursor,
    )
}

fn find_name_at_with_lookup(
    checker: &Checker,
    views: &[ModuleView<'_>],
    view_index: usize,
    declared: &[Declared],
    qualified_index: Option<&FxHashMap<String, usize>>,
    cursor: Pos,
) -> NameAt {
    let view = &views[view_index];
    for site in view.sites.iter().rev() {
        let covers = !sites::is_before(cursor, site.start) && sites::is_before(cursor, site.end);
        if !covers {
            continue;
        }
        match site.kind {
            SiteKind::LocalSite => return NameAt::Local(query::site_location(view, site)),
            SiteKind::DeclarationSite => {
                if let Ok(decl_index) = usize::try_from(site.declaration) {
                    let start = declared.partition_point(|entry| entry.view < view_index);
                    if let Some(found) = declared[start..]
                        .iter()
                        .take_while(|entry| entry.view == view_index)
                        .find(|entry| {
                            entry.declaration == decl_index && entry.member == site.member
                        })
                    {
                        return NameAt::Declaration(found.clone());
                    }
                }
            }
            SiteKind::LabelSite => {}
            SiteKind::ExpressionSite | SiteKind::CalleeSite | SiteKind::VariantPatternSite => {
                if let Some(body_index) = query::find_node_body(view, site.node_id) {
                    let body_ref = query::find_site_ref(checker, view, site);
                    if let BodyRef::Local(local_index) = body_ref {
                        let body = &checker.bodies[body_index];
                        let local = &body.locals[*local_index];
                        if let Some(other) = views.iter().find(|v| v.module.path == body.module) {
                            return NameAt::Local(Location {
                                file: other.module.file.clone(),
                                start: local.name_pos,
                                end: symbols::pos_plus_chars(local.name_pos, &local.name),
                            });
                        }
                    } else {
                        let qualified = query::describe_ref(checker, body_ref);
                        if let Some(found) =
                            lookup_declared_qualified(declared, qualified_index, &qualified)
                        {
                            return NameAt::Declaration(found.clone());
                        }
                    }
                }
            }
        }
    }
    find_token_name(checker, view, declared, qualified_index, cursor)
}

#[must_use]
pub(crate) fn to_lsp_location_in_view(
    analysis: &Analysis,
    view: &ModuleView<'_>,
    location: &Location,
    encoding: PositionEncoding,
) -> Option<LspLocation> {
    let source = view.module.source.as_str();
    let uri_string = analysis
        .document_by_path(source)
        .map_or_else(|| uri::path_to_uri(source), |doc| doc.uri.clone());
    let uri = uri_string.parse().ok()?;
    let range = convert::to_lsp_range(
        &view.line_index,
        &view.module.parsed.text,
        location.start,
        location.end,
        encoding,
    );
    Some(LspLocation { uri, range })
}

#[must_use]
pub(crate) fn cursor_pos(
    view: &ModuleView<'_>,
    position: Position,
    encoding: PositionEncoding,
) -> Pos {
    convert::from_lsp_position(
        &view.line_index,
        &view.module.parsed.text,
        position,
        encoding,
    )
}

#[must_use]
pub(crate) fn list_references_cached(
    analysis: &Analysis,
    checker: &Checker,
    cached: &CachedPackageViews,
    views: &[ModuleView<'_>],
    found: &NameAt,
    include_declaration: bool,
    encoding: PositionEncoding,
) -> Vec<LspLocation> {
    list_references_with_cache(
        analysis,
        checker,
        Some(cached),
        views,
        found,
        include_declaration,
        encoding,
    )
}

fn list_references_with_cache(
    analysis: &Analysis,
    checker: &Checker,
    cached: Option<&CachedPackageViews>,
    views: &[ModuleView<'_>],
    found: &NameAt,
    include_declaration: bool,
    encoding: PositionEncoding,
) -> Vec<LspLocation> {
    let mut locations = Vec::new();
    if let NameAt::Declaration(declared) = found
        && let Ok(target) = query::find_target(checker, views, declared)
    {
        if include_declaration
            && let Some(view) = views.get(declared.view)
            && let Some(loc) = to_lsp_location_in_view(analysis, view, &declared.location, encoding)
        {
            locations.push(loc);
        }
        let uses = cached.map_or_else(
            || Cow::Owned(query::find_uses(checker, views, &target)),
            |cache| Cow::Borrowed(cache.uses_for(&target)),
        );
        for use_item in uses.iter() {
            if let Some(view) = views.get(use_item.view)
                && let Some(loc) =
                    to_lsp_location_in_view(analysis, view, &use_item.location, encoding)
            {
                locations.push(loc);
            }
        }
    }
    locations
}

#[must_use]
pub(crate) fn lsp_hover_at(
    checker: &Checker,
    effects: &EffectState,
    effects_known: bool,
    view: &ModuleView<'_>,
    cursor: Pos,
    encoding: PositionEncoding,
) -> Option<Hover> {
    let (markdown, location) =
        hover::answer_lsp_hover(checker, effects, effects_known, view, cursor)?;
    let range = convert::to_lsp_range(
        &view.line_index,
        &view.module.parsed.text,
        location.start,
        location.end,
        encoding,
    );
    Some(Hover {
        contents: HoverContents::Markup(MarkupContent {
            kind: MarkupKind::Markdown,
            value: markdown,
        }),
        range: Some(range),
    })
}

#[cfg(test)]
mod tests {
    use lsp_types::Position;
    use nox_db::{AnalysisHost, uri};
    use nox_syntax::line_index::PositionEncoding;

    #[test]
    fn definition_and_references_resolve_declaration_and_local_sites() {
        let narra_src = uri::clean_windows_path(&std::env::var("NARRA_SRC").expect("NARRA_SRC"));
        let pkg_dir = format!("{narra_src}/testdata/lsp/nav_definition");
        let main_uri = uri::path_to_uri(&format!("{pkg_dir}/src/main.nra"));
        let text_uri = uri::path_to_uri(&format!("{pkg_dir}/src/text.nra"));

        let mut host = AnalysisHost::new();
        let snap = host.snapshot();

        // Parameter LocalSite: `shape` at line 5, col 14 in main.nra
        let local_loc = crate::definition(
            &snap,
            &main_uri,
            Position::new(5, 14),
            PositionEncoding::Utf16,
        )
        .expect("ok")
        .expect("param location");
        assert_eq!(local_loc.uri.as_str(), main_uri);
        assert_eq!(local_loc.range.start, Position::new(5, 14));
        assert_eq!(local_loc.range.end, Position::new(5, 19));

        // DeclarationSite + references include_declaration on `helper` in text.nra (line 20, col 16)
        let decl_pos = Position::new(20, 16);
        let refs_with =
            crate::references(&snap, &text_uri, decl_pos, true, PositionEncoding::Utf16)
                .expect("ok")
                .expect("refs");
        assert_eq!(refs_with.len(), 2);
        assert_eq!(refs_with[0].uri.as_str(), text_uri);
        assert_eq!(refs_with[0].range.start, Position::new(20, 16));
        assert_eq!(refs_with[1].uri.as_str(), main_uri);
    }
}
