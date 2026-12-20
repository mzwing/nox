//! Import sorting, deduplication and `organize_imports` for `nox-fmt`

use std::cmp::Ordering;

use nox_syntax::ast::{ImportDecl, ImportName, Pos};
use nox_syntax::parser;
use nox_syntax::trivia::{Placement, TriviaKey};
use smol_str::SmolStr;

use crate::config::{FmtConfig, SortOrder};
use crate::doc::{self, DocArena, DocId};
use crate::fmt;
use crate::printer::{PrintContext, Printer};

struct ImportItem<'a> {
    anchor: TriviaKey,
    pos: Pos,
    alias: &'a str,
    names: Vec<ImportName>,
    path: &'a str,
    group: u8,
    verbatim: Option<DocId>,
}

/// Groups imports into `0 = std/*`, `1 = external package`, `2 = internal module`
fn classify_import(path: &str, package_name: Option<&str>) -> u8 {
    if path == "std" || path.starts_with("std/") {
        return 0;
    }
    if path.starts_with("./") || path.starts_with("../") {
        return 2;
    }
    if let Some(pkg) = package_name
        && (path == pkg
            || path
                .strip_prefix(pkg)
                .is_some_and(|rest| rest.starts_with('/')))
    {
        return 2;
    }
    1
}

fn cmp_case_insensitive(a: &str, b: &str) -> Ordering {
    a.to_ascii_lowercase()
        .cmp(&b.to_ascii_lowercase())
        .then_with(|| a.cmp(b))
}

const fn apply_order(ordering: Ordering, order: SortOrder) -> Ordering {
    match order {
        SortOrder::Asc => ordering,
        SortOrder::Desc => ordering.reverse(),
    }
}

fn sort_and_dedup_names(names: &mut Vec<ImportName>, order: SortOrder) {
    names.sort_by(|a, b| {
        let ord = cmp_case_insensitive(&a.name, &b.name)
            .then_with(|| cmp_case_insensitive(&a.local, &b.local));
        apply_order(ord, order)
    });
    names.dedup_by(|a, b| a.name == b.name && a.local == b.local);
}

fn merge_and_sort_chunk<'a>(
    mut printer: Printer<'a>,
    chunk: &[&'a ImportDecl],
    config: &FmtConfig,
) -> (Printer<'a>, Vec<ImportItem<'a>>) {
    let order = config.sort_imports.order;
    let pkg = config.package_name.as_deref();
    let mut merged: Vec<ImportItem<'a>> = Vec::with_capacity(chunk.len());

    for &decl in chunk {
        let anchor = TriviaKey::pos(b'i', decl.pos);
        if decl.alias.is_empty()
            && let Some(existing) = merged
                .iter_mut()
                .find(|item| item.alias.is_empty() && item.path == decl.path.as_str())
        {
            existing.names.extend(decl.names.iter().cloned());
            printer = printer.adopt_all_comments(anchor, existing.anchor);
            continue;
        }
        merged.push(ImportItem {
            anchor,
            pos: decl.pos,
            alias: decl.alias.as_str(),
            names: decl.names.clone(),
            path: decl.path.as_str(),
            group: classify_import(decl.path.as_str(), pkg),
            verbatim: None,
        });
    }

    for item in &mut merged {
        sort_and_dedup_names(&mut item.names, order);
    }

    merged.sort_by(|a, b| {
        let group_ord = a.group.cmp(&b.group);
        if group_ord != Ordering::Equal {
            return group_ord;
        }
        let path_ord = apply_order(cmp_case_insensitive(a.path, b.path), order);
        if path_ord != Ordering::Equal {
            return path_ord;
        }
        let kind_ord = a.alias.is_empty().cmp(&b.alias.is_empty());
        if kind_ord != Ordering::Equal {
            return kind_ord;
        }
        let tie = if a.alias.is_empty() {
            let a_first = a.names.first().map_or("", |n| n.name.as_str());
            let b_first = b.names.first().map_or("", |n| n.name.as_str());
            cmp_case_insensitive(a_first, b_first)
        } else {
            cmp_case_insensitive(a.alias, b.alias)
        };
        apply_order(tie, order)
    });

    (printer, merged)
}

fn preserved_import_doc(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    decl: &ImportDecl,
) -> Option<DocId> {
    printer.preserved_span_doc(
        docs,
        TriviaKey::pos(b'i', decl.pos),
        printer.offset(decl.pos),
        decl.pos.line,
    )
}

fn all_imports_in_range(printer: &Printer<'_>, imports: &[ImportDecl]) -> bool {
    if printer.ctx.range_lines.is_none() || imports.is_empty() {
        return true;
    }
    let Some(first) = imports.first() else {
        return true;
    };
    let Some(last) = imports.last() else {
        return true;
    };
    let end_line = printer
        .ctx
        .trivia
        .ends
        .get(&TriviaKey::pos(b'i', last.pos))
        .map_or(last.pos.line, |p| p.line);
    printer.in_format_range(first.pos.line, end_line)
}

/// Prints the file's imports section, sorting and merging named imports when `config.sort_imports.enable` is true
#[must_use]
pub(crate) fn print_imports_section(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    imports: &[ImportDecl],
    config: &FmtConfig,
) -> (DocId, bool) {
    if imports.is_empty() {
        return (DocId::EMPTY, false);
    }

    let should_sort = config.sort_imports.enable && all_imports_in_range(printer, imports);
    if !should_sort {
        let mut parts = Vec::with_capacity(imports.len() * 3);
        for (idx, decl) in imports.iter().enumerate() {
            let key = TriviaKey::pos(b'i', decl.pos);
            if idx > 0 {
                parts.push(DocId::HARD_LINE);
                if printer.has_blank_before(key) {
                    parts.push(DocId::HARD_LINE);
                }
            }
            if let Some(raw) = preserved_import_doc(docs, printer, decl) {
                parts.push(raw);
            } else {
                let import_doc = fmt::print_import_decl(docs, printer, decl);
                parts.push(printer.with_comments(docs, key, import_doc));
            }
        }
        return (docs.concat(parts), true);
    }

    let first_key = TriviaKey::pos(b'i', imports[0].pos);
    let (mut active, header_doc) = printer.split_file_header_comments(docs, first_key);

    let mut items: Vec<ImportItem<'_>> = Vec::with_capacity(imports.len());
    let mut chunk: Vec<&ImportDecl> = Vec::new();
    for decl in imports {
        if let Some(raw) = preserved_import_doc(docs, &active, decl) {
            if !chunk.is_empty() {
                let (next_printer, mut sorted) = merge_and_sort_chunk(active, &chunk, config);
                active = next_printer;
                items.append(&mut sorted);
                chunk.clear();
            }
            items.push(ImportItem {
                anchor: TriviaKey::pos(b'i', decl.pos),
                pos: decl.pos,
                alias: decl.alias.as_str(),
                names: decl.names.clone(),
                path: decl.path.as_str(),
                group: classify_import(decl.path.as_str(), config.package_name.as_deref()),
                verbatim: Some(raw),
            });
        } else {
            chunk.push(decl);
        }
    }
    if !chunk.is_empty() {
        let (next_printer, mut sorted) = merge_and_sort_chunk(active, &chunk, config);
        active = next_printer;
        items.append(&mut sorted);
    }

    let mut parts = Vec::with_capacity(items.len() * 3 + 1);
    if let Some(header) = header_doc {
        parts.push(header);
    }
    let mut prev_group = None;
    for (idx, item) in items.into_iter().enumerate() {
        if idx > 0 {
            parts.push(DocId::HARD_LINE);
            if config.sort_imports.newlines_between && prev_group.is_some_and(|g| g != item.group) {
                parts.push(DocId::HARD_LINE);
            }
        }
        prev_group = Some(item.group);
        if let Some(raw) = item.verbatim {
            parts.push(raw);
        } else {
            let synthetic = ImportDecl {
                pos: item.pos,
                alias: SmolStr::from(item.alias),
                alias_pos: item.pos,
                names: item.names,
                path: SmolStr::from(item.path),
                written_path: SmolStr::from(item.path),
            };
            let import_doc = fmt::print_import_decl(docs, &active, &synthetic);
            parts.push(active.with_comments(docs, item.anchor, import_doc));
        }
    }
    (docs.concat(parts), true)
}

/// Sorts and merges top-level imports in `text` while preserving declarations below them untouched
///
/// # Errors
/// Returns `line:column: message` on syntax errors or lost comments
pub fn organize_imports(text: &str, mut config: FmtConfig) -> Result<String, String> {
    let source = fmt::normalize_line_ends(text);
    let (parsed, trivia) =
        parser::parse_with_trivia(&source, 0).map_err(|diag| parser::format_diagnostic(&diag))?;
    if parsed.file.imports.is_empty() {
        return Ok(text.to_owned());
    }
    config.sort_imports.enable = true;

    let settings = config.settings();
    let ctx = PrintContext::new(&source, &parsed.file.arena, &trivia, settings);
    let printer = Printer::new(&ctx);

    let last_import = &parsed.file.imports[parsed.file.imports.len() - 1];
    let last_key = TriviaKey::pos(b'i', last_import.pos);
    let mut section_end = trivia
        .ends
        .get(&last_key)
        .map_or_else(|| printer.offset(last_import.pos), |&p| printer.offset(p));
    for attached in printer.get_attached(last_key) {
        if attached.placement == Placement::Trailing {
            let c_end = printer.offset(trivia.comments[attached.comment].end);
            if c_end > section_end {
                section_end = c_end;
            }
        }
    }
    let bytes = source.as_bytes();
    while section_end < bytes.len() && matches!(bytes[section_end], b' ' | b'\t' | b'\r') {
        section_end += 1;
    }

    let organized_header = doc::with_pooled_arena(|docs| {
        let (doc_id, _) = print_imports_section(docs, &printer, &parsed.file.imports, &config);
        doc::print_arena(docs, doc_id, settings.options)
    });
    let mut out = String::with_capacity(organized_header.len() + source.len() - section_end + 1);
    out.push_str(&organized_header);
    if section_end < source.len() {
        if bytes[section_end] != b'\n' {
            out.push('\n');
        }
        out.push_str(&source[section_end..]);
    } else {
        out.push('\n');
    }
    fmt::find_lost_comment(&trivia, &out, true)?;
    Ok(out)
}
