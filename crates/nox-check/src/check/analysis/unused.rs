//! Unused-import (E0946) and unused-private-function (E0947) checks (`check/unused.nra`)

use std::sync::Arc;

use nox_syntax::ast::{ImportDecl, ImportName, Pos};
use nox_syntax::fixes::{Edit, create_fix, insert_at};
use rustc_hash::FxHashSet;
use smol_str::SmolStr;

use crate::check::check::{BodyInfo, BodyRef, BodyRoot, Checker, enter, report_error_fix};

pub(crate) fn report_unused_top_level(checker: &mut Checker) {
    if !checker.errors.is_empty() {
        return;
    }
    let used = find_used_functions(checker);
    for scope in 0..checker.scopes.len() {
        if !checker.scopes[scope].is_source {
            continue;
        }
        let saved = enter(checker, scope);
        report_unused_imports(checker, scope);
        report_unused_functions(checker, scope, &used);
        enter(checker, saved);
    }
}

fn report_unused_imports(checker: &mut Checker, scope: i32) {
    let facts = Arc::clone(&checker.scopes[scope].facts);
    let imports = Arc::clone(&checker.scopes[scope].imports);
    let mut lines: Option<Vec<&str>> = None;

    for import_decl in imports.iter() {
        if !import_decl.alias.is_empty() {
            if !is_unused_name(&facts.referenced, &import_decl.alias) {
                continue;
            }
            let lines_ref = lines.get_or_insert_with(|| facts.source.split('\n').collect());
            report_error_fix(
                checker,
                import_decl.alias_pos,
                "E0946",
                vec![create_fix(
                    "remove the import",
                    vec![remove_import(lines_ref, import_decl)],
                )],
                &unused_import_message(&import_decl.alias),
            );
            continue;
        }

        let unused: Vec<usize> = import_decl
            .names
            .iter()
            .enumerate()
            .filter_map(|(index, item)| {
                is_unused_name(&facts.referenced, &item.local).then_some(index)
            })
            .collect();
        if unused.is_empty() {
            continue;
        }
        let lines_ref = lines.get_or_insert_with(|| facts.source.split('\n').collect());
        let removes_all = unused.len() == import_decl.names.len();
        for index in unused {
            let import_name = &import_decl.names[index];
            let fix = if removes_all {
                create_fix(
                    "remove the import",
                    vec![remove_import(lines_ref, import_decl)],
                )
            } else {
                create_fix(
                    format!("remove {} from the import", import_name.local),
                    vec![remove_import_name(&import_decl.names, index)],
                )
            };
            report_error_fix(
                checker,
                import_name.pos,
                "E0946",
                vec![fix],
                &unused_import_message(&import_name.local),
            );
        }
    }
}

fn is_unused_name(referenced: &FxHashSet<SmolStr>, name: &str) -> bool {
    !name.is_empty() && !name.starts_with('_') && !referenced.contains(name)
}

fn unused_import_message(name: &str) -> String {
    format!(
        "\"{name}\" is imported but never used; remove it, or import it as \"_{name}\" to mark it as unused on purpose"
    )
}

fn has_quote_outside_comment(line: &str) -> bool {
    let code = line.split_once("//").map_or(line, |(before, _)| before);
    code.contains('"')
}

fn remove_import(lines: &[&str], import_decl: &ImportDecl) -> Edit {
    // The import ends on the line that holds its path, the only line of it with a quote outside
    // a comment
    let mut last_line = import_decl.pos.line;
    while let Ok(line_usize) = usize::try_from(last_line)
        && line_usize < lines.len()
        && let Some(line) = lines.get(line_usize - 1)
        && !has_quote_outside_comment(line)
    {
        last_line += 1;
    }
    Edit {
        start: Pos {
            line: import_decl.pos.line,
            column: 1,
        },
        end: Pos {
            line: last_line + 1,
            column: 1,
        },
        text: String::new(),
    }
}

const fn remove_import_name(names: &[ImportName], index: usize) -> Edit {
    // Delete the name with its comma: up to the next name, or after the last one from the end
    // of the name before
    if index + 1 < names.len() {
        Edit {
            start: names[index].pos,
            end: names[index + 1].pos,
            text: String::new(),
        }
    } else {
        Edit {
            start: names[index - 1].end,
            end: names[index].end,
            text: String::new(),
        }
    }
}

fn find_used_functions(checker: &Checker) -> Vec<bool> {
    let mut used = vec![false; checker.functions.0.len()];
    // Marks, by Checker.functions index, the functions that a body other than their own refers to
    for body in &checker.bodies {
        for body_ref in &body.refs {
            if let BodyRef::Function(func_index) = *body_ref
                && let Ok(slot) = usize::try_from(func_index)
                && slot < used.len()
                && !is_own_body(checker, body, func_index)
            {
                used[slot] = true;
            }
        }
    }
    // A function a binary names as its entry is the entry check's concern, even when private
    for target in &checker.entry_targets {
        for (slot, info) in checker.functions.0.iter().enumerate() {
            if info.module == target.module && info.name == target.name {
                used[slot] = true;
            }
        }
    }
    // A Shape call on a prelude type reaches std/shape functions by name
    for (slot, info) in checker.functions.0.iter().enumerate() {
        if info.module == "std/shape"
            && (info.name.ends_with("ToValue") || info.name.ends_with("FromValue"))
        {
            used[slot] = true;
        }
    }
    used
}

fn is_own_body(checker: &Checker, body: &BodyInfo, func_index: i32) -> bool {
    let info = &checker.functions[func_index];
    if let BodyRoot::RootFunc(declaration) = &body.root {
        body.kind == "func" && body.module == info.module && declaration.pos == info.declaration.pos
    } else {
        false
    }
}

fn report_unused_functions(checker: &mut Checker, scope: i32, used: &[bool]) {
    let source = Arc::clone(&checker.scopes[scope].facts.source);
    let mut lines: Option<Vec<&str>> = None;

    let candidates: Vec<(SmolStr, Pos)> = checker
        .functions
        .0
        .iter()
        .enumerate()
        .filter_map(|(slot, info)| {
            if info.scope != scope || info.declaration.exported || used[slot] {
                return None;
            }
            // A member of an implement block on a generic type is reached through its trait
            if info.name.starts_with('_')
                || info.declaration.body.is_none()
                || info.self_type.is_some()
            {
                return None;
            }
            Some((info.name.clone(), info.declaration.pos))
        })
        .collect();

    for (name, decl_pos) in candidates {
        let lines_ref = lines.get_or_insert_with(|| source.split('\n').collect());
        let name_uses = find_name_uses(lines_ref, decl_pos, &name);
        let mut pos = decl_pos;
        let mut fixes = Vec::new();
        if let Some(&first) = name_uses.first() {
            pos = first;
            let edits = name_uses
                .into_iter()
                .map(|use_pos| insert_at(use_pos, "_"))
                .collect();
            fixes.push(create_fix(format!("rename to _{name}"), edits));
        }
        report_error_fix(
            checker,
            pos,
            "E0947",
            fixes,
            &format!(
                "private function \"{name}\" is never used; remove it, or name it \"_{name}\" to mark it as unused on purpose"
            ),
        );
    }
}

fn find_name_uses(lines: &[&str], start: Pos, name: &str) -> Vec<Pos> {
    // Scans from the declaration at start to the first line after it that starts with `}`
    let mut found = Vec::new();
    let name_chars: Vec<char> = name.chars().collect();
    let name_len = name_chars.len();
    let start_line = usize::try_from(start.line).unwrap_or(1);

    for line_number in start_line..=lines.len() {
        let chars: Vec<char> = lines[line_number - 1].chars().collect();
        let count = chars.len();
        let mut index = if line_number == start_line {
            usize::try_from(start.column - 1).unwrap_or(0)
        } else {
            0
        };
        while index < count {
            let character = chars[index];
            if character == '/' && index + 1 < count && chars[index + 1] == '/' {
                break;
            }
            if character == '"' || character == '\'' {
                index = skip_quoted(&chars, index);
                continue;
            }
            if !is_word_character(character) {
                index += 1;
                continue;
            }
            let mut end = index;
            while end < count && is_word_character(chars[end]) {
                end += 1;
            }
            let after_dot = index > 0 && chars[index - 1] == '.';
            if !after_dot
                && end - index == name_len
                && chars[index..end] == name_chars[..]
                && let Ok(line_i32) = i32::try_from(line_number)
                && let Ok(col_i32) = i32::try_from(index + 1)
            {
                found.push(Pos {
                    line: line_i32,
                    column: col_i32,
                });
            }
            index = end;
        }
        if line_number > start_line && chars.first() == Some(&'}') {
            break;
        }
    }
    found
}

const fn skip_quoted(chars: &[char], index: usize) -> usize {
    let quote = chars[index];
    let mut next = index + 1;
    while next < chars.len() {
        if chars[next] == '\\' {
            next += 2;
            continue;
        }
        if chars[next] == quote {
            return next + 1;
        }
        next += 1;
    }
    chars.len()
}

const fn is_word_character(character: char) -> bool {
    character.is_ascii_alphanumeric() || character == '_'
}
