//! Trivia text dump and consistency checks, ported from `syntax/triviadump.nra`

use crate::ast::Pos;
use crate::lexer::{self, Token};
use crate::trivia::{self, CommentKind, Placement, Trivia, TriviaKey};
use crate::{astdump, parser};

const fn get_kind_name_trivia(kind: CommentKind) -> &'static str {
    match kind {
        CommentKind::Line => "Line",
        CommentKind::Block => "Block",
        CommentKind::Doc => "Doc",
    }
}

const fn get_placement_name(placement: Placement) -> &'static str {
    match placement {
        Placement::Leading => "leading",
        Placement::Trailing => "trailing",
        Placement::Dangling => "dangling",
    }
}

fn format_pos(pos: Pos) -> String {
    format!("{}:{}", pos.line, pos.column)
}

fn flush_padded_digits(out: &mut String, digits: &mut String) {
    use std::fmt::Write as _;

    if !digits.is_empty() {
        let _ = write!(out, "{digits:0>8}");
        digits.clear();
    }
}

fn pad_numbers(key: &str) -> String {
    if key == "file" {
        return String::from(" file");
    }
    let mut out = String::with_capacity(key.len() + 16);
    let mut digits = String::new();
    for character in key.chars() {
        if character.is_ascii_digit() {
            digits.push(character);
        } else {
            flush_padded_digits(&mut out, &mut digits);
            out.push(character);
        }
    }
    flush_padded_digits(&mut out, &mut digits);
    out
}

fn sort_keys(keys: impl Iterator<Item = TriviaKey>) -> Vec<(TriviaKey, String)> {
    let mut items: Vec<(TriviaKey, String, String)> = keys
        .map(|key| {
            let label = key.to_string();
            let padded = pad_numbers(&label);
            (key, padded, label)
        })
        .collect();
    items.sort_by(|left, right| left.1.cmp(&right.1));
    items
        .into_iter()
        .map(|(key, _, label)| (key, label))
        .collect()
}

/// Formats comments, attachments, blank lines, parenthesized ids, and node ends into a deterministic text dump
#[must_use]
pub fn dump(trivia: &Trivia) -> String {
    use std::fmt::Write as _;

    let mut out = String::new();
    for (index, comment) in trivia.comments.iter().enumerate() {
        let where_str = if comment.own_line { "own" } else { "inline" };
        let _ = writeln!(
            out,
            "comment {index} {} {}-{} {where_str} \"{}\"",
            get_kind_name_trivia(comment.kind),
            format_pos(comment.pos),
            format_pos(comment.end),
            lexer::escape_text(&comment.text)
        );
    }
    for (key, label) in sort_keys(trivia.attached.keys().copied()) {
        if let Some(list) = trivia.attached.get(&key) {
            for item in list {
                let _ = writeln!(
                    out,
                    "attached {label} {} {}",
                    get_placement_name(item.placement),
                    item.comment
                );
            }
        }
    }
    for (_, label) in sort_keys(trivia.blank_before.iter().copied()) {
        let _ = writeln!(out, "blank {label}");
    }
    for (_, label) in sort_keys(trivia.parenthesized.iter().copied().map(TriviaKey::id)) {
        let _ = writeln!(out, "paren {label}");
    }
    for (key, label) in sort_keys(trivia.ends.keys().copied()) {
        if let Some(end) = trivia.ends.get(&key) {
            let _ = writeln!(out, "end {label} {}", format_pos(*end));
        }
    }
    out
}

fn is_same_tokens(left: &[Token], right: &[Token]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    left.iter().zip(right.iter()).all(|(first, second)| {
        first.kind == second.kind
            && first.text == second.text
            && first.line == second.line
            && first.column == second.column
            && first.end_line == second.end_line
            && first.end_column == second.end_column
    })
}

/// Verifies that trivia-tracked lexing and parsing match plain parsing and attach every comment once, returning a mismatch description if not
#[must_use]
pub fn check(source: &str) -> Option<String> {
    let plain = parser::parse(source, 0);
    let traced = parser::parse_with_trivia(source, 0);
    match (plain, traced) {
        (Err(diagnostic), Err(traced_diagnostic)) => {
            if parser::format_diagnostic(&diagnostic)
                != parser::format_diagnostic(&traced_diagnostic)
            {
                return Some(String::from("the errors differ"));
            }
            None
        }
        (Err(_), Ok(_)) => Some(String::from("parseWithTrivia succeeded where parse failed")),
        (Ok(_), Err(traced_diagnostic)) => Some(format!(
            "parseWithTrivia failed where parse succeeded: {}",
            parser::format_diagnostic(&traced_diagnostic)
        )),
        (Ok(plain_parsed), Ok((parsed, trivia))) => {
            if astdump::dump(&plain_parsed.file) != astdump::dump(&parsed.file) {
                return Some(String::from("the tree dumps differ"));
            }
            if plain_parsed.next_id != parsed.next_id {
                return Some(String::from("nextId differs"));
            }
            if let (Ok(plain_tokens), Ok((kept_tokens, _))) =
                (lexer::lex(source), lexer::lex_with_comments(source))
                && !is_same_tokens(&plain_tokens, &kept_tokens)
            {
                return Some(String::from("the tokens differ"));
            }
            trivia::check_attached(&trivia)
        }
    }
}
