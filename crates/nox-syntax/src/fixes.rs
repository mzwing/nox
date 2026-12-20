//! Fix suggestions, ported from `driver/fixes.nra`

use crate::ast::Pos;

/// Standard library module paths by default alias, for add-import fixes
pub const STD_ALIAS_PATHS: &[(&str, &str)] = &[
    ("Arrays", "std/array"),
    ("Maps", "std/map"),
    ("Boxes", "std/box"),
    ("Ranges", "std/range"),
    ("Options", "std/option"),
    ("Results", "std/result"),
    ("Str", "std/string"),
    ("Int", "std/int"),
    ("Float", "std/float"),
    ("Char", "std/char"),
    ("Env", "std/env"),
    ("Fs", "std/fs"),
    ("Process", "std/process"),
    ("Test", "std/test"),
    ("Io", "std/io"),
    ("Path", "std/path"),
    ("Build", "std/build"),
];

/// Looks up the `std/*` module path for a default import alias such as `Str` or `Arrays`
#[must_use]
pub fn std_alias_path(alias: &str) -> Option<&'static str> {
    STD_ALIAS_PATHS
        .iter()
        .find_map(|&(key, path)| (key == alias).then_some(path))
}

/// Single source replacement spanning `[start, end)` in 1-based line/column positions
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Edit {
    /// Inclusive start position of the replaced range
    pub start: Pos,
    /// Exclusive end position of the replaced range
    pub end: Pos,
    /// Replacement source text; empty to delete the range
    pub text: String,
}

/// Named quick-fix action composed of non-overlapping text edits
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fix {
    /// Short user-facing description of the edit
    pub title: String,
    /// Source edits applied together for this fix
    pub edits: Vec<Edit>,
}

/// Constructs an `Edit` replacing `[start, end)` with `text`
#[must_use]
pub fn create_edit(start: Pos, end: Pos, text: impl Into<String>) -> Edit {
    Edit {
        start,
        end,
        text: text.into(),
    }
}

/// Constructs a `Fix` with the given display title and edit list
#[must_use]
pub fn create_fix(title: impl Into<String>, edits: Vec<Edit>) -> Fix {
    Fix {
        title: title.into(),
        edits,
    }
}

/// Shifts `pos` horizontally by `count` scalar columns on the same line
#[must_use]
pub const fn move_column(pos: Pos, count: i32) -> Pos {
    Pos {
        line: pos.line,
        column: pos.column + count,
    }
}

/// Constructs a zero-width `Edit` inserting `text` at `pos`
#[must_use]
pub fn insert_at(pos: Pos, text: impl Into<String>) -> Edit {
    Edit {
        start: pos,
        end: pos,
        text: text.into(),
    }
}

/// Builds a fix replacing single quotes at `open` and `close` with double quotes when `raw` needs no re-escaping
#[must_use]
pub fn build_quote_fix(open: Pos, close: Pos, raw: &str) -> Vec<Fix> {
    if raw.contains('\\') || raw.contains('"') {
        return Vec::new();
    }
    vec![create_fix(
        "use double quotes",
        vec![
            Edit {
                start: open,
                end: move_column(open, 1),
                text: String::from("\""),
            },
            Edit {
                start: close,
                end: move_column(close, 1),
                text: String::from("\""),
            },
        ],
    )]
}

/// Builds a fix deleting a stray semicolon at `pos`
#[must_use]
pub fn build_remove_semicolon_fix(pos: Pos) -> Vec<Fix> {
    vec![create_fix(
        "remove the semicolon",
        vec![Edit {
            start: pos,
            end: move_column(pos, 1),
            text: String::new(),
        }],
    )]
}

/// Builds a fix replacing a semicolon at `pos` with a comma
#[must_use]
pub fn build_semicolon_to_comma_fix(pos: Pos) -> Vec<Fix> {
    vec![create_fix(
        "replace the semicolon with a comma",
        vec![Edit {
            start: pos,
            end: move_column(pos, 1),
            text: String::from(","),
        }],
    )]
}

/// Builds a fix replacing a semicolon and `blanks` following spaces at `pos` with a newline and `indent`
#[must_use]
pub fn build_semicolon_to_line_break_fix(pos: Pos, blanks: i32, indent: &str) -> Vec<Fix> {
    vec![create_fix(
        "replace the semicolon with a line break",
        vec![Edit {
            start: pos,
            end: move_column(pos, 1 + blanks),
            text: format!("\n{indent}"),
        }],
    )]
}

/// Builds a fix prefixing a bare enum constructor at `pos` with `enum_name.`
#[must_use]
pub fn build_qualify_fix(pos: Pos, enum_name: &str) -> Fix {
    create_fix(
        format!("qualify the constructor with {enum_name}"),
        vec![insert_at(pos, format!("{enum_name}."))],
    )
}

/// Escapes `text` for use inside a Narra template literal, returning `None` if it contains unescaped control characters
#[must_use]
pub fn build_template_escape(text: &str) -> Option<String> {
    let mut out = String::with_capacity(text.len());
    for character in text.chars() {
        match character {
            '\\' | '`' | '$' => {
                out.push('\\');
                out.push(character);
            }
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            c if c < ' ' || c == '\x7f' => return None,
            c => out.push(c),
        }
    }
    Some(out)
}

fn find_offset(characters: &[char], line_starts: &[usize], pos: Pos) -> usize {
    if pos.line < 1 {
        return 0;
    }
    let Ok(line_index) = usize::try_from(pos.line - 1) else {
        return 0;
    };
    if line_index >= line_starts.len() {
        return characters.len();
    }
    let start = line_starts[line_index];
    let mut line_end = start;
    while line_end < characters.len() && characters[line_end] != '\n' {
        line_end += 1;
    }
    let col_offset = isize::try_from(pos.column - 1).unwrap_or(0);
    if col_offset <= 0 {
        return start;
    }
    start
        .saturating_add(col_offset.cast_unsigned())
        .min(line_end)
}

fn find_line_starts(characters: &[char]) -> Vec<usize> {
    let mut starts = vec![0];
    for (index, &character) in characters.iter().enumerate() {
        if character == '\n' {
            starts.push(index + 1);
        }
    }
    starts
}

/// Apply non-overlapping edits from end to start so earlier offsets remain valid
#[must_use]
pub fn apply_fix(source: &str, fix: &Fix) -> String {
    let characters: Vec<char> = source.chars().collect();
    let line_starts = find_line_starts(&characters);
    let mut order: Vec<usize> = (0..fix.edits.len()).collect();
    order.sort_by(|&first, &second| {
        let first_start = find_offset(&characters, &line_starts, fix.edits[first].start);
        let second_start = find_offset(&characters, &line_starts, fix.edits[second].start);
        second_start.cmp(&first_start)
    });
    let mut result = characters.clone();
    for edit_index in order {
        let edit = &fix.edits[edit_index];
        let edit_start = find_offset(&characters, &line_starts, edit.start);
        let edit_end = find_offset(&characters, &line_starts, edit.end);
        result.splice(edit_start..edit_end, edit.text.chars());
    }
    result.into_iter().collect()
}
