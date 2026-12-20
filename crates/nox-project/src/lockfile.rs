//! The `narra.lock` reader and writer, using the same TOML subset as `manifest.rs`

use std::cmp::Ordering;

use rustc_hash::FxHashSet;

use crate::manifest::{self, LoadError};
use crate::{depcache, textops};

/// One `[[package]]` record from `narra.lock`
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LockEntry {
    /// Package name
    pub name: String,
    /// Repository URL or local path
    pub git: String,
    /// The selected version
    pub version: String,
    /// The git tag the version was fetched from, `v<version>` or `<name>/v<version>`
    pub tag: String,
    /// The full commit hash of the tag
    pub commit: String,
    /// The git tree hash of that commit
    pub content: String,
    /// The upstream checkout of a C package (`[c]` `git` and `tag`); empty for other packages
    pub c_git: String,
    /// Upstream git tag for the C source checkout, or empty
    pub c_tag: String,
    /// Full commit hash of `c_tag`, or empty
    pub c_commit: String,
    /// Git tree hash of `c_commit`, or empty
    pub c_content: String,
}

const LOCK_HEADER: &str = "# narra.lock: written by narrac. Do not edit.\n";

fn lock_error(line: usize, code: &str, message: String) -> LoadError {
    LoadError::new(
        code,
        "narra.lock",
        i32::try_from(line).unwrap_or(i32::MAX),
        1,
        message,
    )
}

/// Parses `narra.lock` entries
///
/// # Errors
///
/// Returns `E0437` for malformed lines or values, `E0438` for missing/repeated/unknown keys or
/// mismatched tags, and `E0439` for duplicate entries on the same compatibility line
pub fn parse_lock(text: &str) -> Result<Vec<LockEntry>, LoadError> {
    let mut entries = Vec::new();
    let mut open = false;
    let mut entry_line = 0;
    let mut current = LockEntry::default();
    let mut seen = FxHashSet::default();
    let mut seen_keys = FxHashSet::default();
    let lines: Vec<&str> = text.split('\n').collect();
    // One iteration past the end acts as a closing `[[package]]` for the final entry
    for index in 0..=lines.len() {
        let line_number = index + 1;
        let line = if index < lines.len() {
            textops::trim(manifest::strip_comment(lines[index]))
        } else {
            "[[package]]"
        };
        if line.is_empty() {
            continue;
        }
        if line == "[[package]]" {
            if open {
                if let Some(missing) =
                    missing_key(&current).or_else(|| missing_upstream_key(&current))
                {
                    return Err(lock_error(
                        entry_line,
                        "E0438",
                        format!(
                            "entry {} is missing the key {missing}",
                            quote_toml(&current.name)
                        ),
                    ));
                }
                let plain_tag = format!("v{}", current.version);
                let member_tag = format!("{}/v{}", current.name, current.version);
                if current.tag != plain_tag && current.tag != member_tag {
                    return Err(lock_error(
                        entry_line,
                        "E0438",
                        format!(
                            "entry {} has the tag {}, which is not the tag of version {}",
                            quote_toml(&current.name),
                            quote_toml(&current.tag),
                            current.version
                        ),
                    ));
                }
                // One package may have one entry per compatibility line
                let line_key = manifest::find_compatibility_line(&current.version);
                if !seen.insert(format!("{}@{line_key}", current.name)) {
                    return Err(lock_error(
                        entry_line,
                        "E0439",
                        format!(
                            "two entries are named {} on line {line_key}",
                            quote_toml(&current.name)
                        ),
                    ));
                }
                entries.push(std::mem::take(&mut current));
            }
            open = index < lines.len();
            entry_line = line_number;
            seen_keys.clear();
            current = LockEntry::default();
            continue;
        }
        if !open {
            return Err(lock_error(
                line_number,
                "E0437",
                "bad line: expected `[[package]]`".to_owned(),
            ));
        }
        let Some(equals_at) = line.find('=') else {
            return Err(lock_error(
                line_number,
                "E0437",
                "bad line: expected `key = \"value\"`".to_owned(),
            ));
        };
        let key = textops::trim(&line[..equals_at]);
        let raw = textops::trim(&line[equals_at + 1..]);
        let (value, consumed) = manifest::parse_string(raw).map_err(|message| {
            lock_error(line_number, "E0437", format!("bad line: {key}: {message}"))
        })?;
        if !textops::trim(&raw[consumed..]).is_empty() {
            return Err(lock_error(
                line_number,
                "E0437",
                format!("bad line: {key}: unexpected text after the string"),
            ));
        }
        if !seen_keys.insert(key.to_owned()) {
            return Err(lock_error(
                line_number,
                "E0438",
                format!("entry {} repeats the key {key}", quote_toml(&current.name)),
            ));
        }
        if let Some(problem) = find_value_problem(key, &value) {
            return Err(lock_error(
                line_number,
                "E0437",
                format!("bad line: {key} {problem}"),
            ));
        }
        match key {
            "name" => current.name = value,
            "git" => current.git = value,
            "version" => current.version = value,
            "tag" => current.tag = value,
            "commit" => current.commit = value,
            "content" => current.content = value,
            "c_git" => current.c_git = value,
            "c_tag" => current.c_tag = value,
            "c_commit" => current.c_commit = value,
            "c_content" => current.c_content = value,
            _ => {
                return Err(lock_error(
                    line_number,
                    "E0438",
                    format!(
                        "entry {} has the unknown key {key}",
                        quote_toml(&current.name)
                    ),
                ));
            }
        }
    }
    Ok(entries)
}

fn compare_entries(first: &LockEntry, second: &LockEntry) -> Ordering {
    first
        .name
        .cmp(&second.name)
        .then_with(|| depcache::compare_versions(&first.version, &second.version))
}

/// Formats `entries` in deterministic `narra.lock` order
#[must_use]
pub fn format_lock(entries: &[LockEntry]) -> String {
    use std::fmt::Write as _;

    let mut order: Vec<usize> = (0..entries.len()).collect();
    order.sort_by(|&first, &second| compare_entries(&entries[first], &entries[second]));
    let mut out = String::from(LOCK_HEADER);
    for index in order {
        let entry = &entries[index];
        out.push_str("\n[[package]]\n");
        writeln!(out, "name = {}", quote_toml(&entry.name)).expect("writing to String");
        writeln!(out, "git = {}", quote_toml(&entry.git)).expect("writing to String");
        writeln!(out, "version = {}", quote_toml(&entry.version)).expect("writing to String");
        writeln!(out, "tag = {}", quote_toml(&entry.tag)).expect("writing to String");
        writeln!(out, "commit = {}", quote_toml(&entry.commit)).expect("writing to String");
        writeln!(out, "content = {}", quote_toml(&entry.content)).expect("writing to String");
        if !entry.c_git.is_empty() {
            writeln!(out, "c_git = {}", quote_toml(&entry.c_git)).expect("writing to String");
            writeln!(out, "c_tag = {}", quote_toml(&entry.c_tag)).expect("writing to String");
            writeln!(out, "c_commit = {}", quote_toml(&entry.c_commit)).expect("writing to String");
            writeln!(out, "c_content = {}", quote_toml(&entry.c_content))
                .expect("writing to String");
        }
    }
    out
}

const fn missing_key(entry: &LockEntry) -> Option<&'static str> {
    if entry.name.is_empty() {
        Some("name")
    } else if entry.git.is_empty() {
        Some("git")
    } else if entry.version.is_empty() {
        Some("version")
    } else if entry.tag.is_empty() {
        Some("tag")
    } else if entry.commit.is_empty() {
        Some("commit")
    } else if entry.content.is_empty() {
        Some("content")
    } else {
        None
    }
}

const fn missing_upstream_key(entry: &LockEntry) -> Option<&'static str> {
    // The four upstream keys come together, or none of them is there
    if entry.c_git.is_empty()
        && entry.c_tag.is_empty()
        && entry.c_commit.is_empty()
        && entry.c_content.is_empty()
    {
        None
    } else if entry.c_git.is_empty() {
        Some("c_git")
    } else if entry.c_tag.is_empty() {
        Some("c_tag")
    } else if entry.c_commit.is_empty() {
        Some("c_commit")
    } else if entry.c_content.is_empty() {
        Some("c_content")
    } else {
        None
    }
}

fn find_value_problem(key: &str, value: &str) -> Option<&'static str> {
    match key {
        "name" if !manifest::is_valid_package_name(value) => Some("is not a package name"),
        "git" | "c_git" if value.is_empty() => Some("is not a repository URL"),
        "tag" | "c_tag" if value.is_empty() => Some("is not a tag"),
        "commit" | "content" | "c_commit" | "c_content" if !textops::is_hash(value) => {
            Some("is not a hash")
        }
        "version" if !manifest::is_version(value) => Some("is not MAJOR.MINOR.PATCH"),
        _ => None,
    }
}

fn quote_toml(text: &str) -> String {
    use std::fmt::Write as _;

    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            ch if (ch as u32) < 32 || (ch as u32) == 127 => {
                write!(out, "\\u{:04x}", ch as u32).expect("writing to String");
            }
            ch => out.push(ch),
        }
    }
    out.push('"');
    out
}
