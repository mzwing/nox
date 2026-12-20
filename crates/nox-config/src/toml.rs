//! Line-oriented TOML subset helpers shared across `nox` config loaders

const MAX_TOML_BYTES: usize = 4 * 1024 * 1024;

/// Scans `text` outside single- or double-quoted strings, stopping on the first byte where
/// `on_byte(index, byte)` returns `true`
pub fn scan_outside_quotes(
    text: &str,
    mut on_byte: impl FnMut(usize, u8) -> bool,
) -> Option<usize> {
    let mut quote = 0_u8;
    let mut escaped = false;
    for (idx, &byte) in text.as_bytes().iter().enumerate() {
        if quote != 0 {
            if escaped {
                escaped = false;
            } else if byte == b'\\' && quote == b'"' {
                escaped = true;
            } else if byte == quote {
                quote = 0;
            }
        } else if byte == b'"' || byte == b'\'' {
            quote = byte;
        } else if on_byte(idx, byte) {
            return Some(idx);
        }
    }
    None
}

/// Strips a `# ...` comment outside quotes from a single TOML line
#[must_use]
pub fn strip_comment(line: &str) -> &str {
    scan_outside_quotes(line, |_, byte| byte == b'#').map_or(line, |idx| &line[..idx])
}

/// Returns net `[` minus `]` depth outside quoted strings
#[must_use]
pub fn bracket_balance(text: &str) -> isize {
    let mut balance = 0_isize;
    let _ = scan_outside_quotes(text, |_, byte| {
        if byte == b'[' {
            balance += 1;
        } else if byte == b']' {
            balance -= 1;
        }
        false
    });
    balance
}

/// Collects non-empty logical TOML entries with 1-based start line numbers, joining multiline arrays
///
/// # Errors
/// Returns `<file_label>:<line>: <message>` if `text` exceeds 4 MiB or contains an unclosed `[`
pub fn collect_logical_lines(text: &str, file_label: &str) -> Result<Vec<(usize, String)>, String> {
    if text.len() > MAX_TOML_BYTES {
        return Err(format!("{file_label}:1: config file exceeds 4 MiB limit"));
    }
    let mut out = Vec::new();
    let mut pending: Option<(usize, String, isize)> = None;
    for (idx, raw_line) in text.lines().enumerate() {
        let line_no = idx + 1;
        let stripped = strip_comment(raw_line).trim();
        if let Some((start_line, mut buf, balance)) = pending.take() {
            if !stripped.is_empty() {
                if !buf.is_empty() {
                    buf.push(' ');
                }
                buf.push_str(stripped);
            }
            let next_balance = balance + bracket_balance(stripped);
            if next_balance <= 0 {
                out.push((start_line, buf));
            } else {
                pending = Some((start_line, buf, next_balance));
            }
            continue;
        }
        if stripped.is_empty() {
            continue;
        }
        let is_header = stripped.starts_with('[') && stripped.ends_with(']');
        if !is_header {
            let balance = bracket_balance(stripped);
            if balance > 0 {
                pending = Some((line_no, stripped.to_owned(), balance));
                continue;
            }
        }
        out.push((line_no, stripped.to_owned()));
    }
    if let Some((start_line, ..)) = pending {
        return Err(format!("{file_label}:{start_line}: unclosed `[`"));
    }
    Ok(out)
}

/// Parses `[section]` as `(false, name)` or `[[array_section]]` as `(true, name)`
#[must_use]
pub fn table_header_name(entry: &str) -> Option<(bool, &str)> {
    if let Some(table) = entry.strip_prefix("[[").and_then(|s| s.strip_suffix("]]")) {
        return Some((true, table.trim()));
    }
    entry
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .map(|table| (false, table.trim()))
}

/// Splits a `key = value` statement on the first `=` outside quotes
#[must_use]
pub fn split_key_value(entry: &str) -> Option<(&str, &str)> {
    scan_outside_quotes(entry, |_, byte| byte == b'=').map(|idx| (&entry[..idx], &entry[idx + 1..]))
}

/// Parses an unquoted or quoted TOML key
///
/// # Errors
/// Returns `<file_label>:<line>: <message>` on an empty or malformed key
pub fn parse_key(raw: &str, file_label: &str, line: usize) -> Result<String, String> {
    let trimmed = raw.trim();
    if trimmed.starts_with('"') || trimmed.starts_with('\'') {
        return parse_string(trimmed, file_label, line);
    }
    if trimmed.is_empty() {
        return Err(format!("{file_label}:{line}: empty key"));
    }
    Ok(trimmed.to_owned())
}

/// Parses a single-line single- or double-quoted TOML string literal
///
/// # Errors
/// Returns `<file_label>:<line>: <message>` on invalid syntax or unsupported escapes
pub fn parse_string(raw: &str, file_label: &str, line: usize) -> Result<String, String> {
    let trimmed = raw.trim();
    if let Some(rest) = trimmed.strip_prefix('\'') {
        let Some(end) = rest.find('\'') else {
            return Err(format!("{file_label}:{line}: expected string literal"));
        };
        if !rest[end + 1..].trim().is_empty() {
            return Err(format!("{file_label}:{line}: expected string literal"));
        }
        return Ok(rest[..end].to_owned());
    }
    let Some(rest) = trimmed.strip_prefix('"') else {
        return Err(format!("{file_label}:{line}: expected string literal"));
    };
    let mut out = String::with_capacity(rest.len());
    let mut chars = rest.char_indices();
    while let Some((idx, ch)) = chars.next() {
        match ch {
            '"' => {
                if !rest[idx + 1..].trim().is_empty() {
                    return Err(format!("{file_label}:{line}: expected string literal"));
                }
                return Ok(out);
            }
            '\\' => match chars.next() {
                Some((_, 'n')) => out.push('\n'),
                Some((_, 'r')) => out.push('\r'),
                Some((_, 't')) => out.push('\t'),
                Some((_, '\\')) => out.push('\\'),
                Some((_, '"')) => out.push('"'),
                Some((_, other)) => {
                    return Err(format!(
                        "{file_label}:{line}: unsupported string escape `\\{other}`"
                    ));
                }
                None => return Err(format!("{file_label}:{line}: unterminated escape")),
            },
            _ => out.push(ch),
        }
    }
    Err(format!("{file_label}:{line}: expected string literal"))
}

/// Parses a `[...]` array of TOML string literals
///
/// # Errors
/// Returns `<file_label>:<line>: <message>` if `raw` is not a valid string array
pub fn parse_string_array(raw: &str, file_label: &str, line: usize) -> Result<Vec<String>, String> {
    let trimmed = raw.trim();
    let Some(inner) = trimmed.strip_prefix('[').and_then(|s| s.strip_suffix(']')) else {
        return Err(format!(
            "{file_label}:{line}: expected string array `[...]`"
        ));
    };
    let mut items = Vec::new();
    let mut start = None;
    let mut quote = 0_u8;
    let mut escaped = false;
    for (idx, &byte) in inner.as_bytes().iter().enumerate() {
        if quote != 0 {
            if escaped {
                escaped = false;
            } else if byte == b'\\' && quote == b'"' {
                escaped = true;
            } else if byte == quote {
                quote = 0;
            }
            continue;
        }
        if byte == b'"' || byte == b'\'' {
            if start.is_none() {
                start = Some(idx);
            }
            quote = byte;
        } else if byte == b',' {
            let Some(s) = start.take() else {
                return Err(format!(
                    "{file_label}:{line}: expected string array `[...]`"
                ));
            };
            items.push(parse_string(&inner[s..idx], file_label, line)?);
        } else if !byte.is_ascii_whitespace() && start.is_none() {
            start = Some(idx);
        }
    }
    if let Some(s) = start {
        items.push(parse_string(&inner[s..], file_label, line)?);
    }
    Ok(items)
}

/// Parses a TOML boolean literal (`true` or `false`)
///
/// # Errors
/// Returns `<file_label>:<line>: <key> must be true or false` otherwise
pub fn parse_bool(raw: &str, key: &str, file_label: &str, line: usize) -> Result<bool, String> {
    match raw.trim() {
        "true" => Ok(true),
        "false" => Ok(false),
        _ => Err(format!("{file_label}:{line}: {key} must be true or false")),
    }
}

/// Parses a signed 32-bit integer value
///
/// # Errors
/// Returns `<file_label>:<line>: <key> must be an integer` on invalid input
pub fn parse_i32(raw: &str, key: &str, file_label: &str, line: usize) -> Result<i32, String> {
    raw.trim()
        .parse::<i32>()
        .map_err(|_| format!("{file_label}:{line}: {key} must be an integer"))
}

/// Returns `true` when a section header belongs to the unified `nox.toml` `[lint*]` / `[fmt*]` schema
#[must_use]
pub fn is_unified_section_header(name: &str) -> bool {
    matches!(name, "lint" | "fmt") || name.starts_with("lint.") || name.starts_with("fmt.")
}

/// Returns `true` when a `narra.toml` manifest declares a `[workspace]` table
#[must_use]
pub fn manifest_declares_workspace(text: &str) -> bool {
    text.lines()
        .map(|line| strip_comment(line).trim())
        .any(|line| line == "[workspace]")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_oversized_and_unclosed_inputs() {
        let huge = "a".repeat(MAX_TOML_BYTES + 1);
        let err = collect_logical_lines(&huge, "nox.toml").expect_err("reject >4 MiB");
        assert!(err.contains("4 MiB"), "{err}");

        let unclosed = collect_logical_lines("ignores = [\n\"a\"\n", "nox.toml")
            .expect_err("reject unclosed bracket");
        assert_eq!(unclosed, "nox.toml:1: unclosed `[`");
    }

    #[test]
    fn parses_strings_arrays_headers_and_scalars() {
        let lines = collect_logical_lines(
            "[[lint.overrides]] # comment\nfiles = [\n  \"a\\\"b\", # c\n  'c#d',\n]\nok = true\nn = 42\n",
            "nox.toml",
        )
        .expect("collect lines");
        assert_eq!(lines.len(), 4);
        assert_eq!(
            table_header_name(&lines[0].1),
            Some((true, "lint.overrides"))
        );
        let (k, v) = split_key_value(&lines[1].1).expect("kv");
        assert_eq!(parse_key(k, "nox.toml", 2).expect("key"), "files");
        assert_eq!(
            parse_string_array(v, "nox.toml", 2).expect("arr"),
            vec!["a\"b", "c#d"]
        );
        assert!(parse_bool(" true ", "ok", "nox.toml", 5).expect("bool"));
        assert_eq!(parse_i32(" 42 ", "n", "nox.toml", 6).expect("i32"), 42);
        assert_eq!(
            parse_string("'a\"b'", "nox.toml", 1).expect("literal string"),
            "a\"b"
        );
        let err_trailing = parse_string("\"a\" \"b\"", "nox.toml", 1).expect_err("trailing tokens");
        assert!(
            err_trailing.contains("expected string literal"),
            "{err_trailing}"
        );
        let err_escape = parse_string("\"\\x\"", "nox.toml", 1).expect_err("bad escape");
        assert!(
            err_escape.contains("unsupported string escape"),
            "{err_escape}"
        );
        let err_arr = parse_string_array("[,]", "nox.toml", 1).expect_err("empty array slot");
        assert!(err_arr.contains("expected string array"), "{err_arr}");
        let err_int = parse_i32("abc", "n", "nox.toml", 1).expect_err("non-integer");
        assert_eq!(err_int, "nox.toml:1: n must be an integer");
        assert!(is_unified_section_header("fmt.sortImports"));
        assert!(is_unified_section_header("lint.overrides"));
        assert!(manifest_declares_workspace(
            "[package]\n[workspace] # root\n"
        ));
    }
}
