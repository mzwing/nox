//! Text and POSIX-style path helpers matching upstream `textops.nra` and `std/path`

use std::borrow::Cow;

/// Formats an `io::Error` without Rust's trailing ` (os error N)` suffix, matching `strerror`
#[must_use]
pub(crate) fn format_io_error(error: &std::io::Error) -> String {
    use std::io::ErrorKind;

    const POSIX_ERRORS: &[(ErrorKind, &str)] = &[
        (ErrorKind::NotFound, "No such file or directory"),
        (ErrorKind::PermissionDenied, "Permission denied"),
        (ErrorKind::AlreadyExists, "File exists"),
        (ErrorKind::IsADirectory, "Is a directory"),
        (ErrorKind::NotADirectory, "Not a directory"),
    ];
    let kind = error.kind();
    if let Some(&(_, message)) = POSIX_ERRORS.iter().find(|&&(k, _)| k == kind) {
        return message.to_owned();
    }
    let text = error.to_string();
    if let Some(code) = error.raw_os_error() {
        let suffix = format!(" (os error {code})");
        if let Some(stripped) = text.strip_suffix(&suffix) {
            return stripped.to_owned();
        }
    }
    text
}

/// Strips a Windows `\\?\` or `//?/` verbatim prefix before an ASCII drive letter
#[must_use]
pub fn strip_verbatim_drive(path: &str) -> &str {
    let bytes = path.as_bytes();
    if cfg!(windows)
        && bytes.len() >= 6
        && (path.starts_with("\\\\?\\") || path.starts_with("//?/"))
        && bytes[4].is_ascii_alphabetic()
        && bytes[5] == b':'
    {
        &path[4..]
    } else {
        path
    }
}

/// Strips a Windows verbatim drive prefix and normalizes `\` separators to `/`, borrowing when clean
#[must_use]
pub fn clean_path_key(path: &str) -> Cow<'_, str> {
    if cfg!(windows) {
        let stripped = strip_verbatim_drive(path);
        if stripped.contains('\\') {
            Cow::Owned(stripped.replace('\\', "/"))
        } else {
            Cow::Borrowed(stripped)
        }
    } else {
        Cow::Borrowed(path)
    }
}

/// Strips a Windows verbatim drive prefix and normalizes `\` separators to `/`
#[must_use]
pub fn clean_windows_path(path: &str) -> String {
    clean_path_key(path).into_owned()
}

/// Like [`clean_windows_path`], reusing `raw`'s allocation when already clean
#[must_use]
pub fn clean_owned_path(raw: String) -> String {
    let replaced = match clean_path_key(&raw) {
        Cow::Owned(owned) => Some(owned),
        Cow::Borrowed(borrowed) if borrowed.len() != raw.len() => Some(borrowed.to_owned()),
        Cow::Borrowed(_) => None,
    };
    replaced.unwrap_or(raw)
}

pub(crate) fn join_cwd(path: &str) -> String {
    let path = clean_windows_path(path);
    if std::path::Path::new(&path).is_absolute() {
        return path;
    }
    if let Ok(directory) = std::env::current_dir()
        && let Some(dir) = directory.to_str()
        && !dir.is_empty()
    {
        let dir = clean_windows_path(dir);
        return format!("{dir}/{path}");
    }
    path
}

/// Removes ASCII white space as `Str.trim` does, vertical tab included
#[must_use]
pub fn trim(text: &str) -> &str {
    text.trim_matches(|character| matches!(character, ' ' | '\t' | '\n' | '\r' | '\x0b' | '\x0c'))
}

/// Whether the text is a full git hash: 40 or 64 lowercase hex digits
#[must_use]
pub fn is_hash(text: &str) -> bool {
    matches!(text.len(), 40 | 64)
        && text
            .bytes()
            .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
}

const fn is_separator(byte: u8) -> bool {
    byte == b'/' || (cfg!(windows) && byte == b'\\')
}

const fn drive_prefix_len(path: &str) -> usize {
    let bytes = path.as_bytes();
    if cfg!(windows) && bytes.len() >= 2 && bytes[1] == b':' && bytes[0].is_ascii_alphabetic() {
        2
    } else {
        0
    }
}

/// Normalizes a path matching Narra's `std/path` (`Path.join` / `path.posix.normalize`)
fn path_normalize_with(path: &str, keep_trailing: bool) -> String {
    let path = strip_verbatim_drive(path);
    let drive = drive_prefix_len(path);
    let rest = &path[drive..];
    let bytes = rest.as_bytes();
    let absolute = bytes.first().is_some_and(|&byte| is_separator(byte));
    let trailing = keep_trailing && bytes.last().is_some_and(|&byte| is_separator(byte));
    let mut segments: Vec<&str> = Vec::new();
    let mut index = 0;
    while index < bytes.len() {
        while index < bytes.len() && is_separator(bytes[index]) {
            index += 1;
        }
        let start = index;
        while index < bytes.len() && !is_separator(bytes[index]) {
            index += 1;
        }
        let segment = &rest[start..index];
        if segment.is_empty() || segment == "." {
            continue;
        }
        if segment == ".." {
            if segments.last().is_some_and(|&last| last != "..") {
                segments.pop();
            } else if !absolute {
                segments.push("..");
            }
            continue;
        }
        segments.push(segment);
    }
    let mut out = String::with_capacity(path.len() + 2);
    out.push_str(&path[..drive]);
    if segments.is_empty() {
        if absolute {
            out.push('/');
        } else if trailing {
            out.push_str("./");
        } else {
            out.push('.');
        }
        return out;
    }
    if absolute {
        out.push('/');
    }
    for (pos, segment) in segments.iter().enumerate() {
        if pos > 0 {
            out.push('/');
        }
        out.push_str(segment);
    }
    if trailing {
        out.push('/');
    }
    out
}

pub(crate) fn normalize_directory(path: &str) -> String {
    path_normalize_with(path, false)
}

/// Joins two path segments and normalizes the result, matching `std/path`'s `Path.join`
#[must_use]
pub fn path_join(left: &str, right: &str) -> String {
    if left.is_empty() && right.is_empty() {
        return ".".to_owned();
    }
    if left.is_empty() {
        return path_normalize_with(right, true);
    }
    if right.is_empty() {
        return path_normalize_with(left, true);
    }
    path_normalize_with(&format!("{left}/{right}"), true)
}

/// Returns the parent directory portion of `path`, matching `std/path`'s `Path.dirname`
#[must_use]
pub fn path_dirname(path: &str) -> &str {
    let path = strip_verbatim_drive(path);
    let drive = drive_prefix_len(path);
    let rest = &path[drive..];
    let bytes = rest.as_bytes();
    if bytes.is_empty() {
        return if drive > 0 { &path[..drive] } else { "." };
    }
    let root = is_separator(bytes[0]);
    let mut end = None;
    let mut matched = true;
    for index in (1..bytes.len()).rev() {
        if is_separator(bytes[index]) {
            if !matched {
                end = Some(index);
                break;
            }
        } else {
            matched = false;
        }
    }
    match end {
        None => {
            if drive > 0 && !root {
                &path[..drive]
            } else if root {
                &path[..=drive]
            } else {
                "."
            }
        }
        Some(1) if root => &path[..drive + 2],
        Some(pos) => &path[..drive + pos],
    }
}
