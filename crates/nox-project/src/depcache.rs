//! The dependency cache: read-only checkouts of git tags in `NARRA_CACHE` and version ordering

use std::cmp::Ordering;

use crate::manifest::{self, LoadError};
use crate::{hash, textops};

/// A recorded checkout in the dependency cache
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Fetched {
    /// Checkout directory in the cache
    pub path: String,
    /// The full commit hash of the tag
    pub commit: String,
    /// The git tree hash of that commit, the content hash
    pub tree: String,
}

fn create_fetch_error(code: &str, message: String) -> LoadError {
    LoadError::new(code, "", 0, 1, message)
}

/// Returns the configured dependency cache root (`NARRA_CACHE` or `$HOME/.cache/narra`)
#[must_use]
pub fn find_cache_root() -> String {
    if let Ok(configured) = std::env::var("NARRA_CACHE")
        && !configured.is_empty()
    {
        return textops::join_cwd(&configured);
    }
    if let Ok(home) = std::env::var("HOME")
        && !home.is_empty()
    {
        return format!("{home}/.cache/narra");
    }
    String::new()
}

const MAX_READABLE_BYTES: usize = 64;

const fn is_safe_byte(code: u8) -> bool {
    code.is_ascii_alphanumeric() || code == b'-' || code == b'.' || code == b'_'
}

fn sanitize_name(text: &str) -> String {
    // The readable part keeps at most 64 bytes; the hash of the whole text tells names apart
    let mut cleaned = String::with_capacity(text.len().min(MAX_READABLE_BYTES) + 1);
    for byte in text.bytes().take(MAX_READABLE_BYTES) {
        if is_safe_byte(byte) {
            cleaned.push(char::from(byte));
        } else {
            cleaned.push('_');
        }
    }
    if cleaned.starts_with('.') {
        cleaned.insert(0, '_');
    }
    format!("{cleaned}-{}", hash::hex8_xxh32(text, 0))
}

/// Computes the cache checkout directory for `(git, tag)`
#[must_use]
pub fn checkout_path(git: &str, tag: &str) -> String {
    format!(
        "{}/git/{}/{}",
        find_cache_root(),
        sanitize_name(git),
        sanitize_name(tag)
    )
}

fn parse_version_parts(version: &str) -> Option<[i64; 3]> {
    if !manifest::is_version(version) {
        return None;
    }
    let mut parts = version.split('.');
    let major = parts.next()?.parse().ok()?;
    let minor = parts.next()?.parse().ok()?;
    let patch = parts.next()?.parse().ok()?;
    Some([major, minor, patch])
}

/// Whether `left` is a strictly smaller `SemVer` triple than `right`
#[must_use]
pub fn is_version_before(left: &str, right: &str) -> bool {
    // A text that is not a version, such as a part too large for an int, is before nothing
    match (parse_version_parts(left), parse_version_parts(right)) {
        (Some(left_parts), Some(right_parts)) => left_parts < right_parts,
        _ => false,
    }
}

/// Compares two `SemVer` triples, treating non-version strings as equal to everything
#[must_use]
pub fn compare_versions(left: &str, right: &str) -> Ordering {
    if is_version_before(left, right) {
        Ordering::Less
    } else if is_version_before(right, left) {
        Ordering::Greater
    } else {
        Ordering::Equal
    }
}

/// Reads the recorded commit and tree hashes from `<path>.hash`
///
/// # Errors
///
/// Returns `E0443` if `<path>.hash` is missing, unreadable, or malformed
pub fn read_recorded(path: &str) -> Result<Fetched, LoadError> {
    let hash_path = format!("{path}.hash");
    let text = std::fs::read_to_string(&hash_path).map_err(|error| {
        create_fetch_error(
            "E0443",
            format!(
                "the cached version {path} has no recorded hash: {}",
                textops::format_io_error(&error)
            ),
        )
    })?;
    let lines: Vec<&str> = textops::trim(&text).split('\n').collect();
    if lines.len() != 2 || !textops::is_hash(lines[0]) || !textops::is_hash(lines[1]) {
        return Err(create_fetch_error(
            "E0443",
            format!(
                "the recorded hash of the cached version {path} is damaged; delete it and {path}.hash to fetch again"
            ),
        ));
    }
    Ok(Fetched {
        path: path.to_owned(),
        commit: lines[0].to_owned(),
        tree: lines[1].to_owned(),
    })
}

/// Verifies that a cached checkout matches the expected git tree hash
///
/// # Errors
///
/// Returns `E0443` when `expected_tree` is non-empty and differs from `fetched.tree`
pub fn check_tree(fetched: Fetched, expected_tree: &str) -> Result<Fetched, LoadError> {
    if !expected_tree.is_empty() && fetched.tree != expected_tree {
        return Err(create_fetch_error(
            "E0443",
            format!(
                "the cached version {} has tree {}, but {expected_tree} was expected",
                fetched.path, fetched.tree
            ),
        ));
    }
    Ok(fetched)
}
