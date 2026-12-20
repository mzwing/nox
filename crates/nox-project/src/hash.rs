//! Hashing for C names (`xxHash32`) and module content hashes (`xxh3`)

use rustc_hash::FxHashSet;
use xxhash_rust::xxh32;

/// The xxHash32 of the text as eight lowercase hex digits, as `Hash.hex8(Hash.xxh32(text, seed))`
#[must_use]
pub fn hex8_xxh32(text: &str, seed: u32) -> String {
    format!("{:08x}", xxh32::xxh32(text.as_bytes(), seed))
}

fn relative_module(path: &str) -> &str {
    path.split_once('/').map_or(path, |(_, rest)| rest)
}

fn hash_module_path(dependency_names: &FxHashSet<String>, path: &str) -> String {
    if let Some((package, rest)) = path.split_once('/') {
        // A dependency keeps its package name, joined with ":" because a root path never has one
        if dependency_names.contains(package) {
            return format!("{package}:{rest}");
        }
    }
    relative_module(path).to_owned()
}

#[must_use]
pub(crate) fn hash_module(dependency_names: &FxHashSet<String>, path: &str) -> String {
    hex8_xxh32(&hash_module_path(dependency_names, path), 0)
}

/// The content hash of a source text, the key of the parse and check caches
#[must_use]
pub fn content_hash(text: &str) -> u64 {
    xxhash_rust::xxh3::xxh3_64(text.as_bytes())
}
