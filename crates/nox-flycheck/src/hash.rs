use std::fs;
use std::path::{Path, PathBuf};

use xxhash_rust::xxh3::Xxh3;

const MAX_WALK_DEPTH: usize = 128;
const MAX_HASH_FILE_BYTES: u64 = 32 * 1024 * 1024;

pub(crate) fn hash_roots(roots: &[PathBuf]) -> u64 {
    let mut files = Vec::new();
    for root in roots {
        collect_files(root, 0, &mut files);
    }
    files.sort();
    files.dedup();

    let mut hasher = Xxh3::new();
    for path in &files {
        hasher.update(path.to_string_lossy().as_bytes());
        hasher.update(b"\0");
        let Ok(meta) = fs::metadata(path) else {
            hasher.update(&[0]);
            continue;
        };
        if meta.len() > MAX_HASH_FILE_BYTES {
            hasher.update(&[2]);
            hasher.update(&meta.len().to_le_bytes());
            continue;
        }
        match fs::read(path) {
            Ok(bytes) => {
                hasher.update(&[1]);
                hasher.update(&bytes.len().to_le_bytes());
                hasher.update(&bytes);
            }
            Err(_) => {
                hasher.update(&[0]);
            }
        }
    }
    hasher.digest()
}

fn collect_files(path: &Path, depth: usize, out: &mut Vec<PathBuf>) {
    if depth >= MAX_WALK_DEPTH {
        return;
    }
    let Ok(meta) = fs::metadata(path) else {
        out.push(path.to_path_buf());
        return;
    };
    if meta.is_file() {
        out.push(path.to_path_buf());
        return;
    }
    if !meta.is_dir() {
        return;
    }
    let Ok(entries) = fs::read_dir(path) else {
        return;
    };
    for entry in entries.flatten() {
        let child = entry.path();
        let Some(name) = child.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if name.starts_with('.') || name == "target" || name == "build" {
            continue;
        }
        let Ok(file_type) = entry.file_type() else {
            continue;
        };
        if file_type.is_dir() {
            collect_files(&child, depth + 1, out);
        } else if file_type.is_file() && is_narra_input(name) {
            out.push(child);
        }
    }
}

fn is_narra_input(name: &str) -> bool {
    name == "narra.toml"
        || name == "narra.lock"
        || Path::new(name)
            .extension()
            .is_some_and(|ext| ext.eq_ignore_ascii_case("nra"))
}

#[cfg(test)]
mod tests {
    use std::fs::OpenOptions;
    use std::time::{SystemTime, UNIX_EPOCH};

    use super::*;

    struct TempDir(PathBuf);

    impl Drop for TempDir {
        fn drop(&mut self) {
            drop(fs::remove_dir_all(&self.0));
        }
    }

    fn temp_dir(name: &str) -> TempDir {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let dir = std::env::temp_dir().join(format!(
            "nox_flycheck_hash_{name}_{}_{nanos}",
            std::process::id()
        ));
        fs::create_dir_all(&dir).expect("create temp dir");
        TempDir(dir)
    }

    #[test]
    fn stops_collecting_past_max_depth_and_skips_oversized_files() {
        let tmp = temp_dir("bounds");
        let deep = (0..135).fold(tmp.0.clone(), |acc, i| acc.join(format!("d{i}")));
        fs::create_dir_all(&deep).expect("create deep dir");
        fs::write(
            deep.join("too_deep.nra"),
            "export function f(): int { return 0 }\n",
        )
        .expect("write deep file");
        let mut collected = Vec::new();
        collect_files(&tmp.0, 0, &mut collected);
        assert!(
            collected.is_empty(),
            "expected depth cap to skip too_deep.nra: {collected:?}"
        );

        let huge = tmp.0.join("huge.nra");
        let file = OpenOptions::new()
            .write(true)
            .create(true)
            .truncate(true)
            .open(&huge)
            .expect("create sparse file");
        file.set_len(MAX_HASH_FILE_BYTES + 1)
            .expect("set sparse len");
        let hash_one = hash_roots(std::slice::from_ref(&huge));
        file.set_len(MAX_HASH_FILE_BYTES + 2)
            .expect("extend sparse len");
        let hash_two = hash_roots(std::slice::from_ref(&huge));
        assert_ne!(hash_one, hash_two);
    }
}
