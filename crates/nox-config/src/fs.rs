//! Safe filesystem traversal and atomic write helpers

use std::collections::HashSet;
use std::fs::{self, OpenOptions};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

const MAX_WALK_DEPTH: usize = 128;
const SKIPPED_DIRS: [&str; 4] = [".git", "target", "node_modules", "build"];
static NEXT_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Collects `.nra` files under `roots` deterministically, skipping `.git`/`target`/`node_modules`/`build`,
/// breaking symlink cycles across canonicalized ancestors, and capping directory depth at `128`
///
/// # Errors
/// Returns `<path>: <reason>` when a root or directory cannot be inspected
pub fn walk_nra_files(roots: &[PathBuf]) -> Result<Vec<PathBuf>, String> {
    let mut files = Vec::new();
    for root in roots {
        let meta = fs::metadata(root).map_err(|err| format!("{}: {err}", root.display()))?;
        if meta.is_file() {
            files.push(root.clone());
        } else if meta.is_dir() {
            let canon =
                fs::canonicalize(root).map_err(|err| format!("{}: {err}", root.display()))?;
            let mut ancestors = HashSet::from([canon]);
            walk_dir_nra(root, 0, &mut ancestors, &mut files)?;
        }
    }
    Ok(files)
}

fn walk_dir_nra(
    dir: &Path,
    depth: usize,
    ancestors: &mut HashSet<PathBuf>,
    out: &mut Vec<PathBuf>,
) -> Result<(), String> {
    if depth >= MAX_WALK_DEPTH {
        return Ok(());
    }
    let entries = fs::read_dir(dir).map_err(|err| format!("{}: {err}", dir.display()))?;
    let mut paths = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|err| format!("{}: {err}", dir.display()))?;
        paths.push(entry.path());
    }
    paths.sort();
    for path in paths {
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if path.is_dir() {
            if SKIPPED_DIRS.contains(&name) {
                continue;
            }
            let Ok(canon) = fs::canonicalize(&path) else {
                continue;
            };
            if !ancestors.insert(canon.clone()) {
                continue;
            }
            let res = walk_dir_nra(&path, depth + 1, ancestors, out);
            ancestors.remove(&canon);
            res?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("nra") && path.is_file() {
            out.push(path);
        }
    }
    Ok(())
}

/// Writes `contents` to `path` while preserving permissions
///
/// Symlinks are written through to their target without unlinking the symlink; regular and new
/// files write into a sibling hidden temp file (`0o600` on Unix before applying original
/// permissions) and atomically rename into place
///
/// # Errors
/// Propagates filesystem errors from metadata lookup, temp file creation, writing, or rename
pub fn atomic_write_file(path: &Path, contents: &[u8]) -> io::Result<()> {
    use std::io::Write;

    let original_perms = match fs::symlink_metadata(path) {
        Ok(meta) if meta.file_type().is_symlink() => return fs::write(path, contents),
        Ok(meta) => Some(meta.permissions()),
        Err(err) if err.kind() == io::ErrorKind::NotFound => None,
        Err(err) => return Err(err),
    };
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let base_name = path.file_name().and_then(|n| n.to_str()).unwrap_or("file");
    let (tmp_path, mut file) = create_temp_sibling(parent, base_name)?;
    let write_and_rename = (|| -> io::Result<()> {
        file.write_all(contents)?;
        drop(file);
        if let Some(perms) = original_perms {
            fs::set_permissions(&tmp_path, perms)?;
        }
        fs::rename(&tmp_path, path)
    })();
    if write_and_rename.is_err() {
        drop(fs::remove_file(&tmp_path));
    }
    write_and_rename
}

fn create_temp_sibling(parent: &Path, base_name: &str) -> io::Result<(PathBuf, fs::File)> {
    #[cfg(unix)]
    use std::os::unix::fs::OpenOptionsExt;

    let pid = std::process::id();
    for _ in 0..64 {
        let seq = NEXT_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let candidate = parent.join(format!(".{base_name}.nox-tmp-{pid}-{seq}"));
        let mut opts = OpenOptions::new();
        opts.write(true).create_new(true);
        #[cfg(unix)]
        opts.mode(0o600);
        match opts.open(&candidate) {
            Ok(file) => return Ok((candidate, file)),
            Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {}
            Err(err) => return Err(err),
        }
    }
    Err(io::Error::new(
        io::ErrorKind::AlreadyExists,
        "exhausted temporary file candidates",
    ))
}

#[cfg(test)]
mod tests {
    use std::env;
    #[cfg(unix)]
    use std::os::unix::fs as unix_fs;

    use super::*;

    struct TempDir {
        path: PathBuf,
    }

    impl TempDir {
        fn new(prefix: &str) -> Self {
            let id = NEXT_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let path =
                env::temp_dir().join(format!("nox-config-{prefix}-{}-{id}", std::process::id()));
            drop(fs::remove_dir_all(&path));
            fs::create_dir_all(&path).expect("create temp dir");
            Self { path }
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            drop(fs::remove_dir_all(&self.path));
        }
    }

    #[test]
    fn walk_nra_files_breaks_symlink_cycles_and_skips_ignored_dirs() {
        let tmp = TempDir::new("walk");
        let root = &tmp.path;
        fs::create_dir_all(root.join("sub")).expect("mkdir sub");
        fs::create_dir_all(root.join("target")).expect("mkdir target");
        fs::create_dir_all(root.join("build")).expect("mkdir build");
        fs::create_dir_all(root.join(".git")).expect("mkdir .git");
        fs::create_dir_all(root.join("node_modules")).expect("mkdir node_modules");

        fs::write(root.join("b.nra"), "").expect("write b");
        fs::write(root.join("sub/a.nra"), "").expect("write a");
        fs::write(root.join("sub/ignored.txt"), "").expect("write txt");
        fs::write(root.join("target/skip.nra"), "").expect("write target");
        fs::write(root.join("build/skip.nra"), "").expect("write build");
        fs::write(root.join(".git/skip.nra"), "").expect("write .git");
        fs::write(root.join("node_modules/skip.nra"), "").expect("write node_modules");
        let standalone = root.join("explicit.txt");
        fs::write(&standalone, "").expect("write standalone");
        #[cfg(unix)]
        unix_fs::symlink("..", root.join("sub/loop")).expect("create .. cycle symlink");

        let found = walk_nra_files(&[root.clone(), standalone.clone()]).expect("walk");
        assert_eq!(
            found,
            vec![root.join("b.nra"), root.join("sub/a.nra"), standalone]
        );
    }

    #[test]
    fn atomic_write_file_preserves_permissions_and_symlinks() {
        let tmp = TempDir::new("atomic");
        let target = tmp.path.join("sample.nra");
        fs::write(&target, b"old").expect("seed file");

        atomic_write_file(&target, b"new").expect("atomic overwrite");
        assert_eq!(fs::read(&target).expect("read overwritten"), b"new");

        #[cfg(unix)]
        verify_unix_permissions_and_symlink(&tmp.path, &target);

        let fresh = tmp.path.join("created.nra");
        atomic_write_file(&fresh, b"created").expect("atomic create");
        assert_eq!(fs::read(&fresh).expect("read created"), b"created");

        let entries: Vec<_> = fs::read_dir(&tmp.path)
            .expect("readdir")
            .filter_map(Result::ok)
            .map(|e| e.file_name().to_string_lossy().into_owned())
            .collect();
        assert!(!entries.iter().any(|name| name.contains(".nox-tmp-")));
    }

    #[cfg(unix)]
    fn verify_unix_permissions_and_symlink(dir: &Path, target: &Path) {
        use std::os::unix::fs::PermissionsExt;

        fs::set_permissions(target, fs::Permissions::from_mode(0o750)).expect("chmod");
        atomic_write_file(target, b"chmod-kept").expect("atomic overwrite keeps mode");
        assert_eq!(fs::read(target).expect("read overwritten"), b"chmod-kept");
        assert_eq!(
            fs::metadata(target).expect("stat").permissions().mode() & 0o777,
            0o750
        );

        let link = dir.join("link.nra");
        unix_fs::symlink(target, &link).expect("create symlink");
        atomic_write_file(&link, b"via-link").expect("write through symlink");
        assert!(
            fs::symlink_metadata(&link)
                .expect("lstat link")
                .file_type()
                .is_symlink()
        );
        assert_eq!(fs::read(target).expect("read target"), b"via-link");
    }
}
