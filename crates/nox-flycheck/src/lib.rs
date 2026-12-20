//! Background `narrac check --json` runner

#![feature(nonpoison_condvar, nonpoison_mutex, sync_nonpoison)]
#![forbid(unsafe_code)]

mod hash;
mod json;
mod runner;

use std::path::PathBuf;

pub use self::json::{
    FileDiagnostic, JsonDiagnostic, JsonEdit, JsonFix, JsonRange, Severity, parse_json_lines,
};
pub use self::runner::FlycheckHandle;

/// Inputs describing a single `narrac check --json` invocation
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckSpec {
    /// Stable cache/cancellation key (package directory or file path)
    pub key: String,
    /// Path passed to `narrac check --json`
    pub target: PathBuf,
    /// Pass `-dependents` for workspace members
    pub dependents: bool,
    /// Paths hashed on disk to detect unchanged inputs
    pub hash_roots: Vec<PathBuf>,
    /// Base directory for resolving relative diagnostic paths
    pub base_dir: PathBuf,
    /// Whether `target` is a standalone `.nra` file rather than a package directory
    pub is_single_file: bool,
    /// Path used when a diagnostic has an empty file field
    pub fallback_path: Option<PathBuf>,
}

/// Result emitted by `FlycheckHandle`
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FlycheckEvent {
    /// A `narrac check --json` run finished (or reused the cached result)
    Finished {
        /// Cache and cancellation key from `CheckSpec::key`
        key: String,
        /// Monotonic generation returned by `FlycheckHandle::trigger`
        generation: u64,
        /// Diagnostics belonging to the checked package or file
        diagnostics: Vec<FileDiagnostic>,
        /// Whether diagnostics were served from the content-hash cache
        cached: bool,
    },
    /// A `narrac check --json` run failed to spawn, exited abnormally without JSON, or returned invalid JSON
    Error {
        /// Cache and cancellation key from `CheckSpec::key`
        key: String,
        /// Monotonic generation returned by `FlycheckHandle::trigger`
        generation: u64,
        /// Human-readable error message
        message: String,
    },
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_ndjson_diagnostics_and_resolve_paths() {
        let sample = concat!(
            "{\"code\":\"E0203\",\"severity\":\"error\",\"message\":\"unknown name \\\"x\\\"\",",
            "\"file\":\"src/main.nra\",\"range\":{\"start\":[2,10],\"end\":[2,10]},\"fixes\":[]}\n",
            "{\"code\":\"E0119\",\"severity\":\"error\",\"message\":\"expected int\",",
            "\"file\":\"dep/src/lib.nra\",\"range\":{\"start\":[1,1],\"end\":[1,1]},\"fixes\":[]}\n",
        );
        let parsed = parse_json_lines(sample).expect("parse lines");
        assert_eq!(parsed.len(), 2);

        let spec = CheckSpec {
            key: "/pkg".to_owned(),
            target: PathBuf::from("/pkg"),
            dependents: false,
            hash_roots: vec![],
            base_dir: PathBuf::from("/pkg"),
            is_single_file: false,
            fallback_path: None,
        };
        let converted = json::convert_diagnostics(parsed, &spec);
        assert_eq!(converted.len(), 1);
        assert_eq!(converted[0].path, PathBuf::from("/pkg/src/main.nra"));
        assert_eq!(converted[0].code, "E0203");
        assert_eq!(converted[0].line, 2);
        assert_eq!(converted[0].column, 10);
    }

    #[cfg(unix)]
    mod unix {
        use std::fs;
        use std::time::{Duration, SystemTime, UNIX_EPOCH};

        use super::*;

        struct TempDir(PathBuf);

        impl TempDir {
            fn path(&self) -> &std::path::Path {
                &self.0
            }
        }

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
                "nox_flycheck_{name}_{}_{nanos}",
                std::process::id()
            ));
            fs::create_dir_all(&dir).expect("create temp dir");
            TempDir(dir)
        }

        #[test]
        fn flycheck_runs_narrac_and_caches_by_content_hash() {
            let tmp = temp_dir("cache");
            let dir = tmp.path();
            let src = dir.join("src");
            fs::create_dir_all(&src).expect("create src");
            fs::write(
                dir.join("narra.toml"),
                "[package]\nname = \"app\"\n\n[[binary]]\nname = \"app\"\nentry = \"main.run\"\n",
            )
            .expect("write manifest");
            let main = src.join("main.nra");
            fs::write(
                &main,
                "export function run(arguments: Array<string>): int {\n  return \"bad\"\n}\n",
            )
            .expect("write main");

            let (tx, rx) = crossbeam_channel::unbounded();
            let handle = FlycheckHandle::new(PathBuf::from("narrac"), tx);
            let spec = CheckSpec {
                key: dir.display().to_string(),
                target: dir.to_path_buf(),
                dependents: false,
                hash_roots: vec![dir.to_path_buf()],
                base_dir: dir.to_path_buf(),
                is_single_file: false,
                fallback_path: Some(main.clone()),
            };

            let g1 = handle.trigger(spec.clone());
            let ev1 = rx
                .recv_timeout(Duration::from_secs(15))
                .expect("first flycheck");
            match ev1 {
                FlycheckEvent::Finished {
                    generation,
                    diagnostics,
                    cached,
                    ..
                } => {
                    assert_eq!(generation, g1);
                    assert!(!cached);
                    assert_eq!(diagnostics.len(), 1);
                    assert_eq!(diagnostics[0].code, "E0119");
                    assert_eq!(diagnostics[0].path, main);
                }
                FlycheckEvent::Error { message, .. } => panic!("unexpected error: {message}"),
            }

            // Unchanged contents hit cache without re-running narrac
            let g2 = handle.trigger(spec.clone());
            let ev2 = rx
                .recv_timeout(Duration::from_secs(2))
                .expect("cached flycheck");
            match ev2 {
                FlycheckEvent::Finished {
                    generation,
                    diagnostics,
                    cached,
                    ..
                } => {
                    assert_eq!(generation, g2);
                    assert!(cached);
                    assert_eq!(diagnostics.len(), 1);
                }
                FlycheckEvent::Error { message, .. } => panic!("unexpected error: {message}"),
            }

            // Fixing the file invalidates the hash and clears diagnostics
            fs::write(
                &main,
                "export function run(arguments: Array<string>): int {\n  return 0\n}\n",
            )
            .expect("fix main");
            let g3 = handle.trigger(spec);
            let ev3 = rx
                .recv_timeout(Duration::from_secs(15))
                .expect("recheck flycheck");
            match ev3 {
                FlycheckEvent::Finished {
                    generation,
                    diagnostics,
                    cached,
                    ..
                } => {
                    assert_eq!(generation, g3);
                    assert!(!cached);
                    assert_eq!(diagnostics, Vec::new(), "fixed file has no diagnostics");
                }
                FlycheckEvent::Error { message, .. } => panic!("unexpected error: {message}"),
            }
        }

        #[test]
        fn flycheck_kills_superseded_runs() {
            use std::os::unix::fs::PermissionsExt;

            let tmp = temp_dir("kill");
            let dir = tmp.path();
            let script = dir.join("fake-narrac");
            let marker = dir.join("ran");
            fs::write(
                &script,
                format!(
                    "#!/bin/sh\nif [ ! -f \"{}\" ]; then\n  touch \"{}\"\n  exec sleep 10\nfi\n",
                    marker.display(),
                    marker.display(),
                ),
            )
            .expect("write script");
            let mut perms = fs::metadata(&script).expect("meta").permissions();
            perms.set_mode(0o755);
            fs::set_permissions(&script, perms).expect("chmod");

            let target = dir.join("main.nra");
            fs::write(&target, "export function f(): int { return 0 }\n").expect("write target");

            let (tx, rx) = crossbeam_channel::unbounded();
            let handle = FlycheckHandle::new(script, tx);
            let spec = CheckSpec {
                key: target.display().to_string(),
                target: target.clone(),
                dependents: false,
                hash_roots: vec![target],
                base_dir: dir.to_path_buf(),
                is_single_file: true,
                fallback_path: None,
            };

            let _g1 = handle.trigger(spec.clone());
            // Wait until first run starts sleeping
            for _ in 0..500 {
                if marker.exists() {
                    break;
                }
                if let Ok(FlycheckEvent::Error { message, .. }) = rx.try_recv() {
                    panic!("first invocation failed to start: {message}");
                }
                std::thread::sleep(Duration::from_millis(20));
            }
            assert!(marker.exists(), "first invocation should have started");

            let g2 = handle.trigger(spec);
            let ev = rx
                .recv_timeout(Duration::from_secs(10))
                .expect("second invocation should finish quickly after killing first");
            match ev {
                FlycheckEvent::Finished {
                    generation,
                    diagnostics,
                    ..
                } => {
                    assert_eq!(generation, g2);
                    assert_eq!(
                        diagnostics,
                        Vec::new(),
                        "superseded script outputs no diagnostics"
                    );
                }
                FlycheckEvent::Error { message, .. } => panic!("unexpected error: {message}"),
            }
            assert!(rx.try_recv().is_err(), "superseded run must not emit");
        }
    }
}
