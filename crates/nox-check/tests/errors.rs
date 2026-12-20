//! Golden and differential tests for `nox-check` diagnostics, errors, fixes, and targets

#![feature(nonpoison_mutex, sync_nonpoison)]

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::process::Command;

    use nox_check::driver::check::{
        Diagnostic, check_every_target, find_path_diagnostics, format_diagnostics,
        format_diagnostics_json,
    };
    use nox_syntax::fixes::apply_fix;

    fn narra_src() -> PathBuf {
        PathBuf::from(std::env::var_os("NARRA_SRC").expect("NARRA_SRC must be set"))
    }

    fn sorted_nra_files(folder: &Path) -> Vec<PathBuf> {
        let mut files: Vec<PathBuf> = fs::read_dir(folder)
            .unwrap_or_else(|err| panic!("cannot read {}: {err}", folder.display()))
            .filter_map(Result::ok)
            .map(|entry| entry.path())
            .filter(|path| path.is_file() && path.extension().is_some_and(|ext| ext == "nra"))
            .collect();
        files.sort();
        files
    }

    fn sorted_dirs(folder: &Path) -> Vec<PathBuf> {
        let mut dirs: Vec<PathBuf> = fs::read_dir(folder)
            .unwrap_or_else(|err| panic!("cannot read {}: {err}", folder.display()))
            .filter_map(Result::ok)
            .map(|entry| entry.path())
            .filter(|path| path.is_dir())
            .collect();
        dirs.sort();
        dirs
    }

    fn first_diff(want: &str, got: &str) -> String {
        let want_lines: Vec<&str> = want.lines().collect();
        let got_lines: Vec<&str> = got.lines().collect();
        let shared = want_lines.len().min(got_lines.len());
        for i in 0..shared {
            if want_lines[i] != got_lines[i] {
                return format!(
                    "line {} differs:\n  want: {:?}\n  got:  {:?}",
                    i + 1,
                    want_lines[i],
                    got_lines[i]
                );
            }
        }
        format!(
            "line count differs: want {}, got {}",
            want_lines.len(),
            got_lines.len()
        )
    }

    fn run_text_diagnostics(path: &Path) -> String {
        let path_str = path.to_str().expect("UTF-8 test path");
        let diagnostics = find_path_diagnostics(path_str, "");
        if diagnostics.is_empty() {
            return String::new();
        }
        format!("{}\n", format_diagnostics(&diagnostics))
    }

    fn normalize_err_text(text: &str) -> String {
        if text.is_empty() || text.ends_with('\n') {
            text.to_owned()
        } else {
            format!("{text}\n")
        }
    }

    fn format_check_output(diagnostics: &[Diagnostic]) -> String {
        if diagnostics.is_empty() {
            String::new()
        } else if diagnostics[0].code.is_empty() {
            format!("{}\n", format_diagnostics(diagnostics))
        } else {
            format_diagnostics_json(diagnostics)
        }
    }

    #[test]
    fn errors_match_goldens() {
        let root = narra_src();
        let mut cases: Vec<(String, PathBuf, PathBuf)> = Vec::new();
        for (prefix, folder) in [
            ("errors", root.join("testdata/errors")),
            ("stage2/errors", root.join("testdata/stage2/errors")),
        ] {
            for path in sorted_nra_files(&folder) {
                let name = path
                    .file_name()
                    .and_then(|s| s.to_str())
                    .unwrap_or("")
                    .to_owned();
                let golden = path.with_extension("err");
                cases.push((format!("{prefix}/{name}"), path, golden));
            }
        }
        for pkg in sorted_dirs(&root.join("testdata/packages/errors")) {
            let name = pkg
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or("")
                .to_owned();
            let golden = pkg.join("expected.err");
            cases.push((format!("packages/errors/{name}"), pkg, golden));
        }
        assert!(!cases.is_empty(), "no error golden cases found");

        let total = cases.len();
        let mut passed = 0_usize;
        let mut failures = Vec::new();
        for (label, path, golden_path) in &cases {
            let got = run_text_diagnostics(path);
            if got.is_empty() {
                failures.push(format!("  {label}: expected errors, got none"));
                continue;
            }
            let want_raw = fs::read_to_string(golden_path)
                .unwrap_or_else(|err| panic!("missing golden {}: {err}", golden_path.display()));
            let want = normalize_err_text(&want_raw);
            if want == got {
                passed += 1;
            } else {
                failures.push(format!("  {label}: {}", first_diff(&want, &got)));
            }
        }
        println!("errors: {passed}/{total}");
        if !failures.is_empty() {
            let shown: Vec<&str> = failures.iter().take(12).map(String::as_str).collect();
            panic!(
                "errors: {passed}/{total} passed; first failures:\n{}",
                shown.join("\n")
            );
        }
    }

    #[test]
    fn diagnostics_fixtures_match_narrac_json() {
        let dir = narra_src().join("testdata/diagnostics");
        let files = sorted_nra_files(&dir);
        assert!(!files.is_empty(), "no diagnostic fixtures found");

        let total = files.len();
        let mut passed = 0_usize;
        let mut failures = Vec::new();
        for path in &files {
            let file_name = path.file_name().expect("file name");
            let output = Command::new("narrac")
                .current_dir(&dir)
                .arg("check")
                .arg("--json")
                .arg(file_name)
                .output()
                .expect("run narrac check --json");
            let rc = output.status.code().unwrap_or(-1);
            if rc != 1 {
                failures.push(format!("  {}: want exit 1, got {rc}", path.display()));
                continue;
            }
            let want = String::from_utf8_lossy(&output.stdout).into_owned();
            let path_str = path.to_str().expect("UTF-8 path");
            let diagnostics = find_path_diagnostics(path_str, "");
            let got = if diagnostics.first().is_some_and(|d| d.code.is_empty()) {
                String::new()
            } else {
                format_check_output(&diagnostics)
            };
            if want != got {
                failures.push(format!("  {}: {}", path.display(), first_diff(&want, &got)));
                continue;
            }
            let source = fs::read_to_string(path).expect("read fixture source");
            if let Some(first_fix) = diagnostics.iter().find_map(|diag| diag.fixes.first()) {
                for edit in &first_fix.edits {
                    assert!(
                        (edit.end.line, edit.end.column) >= (edit.start.line, edit.start.column),
                        "reversed edit range in {}: {edit:?}",
                        path.display()
                    );
                }
                let updated = apply_fix(&source, first_fix);
                assert_ne!(updated, source, "no-op fix in {}", path.display());
            }
            passed += 1;
        }
        println!("diagnostics: {passed}/{total}");
        if !failures.is_empty() {
            let shown: Vec<&str> = failures.iter().take(12).map(String::as_str).collect();
            panic!(
                "diagnostics: {passed}/{total} passed; first failures:\n{}",
                shown.join("\n")
            );
        }
    }

    #[test]
    fn diff_check_matches_narrac() {
        let root = narra_src();
        let packages_dir = root.join("testdata/packages");
        let mut targets: Vec<(PathBuf, bool)> = Vec::new();
        for dir in [root.join("selfhost"), root.join("selfhost/tests")] {
            targets.push((dir.clone(), false));
            targets.push((dir, true));
        }
        for rel in ["i18n", "sapling", "app"] {
            let dir = PathBuf::from("/Users/mzwing/repos/LiteUni/UniMusic").join(rel);
            if dir.exists() {
                targets.push((dir.clone(), false));
                targets.push((dir, true));
            }
        }
        for dir in sorted_dirs(&packages_dir) {
            let name = dir.file_name().and_then(|s| s.to_str()).unwrap_or("");
            if !matches!(
                name,
                "c-packages" | "c-sources" | "errors" | "outside_nra" | "workspaces"
            ) {
                targets.push((dir, false));
            }
        }
        for file in sorted_nra_files(&root.join("testdata")) {
            let name = file.file_name().and_then(|s| s.to_str()).unwrap_or("");
            if !name.starts_with("err_") {
                targets.push((file, false));
            }
        }

        let total = targets.len();
        let passed = std::sync::atomic::AtomicUsize::new(0);
        let failures = std::sync::nonpoison::Mutex::new(Vec::new());
        let next = std::sync::atomic::AtomicUsize::new(0);
        let workers = std::thread::available_parallelism()
            .map_or(4, usize::from)
            .min(total.max(1));
        std::thread::scope(|scope| {
            for _ in 0..workers {
                std::thread::Builder::new()
                    .stack_size(2 * 1024 * 1024)
                    .spawn_scoped(scope, || {
                    loop {
                        let idx = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if idx >= total {
                            break;
                        }
                        let (target, all_targets) = &targets[idx];
                        if target.file_name().and_then(|s| s.to_str()) == Some("link_loop") {
                            let path_str = target.to_str().expect("UTF-8 path");
                            let diags = find_path_diagnostics(path_str, "");
                            if !diags.is_empty() {
                                failures.lock().push(format!(
                                    "  {} (link_loop): unexpected diagnostics:\n{}",
                                    target.display(),
                                    format_check_output(&diags)
                                ));
                                continue;
                            }
                            if cfg!(windows) {
                                // Upstream narrac.exe hits Win32 MAX_PATH on link_loop
                                passed.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                                continue;
                            }
                        }
                        let mut cmd = Command::new("narrac");
                        cmd.arg("check").arg("--json");
                        if *all_targets {
                            cmd.arg("--all-targets");
                        }
                        if target.is_file()
                            && let Some(parent) = target.parent()
                            && let Some(file_name) = target.file_name()
                        {
                            cmd.current_dir(parent).arg(file_name);
                        } else {
                            cmd.arg(nox_project::textops::clean_windows_path(
                                &target.to_string_lossy(),
                            ));
                        }
                        let output = cmd.output().expect("run narrac check");
                        let rc = output.status.code().unwrap_or(-1);
                        if rc != 0 && rc != 1 {
                            failures
                                .lock()
                                .push(format!(
                                    "  {} (all_targets={all_targets}): narrac check exited {rc}",
                                    target.display()
                                ));
                            continue;
                        }
                        let want_failed = rc == 1;
                        let want = if want_failed {
                            let out = String::from_utf8_lossy(&output.stdout).into_owned();
                            if out.is_empty() {
                                String::from_utf8_lossy(&output.stderr).into_owned()
                            } else {
                                out
                            }
                        } else {
                            String::new()
                        };
                        let path_str = target.to_str().expect("UTF-8 path");
                        let diags = if *all_targets {
                            check_every_target(path_str)
                        } else {
                            find_path_diagnostics(path_str, "")
                        };
                        let got_failed = !diags.is_empty();
                        let got = format_check_output(&diags);
                        if got_failed == want_failed && got == want {
                            passed.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        } else {
                            failures
                                .lock()
                                .push(format!(
                                    "  {} (all_targets={all_targets}, failed {got_failed} vs {want_failed}): {}",
                                    target.display(),
                                    first_diff(&want, &got)
                                ));
                        }
                    }
                    })
                    .expect("spawn diff worker");
            }
        });
        let passed = passed.into_inner();
        let failures = failures.into_inner();
        println!("diff_check: {passed}/{total}");
        if !failures.is_empty() {
            let shown: Vec<&str> = failures.iter().take(12).map(String::as_str).collect();
            panic!(
                "diff_check: {passed}/{total} passed; first failures:\n{}",
                shown.join("\n")
            );
        }
    }
}
