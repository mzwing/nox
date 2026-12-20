//! Golden tests for `nox-check` declaration pass against `$NARRA_SRC/testdata/declsdump`

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::sync::atomic::{AtomicUsize, Ordering};

    use nox_check::check::check::{error_text, module_interface_hash};
    use nox_check::check::declare::{declare_package, declare_package_with};
    use nox_check::check::declsdump::dump;
    use nox_check::driver::buildtarget::create_unknown_target;
    use nox_project::modules::{error_text as module_error_text, load};

    fn narra_src() -> PathBuf {
        PathBuf::from(std::env::var_os("NARRA_SRC").expect("NARRA_SRC must be set"))
    }

    struct Sample {
        name: String,
        path: PathBuf,
        golden_path: PathBuf,
    }

    fn collect_samples(prefix: &str, folder: &Path) -> Vec<Sample> {
        let mut entries: Vec<PathBuf> = fs::read_dir(folder)
            .unwrap_or_else(|err| panic!("cannot read {}: {err}", folder.display()))
            .filter_map(Result::ok)
            .map(|entry| entry.path())
            .collect();
        entries.sort();
        let mut out = Vec::new();
        for path in entries {
            let is_nra = path.extension().is_some_and(|ext| ext == "nra");
            let is_pkg = path.is_dir() && path.join("narra.toml").exists();
            if !is_nra && !is_pkg {
                continue;
            }
            let golden_path = if is_nra {
                path.with_extension("dump")
            } else {
                PathBuf::from(format!("{}.dump", path.display()))
            };
            let base = path
                .file_name()
                .and_then(|name| name.to_str())
                .unwrap_or("");
            out.push(Sample {
                name: format!("{prefix}/{base}"),
                path,
                golden_path,
            });
        }
        out
    }

    fn run_declsdump(sample_path: &Path) -> (bool, String) {
        let path_str = sample_path.to_str().expect("UTF-8 test path");
        match load(path_str) {
            Err(errors) => (true, module_error_text(&errors)),
            Ok(package) => {
                let mut checker = declare_package(&package);
                if checker.errors.is_empty() {
                    (false, dump(&mut checker))
                } else {
                    (true, error_text(&checker.errors))
                }
            }
        }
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

    #[test]
    fn declsdump_matches_goldens() {
        let root = narra_src().join("testdata").join("declsdump");
        let mut samples = Vec::new();
        samples.extend(collect_samples("declsdump", &root));
        samples.extend(collect_samples("declsdump/imports", &root.join("imports")));
        samples.extend(collect_samples("declsdump/traits", &root.join("traits")));
        assert!(!samples.is_empty(), "no declsdump samples found");

        let total = samples.len();
        let mut passed = 0_usize;
        let mut failures = Vec::new();
        for sample in &samples {
            let (failed, got) = run_declsdump(&sample.path);
            if failed && !got.starts_with("error ") {
                failures.push(format!(
                    "  {}: failed dump does not start with \"error \": {got:?}",
                    sample.name
                ));
                continue;
            }
            let want = fs::read_to_string(&sample.golden_path).unwrap_or_else(|err| {
                panic!("missing golden {}: {err}", sample.golden_path.display())
            });
            if want == got {
                passed += 1;
            } else {
                failures.push(format!("  {}: {}", sample.name, first_diff(&want, &got)));
            }
        }
        println!("declsdump: {passed}/{total}");
        if !failures.is_empty() {
            let shown: Vec<&str> = failures.iter().take(12).map(String::as_str).collect();
            panic!(
                "declsdump: {passed}/{total} passed; first failures:\n{}",
                shown.join("\n")
            );
        }
    }

    #[test]
    fn declare_package_with_interrupt_and_interface_hashes() {
        let sample = narra_src().join("testdata/declsdump/two_modules");
        let package = load(sample.to_str().expect("UTF-8 path")).expect("load two_modules");
        let target = create_unknown_target(true);
        let ticks = AtomicUsize::new(0);
        let declared = declare_package_with(&package, &target, &|| {
            ticks.fetch_add(1, Ordering::Relaxed);
        });
        assert_eq!(ticks.load(Ordering::Relaxed), package.modules.len());
        assert_eq!(declared.interface_hashes.len(), package.modules.len());
        for module in &package.modules {
            assert_eq!(
                declared.interface_hashes.get(module.path.as_str()).copied(),
                Some(module_interface_hash(module))
            );
        }
        let plain = declare_package(&package);
        assert_eq!(declared.checker.errors, plain.errors);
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

    #[test]
    fn diff_decls_matches_narrac() {
        let packages_dir = narra_src().join("testdata/packages");
        let mut targets: Vec<PathBuf> = sorted_dirs(&packages_dir)
            .into_iter()
            .filter(|dir| {
                let name = dir.file_name().and_then(|n| n.to_str()).unwrap_or("");
                !matches!(name, "c-packages" | "c-sources" | "errors" | "outside_nra")
            })
            .collect();
        targets.extend(sorted_dirs(&packages_dir.join("errors")));
        for rel in [
            "c-packages/upstream_in_root/root/app",
            "c-packages/upstream_without_tag/root/app",
            "c-sources/failure/root",
            "c-sources/spaces/root",
        ] {
            targets.push(packages_dir.join(rel));
        }
        targets.push(narra_src().join("selfhost"));
        targets.push(narra_src().join("selfhost/tests"));
        for rel in ["i18n", "sapling", "app"] {
            let dir = PathBuf::from("/Users/mzwing/repos/LiteUni/UniMusic").join(rel);
            if dir.exists() {
                targets.push(dir);
            }
        }

        let mut passed = 0_usize;
        let total = targets.len();
        let mut failures = Vec::new();
        for dir in &targets {
            let name = dir.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if name == "link_loop" {
                let (got_failed, got) = run_declsdump(dir);
                if got_failed
                    || !got.contains("func module=\"looped/main\" run")
                    || !got.contains("entry \"looped\" looped/main.run")
                {
                    failures.push(format!(
                        "  {} (link_loop failed={got_failed}): {got}",
                        dir.display()
                    ));
                    continue;
                }
                if cfg!(windows) {
                    // Upstream narrac.exe hits Win32 MAX_PATH on link_loop
                    passed += 1;
                    continue;
                }
            } else if matches!(name, "c_dotdot_link_outside" | "nra_dotdot_link_outside") {
                let expected =
                    fs::read_to_string(dir.join("expected.err")).expect("read expected.err");
                let want = format!("error {expected}");
                let (got_failed, got) = run_declsdump(dir);
                if !got_failed || got != want {
                    failures.push(format!(
                        "  {} (failed {got_failed} vs true): {}",
                        dir.display(),
                        first_diff(&want, &got)
                    ));
                    continue;
                }
                if cfg!(windows) {
                    // Upstream narrac.exe collapses d\.. lexically in Win32
                    passed += 1;
                    continue;
                }
            }
            let output = Command::new("narrac")
                .arg("decls")
                .arg(nox_project::textops::clean_windows_path(
                    &dir.to_string_lossy(),
                ))
                .output()
                .expect("run narrac decls");
            let rc = output.status.code().unwrap_or(-1);
            if rc != 0 && rc != 1 {
                failures.push(format!("  {}: narrac decls exited {rc}", dir.display()));
                continue;
            }
            let want_failed = rc == 1;
            let want = if want_failed {
                String::from_utf8_lossy(&output.stderr).into_owned()
            } else {
                String::from_utf8_lossy(&output.stdout).into_owned()
            };
            let (got_failed, got) = run_declsdump(dir);
            if got_failed == want_failed && got == want {
                passed += 1;
            } else {
                failures.push(format!(
                    "  {} (failed {got_failed} vs {want_failed}): {}",
                    dir.display(),
                    first_diff(&want, &got)
                ));
            }
        }
        println!("diff_decls: {passed}/{total}");
        if !failures.is_empty() {
            let shown: Vec<&str> = failures.iter().take(12).map(String::as_str).collect();
            panic!(
                "diff_decls: {passed}/{total} passed; first failures:\n{}",
                shown.join("\n")
            );
        }
    }
}
