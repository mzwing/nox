//! Golden and differential tests for `nox-check` body checking and types dump

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::sync::atomic::{AtomicUsize, Ordering};

    use nox_check::check::analysis::effects::{
        check_effects, dump as dump_effects, find_expression_effects,
    };
    use nox_check::check::body::{check_modules, check_package};
    use nox_check::check::check::{BodyRoot, error_text};
    use nox_check::check::typesdump::dump as dump_types;
    use nox_check::collections::Set;
    use nox_check::driver::buildtarget::create_unknown_target;
    use nox_project::modules::{error_text as module_error_text, load};
    use nox_syntax::ast::Stmt;
    use smol_str::SmolStr;

    fn narra_src() -> PathBuf {
        PathBuf::from(std::env::var_os("NARRA_SRC").expect("NARRA_SRC must be set"))
    }

    struct Sample {
        name: String,
        path: PathBuf,
        golden_path: PathBuf,
        expect_error: bool,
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
            let name = format!("{prefix}/{base}");
            let expect_error = base.starts_with("err_");
            out.push(Sample {
                name,
                path,
                golden_path,
                expect_error,
            });
        }
        out
    }

    fn run_typesdump(sample_path: &Path) -> (bool, String) {
        let path_str = sample_path.to_str().expect("UTF-8 test path");
        match load(path_str) {
            Err(errors) => (true, module_error_text(&errors)),
            Ok(package) => {
                let mut checker = check_package(&package);
                if checker.errors.is_empty() {
                    let effects = check_effects(&mut checker, &|| {});
                    if checker.errors.is_empty() {
                        (
                            false,
                            format!(
                                "{}{}",
                                dump_types(&checker),
                                dump_effects(&checker, &effects)
                            ),
                        )
                    } else {
                        (true, error_text(&checker.errors))
                    }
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
    fn typesdump_matches_goldens() {
        let root = narra_src().join("testdata").join("typesdump");
        let mut samples = Vec::new();
        for group in [
            "bodies",
            "calls",
            "closures",
            "effects",
            "generators",
            "patterns",
            "stdcalls",
        ] {
            samples.extend(collect_samples(
                &format!("typesdump/{group}"),
                &root.join(group),
            ));
        }
        assert!(!samples.is_empty(), "no typesdump samples found");

        let total = samples.len();
        let mut passed = 0_usize;
        let mut failures = Vec::new();
        for sample in &samples {
            let (failed, got) = run_typesdump(&sample.path);
            if failed != sample.expect_error {
                failures.push(format!(
                    "  {}: expected error={}, got failed={failed}:\n{got}",
                    sample.name, sample.expect_error
                ));
                continue;
            }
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
        println!("typesdump: {passed}/{total}");
        if !failures.is_empty() {
            let shown: Vec<&str> = failures.iter().take(12).map(String::as_str).collect();
            panic!(
                "typesdump: {passed}/{total} passed; first failures:\n{}",
                shown.join("\n")
            );
        }
    }

    #[test]
    fn check_modules_respects_interrupt_and_skipped() {
        let sample = narra_src().join("testdata/typesdump/calls/modules");
        let package = load(sample.to_str().expect("UTF-8 path")).expect("load modules");
        let target = create_unknown_target(true);
        let ticks = AtomicUsize::new(0);
        let full = check_modules(&package, &Set::default(), &target, &|| {
            ticks.fetch_add(1, Ordering::Relaxed);
        });
        assert!(ticks.load(Ordering::Relaxed) >= package.modules.len());
        assert_eq!(full.checker.errors, Vec::new());

        let mut skipped = Set::default();
        skipped.insert(SmolStr::new(&package.modules[0].path));
        let partial = check_modules(&package, &skipped, &target, &|| {});
        assert_eq!(partial.checker.errors, Vec::new());
        assert!(partial.checker.bodies.0.len() < full.checker.bodies.0.len());
    }

    #[test]
    fn find_expression_effects_accepts_shared_refs() {
        let sample = narra_src().join("testdata/typesdump/effects/basics.nra");
        let package = load(sample.to_str().expect("UTF-8 path")).expect("load basics");
        let mut checker = check_package(&package);
        assert_eq!(checker.errors, Vec::new());
        let effects = check_effects(&mut checker, &|| {});
        assert_eq!(checker.errors, Vec::new());

        let (body_index, body) = checker
            .bodies
            .0
            .iter()
            .enumerate()
            .find(|(_, body)| body.name == "viaOption")
            .expect("viaOption body");
        let BodyRoot::RootFunc(func_decl) = &body.root else {
            panic!("expected function root");
        };
        let block = func_decl.body.as_ref().expect("function body");
        let last_statement = *block.statements.last().expect("return statement");
        let Stmt::ReturnStmt {
            value: Some(returned),
            ..
        } = &body.arena[last_statement]
        else {
            panic!("expected return expression");
        };
        let body_id = i32::try_from(body_index).expect("body index");
        assert_eq!(
            find_expression_effects(&checker, &effects, body_id, &body.arena, *returned),
            vec![SmolStr::new("alloc"), SmolStr::new("io")]
        );
    }

    #[test]
    fn diff_types_matches_narrac() {
        if Command::new("narrac").arg("--version").output().is_err() {
            println!("typesdump: skipped (narrac not on PATH)");
            return;
        }
        let mut targets = vec![
            narra_src().join("selfhost"),
            narra_src().join("selfhost/tests"),
        ];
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
            let output = Command::new("narrac")
                .arg("types")
                .arg(dir)
                .output()
                .expect("run narrac types");
            let rc = output.status.code().unwrap_or(-1);
            if rc != 0 && rc != 1 {
                failures.push(format!("  {}: narrac types exited {rc}", dir.display()));
                continue;
            }
            let want_failed = rc == 1;
            let want = if want_failed {
                String::from_utf8_lossy(&output.stderr).into_owned()
            } else {
                String::from_utf8_lossy(&output.stdout).into_owned()
            };
            let (got_failed, got) = run_typesdump(dir);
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
        println!("diff_types: {passed}/{total}");
        if !failures.is_empty() {
            let shown: Vec<&str> = failures.iter().take(12).map(String::as_str).collect();
            panic!(
                "diff_types: {passed}/{total} passed; first failures:\n{}",
                shown.join("\n")
            );
        }
    }
}
