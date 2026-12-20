//! Golden and fix-verification tests for `nox-check` habit diagnostics (`testdata/habits`)

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::time::{SystemTime, UNIX_EPOCH};

    use nox_check::driver::check::{find_path_diagnostics, format_diagnostics_json};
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

    struct TempDir(PathBuf);

    impl Drop for TempDir {
        fn drop(&mut self) {
            drop(fs::remove_dir_all(&self.0));
        }
    }

    fn temp_dir() -> TempDir {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let dir =
            std::env::temp_dir().join(format!("narra_check_habits_{}_{nanos}", std::process::id()));
        fs::create_dir_all(&dir).expect("create temp dir");
        TempDir(dir)
    }

    #[test]
    fn habits_match_goldens_and_fixes_check_clean() {
        let dir = narra_src().join("testdata/habits");
        let files = sorted_nra_files(&dir);
        assert!(!files.is_empty(), "no habit test files found");

        let scratch = temp_dir();
        let total = files.len();
        let mut passed = 0_usize;
        let mut failures = Vec::new();
        for path in &files {
            let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
            let path_str = path.to_str().expect("UTF-8 path");
            let diagnostics = find_path_diagnostics(path_str, "");
            if diagnostics.is_empty() {
                failures.push(format!("  {name}: expected diagnostics, got none"));
                continue;
            }
            let got = format_diagnostics_json(&diagnostics);
            let want = fs::read_to_string(path.with_extension("json"))
                .unwrap_or_else(|err| panic!("missing json for {name}: {err}"));
            if want != got {
                failures.push(format!(
                    "  {name}: json mismatch\n  want: {want}\n  got:  {got}"
                ));
                continue;
            }

            let meta = fs::read_to_string(path.with_extension("meta"))
                .unwrap_or_else(|err| panic!("missing meta for {name}: {err}"));
            let fields: Vec<&str> = meta.trim().split(' ').collect();
            assert_eq!(fields.len(), 2, "invalid meta for {name}: {meta:?}");
            let first = &diagnostics[0];
            if first.code != fields[0] {
                failures.push(format!(
                    "  {name}: want code {}, got {}",
                    fields[0], first.code
                ));
                continue;
            }
            let want_fix = fields[1] == "fix";
            if first.fixes.is_empty() == want_fix {
                failures.push(format!(
                    "  {name}: want {}, first diagnostic has {} fixes",
                    fields[1],
                    first.fixes.len()
                ));
                continue;
            }

            let source = fs::read_to_string(path).expect("read habit source");
            let mut fix_ok = true;
            for (fix_index, fix) in first.fixes.iter().enumerate() {
                let fixed_source = apply_fix(&source, fix);
                let fixed_path = scratch.0.join(format!("{name}.{fix_index}.nra"));
                fs::write(&fixed_path, fixed_source).expect("write fixed habit source");
                let remaining =
                    find_path_diagnostics(fixed_path.to_str().expect("UTF-8 fixed path"), "");
                if !remaining.is_empty() {
                    failures.push(format!(
                        "  {name}: fix {fix_index} left {} diagnostics",
                        remaining.len()
                    ));
                    fix_ok = false;
                    break;
                }
            }
            if fix_ok {
                passed += 1;
            }
        }
        println!("habits: {passed}/{total}");
        if !failures.is_empty() {
            let shown: Vec<&str> = failures.iter().take(12).map(String::as_str).collect();
            panic!(
                "habits: {passed}/{total} passed; first failures:\n{}",
                shown.join("\n")
            );
        }
    }
}
