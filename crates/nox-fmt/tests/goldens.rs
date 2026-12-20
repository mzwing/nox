//! Golden, stability, comment-gap and doc tests for `nox-fmt` (M5)

#![feature(nonpoison_mutex, sync_nonpoison)]

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::path::{Path, PathBuf};
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::nonpoison::Mutex;
    use std::{env, fs};

    use nox_fmt::config::{self, FmtConfig};
    use nox_fmt::doc::{self, DocArena, Options};
    use nox_syntax::lexer::{self, TokenKind};
    use nox_syntax::line_index::LineIndex;
    use nox_syntax::trivia::Trivia;
    use nox_syntax::{astdump, parser, triviadump};

    static ENV_LOCK: Mutex<()> = Mutex::new(());
    static NEXT_TMP_ID: AtomicU64 = AtomicU64::new(0);

    struct TempDir {
        path: PathBuf,
    }

    impl TempDir {
        fn new(prefix: &str) -> Self {
            let id = NEXT_TMP_ID.fetch_add(1, Ordering::Relaxed);
            let path = env::temp_dir().join(format!("nox-fmt-test-{prefix}-{id}"));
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

    struct EnvVarGuard {
        key: &'static str,
        previous: Option<std::ffi::OsString>,
    }

    impl EnvVarGuard {
        fn set(key: &'static str, value: &str) -> Self {
            let previous = env::var_os(key);
            // SAFETY: serialized by ENV_LOCK across tests that touch env vars
            unsafe { env::set_var(key, value) };
            Self { key, previous }
        }

        fn remove(key: &'static str) -> Self {
            let previous = env::var_os(key);
            // SAFETY: serialized by ENV_LOCK across tests that touch env vars
            unsafe { env::remove_var(key) };
            Self { key, previous }
        }
    }

    impl Drop for EnvVarGuard {
        fn drop(&mut self) {
            if let Some(val) = &self.previous {
                // SAFETY: serialized by ENV_LOCK across tests that touch env vars
                unsafe { env::set_var(self.key, val) };
            } else {
                // SAFETY: serialized by ENV_LOCK across tests that touch env vars
                unsafe { env::remove_var(self.key) };
            }
        }
    }

    struct DirGuard {
        previous: PathBuf,
    }

    impl DirGuard {
        fn enter(dir: &Path) -> Self {
            let previous = env::current_dir().expect("read current dir");
            env::set_current_dir(dir).expect("set current dir");
            Self { previous }
        }
    }

    impl Drop for DirGuard {
        fn drop(&mut self) {
            drop(env::set_current_dir(&self.previous));
        }
    }

    fn narra_src() -> PathBuf {
        PathBuf::from(env::var_os("NARRA_SRC").expect("NARRA_SRC must be set"))
    }

    fn find_nra_recursive(folder: &Path) -> Vec<PathBuf> {
        let mut out = Vec::new();
        let mut stack = vec![folder.to_path_buf()];
        while let Some(dir) = stack.pop() {
            let Ok(entries) = fs::read_dir(&dir) else {
                continue;
            };
            for entry in entries.filter_map(Result::ok) {
                let Ok(kind) = entry.file_type() else {
                    continue;
                };
                let path = entry.path();
                if kind.is_dir() {
                    stack.push(path);
                } else if kind.is_file() && path.extension().and_then(|s| s.to_str()) == Some("nra")
                {
                    out.push(path);
                }
            }
        }
        out.sort();
        out
    }

    fn collect_suite_results(suite: &str, labels: &[String], results: &[Result<(), String>]) {
        let total = results.len();
        let mut passed = 0_usize;
        let mut failures = Vec::new();
        for (label, res) in labels.iter().zip(results.iter()) {
            match res {
                Ok(()) => passed += 1,
                Err(err) => failures.push(format!("  {label}: {err}")),
            }
        }
        println!("{suite}: {passed}/{total}");
        if !failures.is_empty() {
            let shown: Vec<&str> = failures.iter().take(10).map(String::as_str).collect();
            panic!(
                "{suite}: {passed}/{total} passed; first failures:\n{}",
                shown.join("\n")
            );
        }
    }

    fn run_suite<T: Sync>(
        suite: &str,
        cases: &[T],
        label: impl Fn(&T) -> String,
        run: impl Fn(&T) -> Result<(), String> + Sync,
    ) {
        let labels: Vec<String> = cases.iter().map(&label).collect();
        let results: Vec<Result<(), String>> = if cases.len() < 256 {
            cases.iter().map(&run).collect()
        } else {
            let workers = std::thread::available_parallelism()
                .map_or(1, std::num::NonZeroUsize::get)
                .min(cases.len());
            let next_idx = std::sync::atomic::AtomicUsize::new(0);
            let slots: Vec<Mutex<Option<Result<(), String>>>> =
                (0..cases.len()).map(|_| Mutex::new(None)).collect();
            std::thread::scope(|scope| {
                for _ in 0..workers {
                    scope.spawn(|| {
                        while let Some(idx) = {
                            let i = next_idx.fetch_add(1, Ordering::Relaxed);
                            (i < cases.len()).then_some(i)
                        } {
                            let res = run(&cases[idx]);
                            *slots[idx].lock() = Some(res);
                        }
                    });
                }
            });
            slots
                .into_iter()
                .map(|slot| slot.into_inner().expect("case completed"))
                .collect()
        };
        collect_suite_results(suite, &labels, &results);
    }

    // ---- fmt-doc suite (selfhost/tests/src/fmtdoc.nra)

    #[test]
    fn fmt_doc() {
        const DEPTH: usize = 50_000;
        const BAD_DOCUMENTS: &[(&str, &str)] = &[
            ("newline.txt", "\"a\\nb\"\n"),
            ("unclosed.txt", "(concat \"a\"\n"),
            ("unknown.txt", "(frob \"a\")\n"),
            ("two.txt", "\"a\" \"b\"\n"),
            ("option.txt", "@bogus\n\"a\"\n"),
            ("ifbreak.txt", "(ifbreak \"a\")\n"),
            ("extra.txt", "\"a\")\n"),
            ("unterm.txt", "\"abc\n"),
            ("groupid.txt", "(group-id \"a\")\n"),
            ("badnumber.txt", "(group-id x \"a\")\n"),
        ];

        enum DocCase {
            Golden(PathBuf),
            Bad(&'static str, &'static str),
            UnknownWord,
            Deep(&'static str),
        }

        let fmt_dir = narra_src().join("testdata/fmt");
        let mut golden_paths: Vec<PathBuf> = fs::read_dir(&fmt_dir)
            .expect("read testdata/fmt")
            .filter_map(Result::ok)
            .map(|e| e.path())
            .filter(|p| {
                p.extension().and_then(|s| s.to_str()) == Some("txt")
                    && p.file_name()
                        .and_then(|s| s.to_str())
                        .is_some_and(|n| n.starts_with("doc_"))
            })
            .collect();
        golden_paths.sort();

        let mut cases: Vec<DocCase> = golden_paths.into_iter().map(DocCase::Golden).collect();
        for &(name, src) in BAD_DOCUMENTS {
            cases.push(DocCase::Bad(name, src));
        }
        cases.push(DocCase::UnknownWord);
        for name in ["indent", "concat", "group", "group_line"] {
            cases.push(DocCase::Deep(name));
        }

        run_suite(
            "fmt-doc",
            &cases,
            |c| match c {
                DocCase::Golden(p) => {
                    format!(
                        "golden/{}",
                        p.file_name().unwrap_or_default().to_string_lossy()
                    )
                }
                DocCase::Bad(name, _) => format!("error/{name}"),
                DocCase::UnknownWord => String::from("text/unknown_word"),
                DocCase::Deep(name) => format!("deep/{name}"),
            },
            |c| match c {
                DocCase::Golden(path) => {
                    let src = fs::read_to_string(path).map_err(|e| e.to_string())?;
                    let want = fs::read_to_string(path.with_extension("out"))
                        .map_err(|e| e.to_string())?;
                    let got = doc::format_doc_script(&src)?;
                    if got == want {
                        Ok(())
                    } else {
                        Err(format!("want:\n{want}\ngot:\n{got}"))
                    }
                }
                DocCase::Bad(_, src) => match doc::format_doc_script(src) {
                    Ok(out) => Err(format!("expected error, got {out:?}")),
                    Err(msg) => {
                        if msg.contains("error ")
                            || msg.contains("needs")
                            || msg.contains("unknown option")
                        {
                            Ok(())
                        } else {
                            Err(format!("unexpected error wording: {msg}"))
                        }
                    }
                },
                DocCase::UnknownWord => match doc::format_doc_script("bogus\n") {
                    Ok(out) => Err(format!("expected error, got {out:?}")),
                    Err(msg) => {
                        if msg == "error 1:1: unknown word bogus" {
                            Ok(())
                        } else {
                            Err(format!("want 'error 1:1: unknown word bogus', got {msg:?}"))
                        }
                    }
                },
                DocCase::Deep(name) => {
                    let (source, want) = match *name {
                        "indent" => (
                            format!(
                                "{}(concat hardline \"x\"){}\n",
                                "(indent ".repeat(DEPTH),
                                ")".repeat(DEPTH)
                            ),
                            format!("\n{}x", "  ".repeat(DEPTH)),
                        ),
                        "concat" => (
                            format!(
                                "{}\"b\"{}\n",
                                "(concat \"a\" ".repeat(DEPTH),
                                ")".repeat(DEPTH)
                            ),
                            format!("{}b", "a".repeat(DEPTH)),
                        ),
                        "group" => (
                            format!(
                                "{}\"b\"{}\n",
                                "(group (concat \"a\" ".repeat(DEPTH),
                                "))".repeat(DEPTH)
                            ),
                            format!("{}b", "a".repeat(DEPTH)),
                        ),
                        _ => (
                            format!(
                                "@width 10\n{}\"b\"{}\n",
                                "(group (concat \"a\" line ".repeat(5),
                                "))".repeat(5)
                            ),
                            String::from("a\na a a a b"),
                        ),
                    };
                    let got = doc::format_doc_script(&source)?;
                    if got == want {
                        Ok(())
                    } else {
                        Err(format!(
                            "deep/{name} mismatch (len {} vs {})",
                            got.len(),
                            want.len()
                        ))
                    }
                }
            },
        );

        // Sanity-check print_arena / read_document direct usage
        let mut doc_arena = DocArena::new();
        let doc =
            doc::read_document("(concat \"a\" line \"b\")", &mut doc_arena).expect("valid doc");
        let printed = doc::print_arena(&doc_arena, doc, Options::default());
        assert_eq!(printed, "a\nb");
    }

    // ---- fmt suite (selfhost/tests/src/fmtsuite.nra + extra golden pairs)

    fn config_from_name(name: &str) -> FmtConfig {
        let mut cfg = config::create_default_config();
        let bytes = name.as_bytes();
        for start in 0..bytes.len() {
            if bytes[start] == b'_' && bytes.get(start + 1) == Some(&b'w') {
                let mut end = start + 2;
                while end < bytes.len() && bytes[end].is_ascii_digit() {
                    end += 1;
                }
                if end > start + 2 && matches!(bytes.get(end), Some(b'_' | b'.')) {
                    cfg.print_width = name[start + 2..end].parse().expect("digits");
                }
            }
        }
        if name.strip_suffix(".nra").unwrap_or(name).contains("_none") {
            cfg.trailing_comma = false;
        }
        cfg
    }

    #[test]
    fn fmt() {
        enum FmtCase {
            Golden(PathBuf),
            Config(PathBuf),
            SyntaxError,
            LostComment,
            NoPwd,
            WorkspaceInheritance,
        }

        let root = narra_src();
        let fmt_dir = root.join("testdata/fmt");
        let mut golden_paths: Vec<PathBuf> = fs::read_dir(&fmt_dir)
            .expect("read testdata/fmt")
            .filter_map(Result::ok)
            .map(|e| e.path())
            .filter(|p| {
                p.extension().and_then(|s| s.to_str()) == Some("nra")
                    && p.with_extension("fmt").exists()
            })
            .collect();
        golden_paths.sort();

        let mut config_dirs: Vec<PathBuf> = fs::read_dir(&fmt_dir)
            .expect("read testdata/fmt")
            .filter_map(Result::ok)
            .map(|e| e.path())
            .filter(|p| {
                p.is_dir()
                    && p.file_name()
                        .and_then(|s| s.to_str())
                        .is_some_and(|n| n.starts_with("config_"))
            })
            .collect();
        config_dirs.sort();

        let mut cases: Vec<FmtCase> = golden_paths.into_iter().map(FmtCase::Golden).collect();
        cases.extend(config_dirs.into_iter().map(FmtCase::Config));
        cases.push(FmtCase::SyntaxError);
        cases.push(FmtCase::LostComment);
        cases.push(FmtCase::NoPwd);
        cases.push(FmtCase::WorkspaceInheritance);

        run_suite(
            "fmt",
            &cases,
            |c| match c {
                FmtCase::Golden(p) => {
                    format!(
                        "golden/{}",
                        p.file_name().unwrap_or_default().to_string_lossy()
                    )
                }
                FmtCase::Config(p) => {
                    format!(
                        "config/{}",
                        p.file_name().unwrap_or_default().to_string_lossy()
                    )
                }
                FmtCase::SyntaxError => String::from("syntax_error"),
                FmtCase::LostComment => String::from("lost_comment"),
                FmtCase::NoPwd => String::from("no_pwd"),
                FmtCase::WorkspaceInheritance => String::from("workspace_inheritance"),
            },
            |c| match c {
                FmtCase::Golden(path) => {
                    let name = path
                        .file_name()
                        .and_then(|s| s.to_str())
                        .unwrap_or_default();
                    let cfg = config_from_name(name);
                    let input = fs::read_to_string(path).map_err(|e| e.to_string())?;
                    let want = fs::read_to_string(path.with_extension("fmt"))
                        .map_err(|e| e.to_string())?;
                    let got = nox_fmt::format_source(&input, cfg.clone())?;
                    if got != want {
                        return Err(format!("stdout mismatch:\nwant:\n{want}\ngot:\n{got}"));
                    }
                    let again = nox_fmt::format_source(&want, cfg)?;
                    if again != want {
                        return Err(format!("golden not stable:\nwant:\n{want}\ngot:\n{again}"));
                    }
                    Ok(())
                }
                FmtCase::Config(dir) => {
                    let scratch = TempDir::new("cfg");
                    let sub = scratch.path.join("sub");
                    fs::create_dir_all(&sub).map_err(|e| e.to_string())?;
                    let toml =
                        fs::read_to_string(dir.join("narra.toml")).map_err(|e| e.to_string())?;
                    let input =
                        fs::read_to_string(dir.join("input.nra")).map_err(|e| e.to_string())?;
                    fs::write(scratch.path.join("narra.toml"), toml).map_err(|e| e.to_string())?;
                    let input_path = sub.join("input.nra");
                    fs::write(&input_path, &input).map_err(|e| e.to_string())?;
                    let cfg_dir = config::get_directory(input_path.to_str().expect("utf8"), false);
                    let err_path = dir.join("expected.err");
                    if err_path.exists() {
                        let want_err = fs::read_to_string(&err_path).map_err(|e| e.to_string())?;
                        match config::find_config(&cfg_dir) {
                            Ok(_) => Err(String::from("expected config error")),
                            Err(msg) => {
                                let formatted = format!("error {msg}\n");
                                if formatted == want_err {
                                    Ok(())
                                } else {
                                    Err(format!("want {want_err:?}, got {formatted:?}"))
                                }
                            }
                        }
                    } else {
                        let want = fs::read_to_string(dir.join("expected.fmt"))
                            .map_err(|e| e.to_string())?;
                        let cfg = config::find_config(&cfg_dir)?;
                        let got = nox_fmt::format_source(&input, cfg)?;
                        if got == want {
                            Ok(())
                        } else {
                            Err(format!("want:\n{want}\ngot:\n{got}"))
                        }
                    }
                }
                FmtCase::SyntaxError => {
                    match nox_fmt::format_source("function f( {\n", config::create_default_config())
                    {
                        Ok(out) => Err(format!("expected syntax error, got {out:?}")),
                        Err(msg) => {
                            if msg.starts_with("1:") {
                                Ok(())
                            } else {
                                Err(format!("want 1:... error, got {msg:?}"))
                            }
                        }
                    }
                }
                FmtCase::LostComment => {
                    let src = "enum E {\n  A(/* inside */)\n}\n";
                    match nox_fmt::format_source(src, config::create_default_config()) {
                        Ok(out) => Err(format!("expected lost comment error, got {out:?}")),
                        Err(msg) => {
                            let want = "2:5: comment not printed: /* inside */";
                            if msg == want {
                                Ok(())
                            } else {
                                Err(format!("want {want:?}, got {msg:?}"))
                            }
                        }
                    }
                }
                FmtCase::NoPwd => {
                    let _lock = ENV_LOCK.lock();
                    let scratch = TempDir::new("nopwd");
                    let work = fs::canonicalize(&scratch.path).map_err(|e| e.to_string())?;
                    let sub_deeper = work.join("sub/deeper");
                    fs::create_dir_all(&sub_deeper).map_err(|e| e.to_string())?;
                    fs::write(work.join("narra.toml"), "[fmt]\nprintWidth = 40\n")
                        .map_err(|e| e.to_string())?;
                    let _dir = DirGuard::enter(&work);
                    for rel in ["sub/b.nra", "./sub/deeper/../b.nra", "sub/deeper/c.nra"] {
                        for clear_pwd in [false, true] {
                            let _env = if clear_pwd {
                                EnvVarGuard::remove("PWD")
                            } else {
                                EnvVarGuard::set("PWD", work.to_str().expect("utf8"))
                            };
                            let cfg = config::find_config(&config::get_directory(rel, false))?;
                            if cfg.print_width != 40 {
                                return Err(format!(
                                    "{rel} clear_pwd={clear_pwd}: got width {}",
                                    cfg.print_width
                                ));
                            }
                        }
                    }
                    let sub = work.join("sub");
                    let _sub_dir = DirGuard::enter(&sub);
                    let _env = EnvVarGuard::remove("PWD");
                    let cfg = config::find_config(&config::get_directory("b.nra", false))?;
                    if cfg.print_width != 40 {
                        return Err(format!("from sub: got width {}", cfg.print_width));
                    }
                    Ok(())
                }
                FmtCase::WorkspaceInheritance => {
                    let ws_root = root.join("testdata/workspaces/commands_fmt/root");
                    let ws_str = config::get_directory(ws_root.to_str().expect("utf8"), true);
                    let want_a =
                        config::get_directory(ws_root.join("a").to_str().expect("utf8"), true);
                    let a_dir = ws_root.join("a/src");
                    let b_dir = ws_root.join("b/src");
                    let plain_dir = ws_root.join("plain/deep");
                    let cfg_a = config::find_config_with(a_dir.to_str().expect("utf8"), |dir| {
                        (dir == want_a).then(|| ws_str.clone())
                    })?;
                    let cfg_b = config::find_config_with(b_dir.to_str().expect("utf8"), |_| {
                        Some(ws_str.clone())
                    })?;
                    let cfg_plain =
                        config::find_config_with(plain_dir.to_str().expect("utf8"), |_| None)?;
                    if !cfg_a.use_tabs || cfg_b.use_tabs || !cfg_plain.use_tabs {
                        return Err(format!(
                            "unexpected configs: a={cfg_a:?} b={cfg_b:?} plain={cfg_plain:?}"
                        ));
                    }
                    Ok(())
                }
            },
        );
    }

    // ---- Shared stability / gap verification (selfhost/tests/src/{fmtstable,fmtcomments}.nra)

    struct MovingComment {
        file: &'static str,
        number: usize,
        text: &'static str,
    }

    const MOVING_COMMENTS: &[MovingComment] = &[
        MovingComment {
            file: "comment_dropped_positions.nra",
            number: 0,
            text: "// after as",
        },
        MovingComment {
            file: "comment_dropped_positions.nra",
            number: 8,
            text: "// then branch",
        },
        MovingComment {
            file: "comment_dropped_positions.nra",
            number: 9,
            text: "/* before the inner condition */",
        },
        MovingComment {
            file: "comment_dropped_positions.nra",
            number: 10,
            text: "// own line after from",
        },
        MovingComment {
            file: "comment_dropped_positions.nra",
            number: 11,
            text: "/* block before the name */",
        },
        MovingComment {
            file: "comment_fixed_point.nra",
            number: 6,
            text: "// before the equals",
        },
        MovingComment {
            file: "comment_is_pattern.nra",
            number: 1,
            text: "// last alternative",
        },
        MovingComment {
            file: "comment_is_pattern_layout.nra",
            number: 2,
            text: "// last alternative",
        },
        MovingComment {
            file: "comment_is_pattern_layout.nra",
            number: 4,
            text: "// last alternative",
        },
        MovingComment {
            file: "comment_is_pattern_layout.nra",
            number: 5,
            text: "// last alternative",
        },
        MovingComment {
            file: "comment_is_pattern_layout.nra",
            number: 8,
            text: "/* a */",
        },
        MovingComment {
            file: "comment_is_pattern_layout.nra",
            number: 9,
            text: "// last alternative",
        },
        MovingComment {
            file: "comment_fixed_point.nra",
            number: 1,
            text: "// after the result",
        },
        MovingComment {
            file: "comment_fixed_point.nra",
            number: 2,
            text: "// after from",
        },
        MovingComment {
            file: "comment_fixed_point.nra",
            number: 3,
            text: "// after the comma",
        },
        MovingComment {
            file: "comment_fixed_point.nra",
            number: 4,
            text: "// after the dot",
        },
        MovingComment {
            file: "comment_fixed_point.nra",
            number: 5,
            text: "// before value",
        },
        MovingComment {
            file: "comment_paren_expr.nra",
            number: 3,
            text: "// paren end",
        },
        MovingComment {
            file: "comment_paren_expr.nra",
            number: 5,
            text: "/* out */",
        },
        MovingComment {
            file: "comment_paren_expr.nra",
            number: 12,
            text: "// t",
        },
        MovingComment {
            file: "comment_paren_expr.nra",
            number: 14,
            text: "// t",
        },
        MovingComment {
            file: "comment_paren_expr.nra",
            number: 16,
            text: "// t",
        },
        MovingComment {
            file: "comment_bracket_return.nra",
            number: 2,
            text: "// t",
        },
        MovingComment {
            file: "comment_is_subject.nra",
            number: 2,
            text: "/* t */",
        },
        MovingComment {
            file: "comment_paren_binary.nra",
            number: 0,
            text: "// x",
        },
        MovingComment {
            file: "comment_paren_binary.nra",
            number: 1,
            text: "// d",
        },
        MovingComment {
            file: "comment_paren_binary.nra",
            number: 2,
            text: "// d",
        },
        MovingComment {
            file: "comment_paren_binary.nra",
            number: 3,
            text: "// c",
        },
        MovingComment {
            file: "comment_paren_binary.nra",
            number: 4,
            text: "// c",
        },
        MovingComment {
            file: "comment_paren_conditional.nra",
            number: 1,
            text: "// c",
        },
        MovingComment {
            file: "comment_extern_from.nra",
            number: 1,
            text: "// own line after from",
        },
        MovingComment {
            file: "comment_extern_from.nra",
            number: 2,
            text: "// end of line after from",
        },
        MovingComment {
            file: "comment_paren_ends.nra",
            number: 0,
            text: "// c",
        },
        MovingComment {
            file: "comment_statement_ends.nra",
            number: 4,
            text: "// after the callee",
        },
        MovingComment {
            file: "comment_statement_ends.nra",
            number: 5,
            text: "/* after break */",
        },
        MovingComment {
            file: "comment_uses_line.nra",
            number: 0,
            text: "// c",
        },
        MovingComment {
            file: "comment_paren_ends.nra",
            number: 1,
            text: "// d",
        },
        MovingComment {
            file: "comment_paren_ends.nra",
            number: 2,
            text: "// a",
        },
        MovingComment {
            file: "comment_paren_ends.nra",
            number: 3,
            text: "// b",
        },
        MovingComment {
            file: "comment_declaration_keywords.nra",
            number: 0,
            text: "// after function",
        },
        MovingComment {
            file: "comment_declaration_keywords.nra",
            number: 1,
            text: "// after export",
        },
        MovingComment {
            file: "comment_declaration_keywords.nra",
            number: 2,
            text: "/* block */",
        },
        MovingComment {
            file: "comment_declaration_keywords.nra",
            number: 3,
            text: "// line",
        },
        MovingComment {
            file: "comment_declaration_keywords.nra",
            number: 4,
            text: "// after test",
        },
        MovingComment {
            file: "comment_declaration_keywords.nra",
            number: 5,
            text: "// in an implement block",
        },
        MovingComment {
            file: "comment_declaration_keywords.nra",
            number: 7,
            text: "/* name */",
        },
        MovingComment {
            file: "comment_import_lines.nra",
            number: 0,
            text: "// after import",
        },
        MovingComment {
            file: "comment_import_lines.nra",
            number: 1,
            text: "/* after the alias */",
        },
        MovingComment {
            file: "comment_import_lines.nra",
            number: 2,
            text: "// after as",
        },
        MovingComment {
            file: "comment_import_lines.nra",
            number: 3,
            text: "/* a */",
        },
        MovingComment {
            file: "comment_import_lines.nra",
            number: 4,
            text: "// b",
        },
        MovingComment {
            file: "comment_import_lines.nra",
            number: 5,
            text: "/* c */",
        },
        MovingComment {
            file: "comment_import_lines.nra",
            number: 6,
            text: "// after the brace",
        },
        MovingComment {
            file: "comment_header_block.nra",
            number: 0,
            text: "/* c */",
        },
        MovingComment {
            file: "comment_header_block.nra",
            number: 1,
            text: "/* a */",
        },
        MovingComment {
            file: "comment_header_block.nra",
            number: 2,
            text: "/* b */",
        },
        MovingComment {
            file: "comment_after_derives.nra",
            number: 0,
            text: "//",
        },
        MovingComment {
            file: "comment_after_uses.nra",
            number: 0,
            text: "//",
        },
        MovingComment {
            file: "comment_let_type.nra",
            number: 0,
            text: "//",
        },
        MovingComment {
            file: "comment_generic_args_line.nra",
            number: 0,
            text: "//",
        },
        MovingComment {
            file: "comment_ternary_before_colon.nra",
            number: 0,
            text: "/*C*/",
        },
        MovingComment {
            file: "comment_generic_close.nra",
            number: 0,
            text: "//",
        },
        MovingComment {
            file: "comment_map_value.nra",
            number: 0,
            text: "//",
        },
        MovingComment {
            file: "comment_implement_for.nra",
            number: 0,
            text: "//",
        },
        MovingComment {
            file: "comment_member_access.nra",
            number: 0,
            text: "//C",
        },
        MovingComment {
            file: "comment_result_type.nra",
            number: 0,
            text: "//",
        },
    ];

    fn position_end(text: &str, position: usize) -> Option<usize> {
        let bytes = text.as_bytes();
        let mut line_end = position;
        while line_end < bytes.len() && bytes[line_end].is_ascii_digit() {
            line_end += 1;
        }
        if line_end == position || bytes.get(line_end) != Some(&b':') {
            return None;
        }
        let mut col_end = line_end + 1;
        while col_end < bytes.len() && bytes[col_end].is_ascii_digit() {
            col_end += 1;
        }
        (col_end > line_end + 1).then_some(col_end)
    }

    fn drop_token_position(line: &str) -> &str {
        if let Some(end) = position_end(line, 0)
            && line.as_bytes().get(end) == Some(&b' ')
        {
            return &line[end + 1..];
        }
        line
    }

    fn keep_tokens(dump: &str) -> String {
        let tokens: Vec<&str> = dump.split('\n').map(drop_token_position).collect();
        let mut dropped = vec![false; tokens.len()];
        let mut open = Vec::new();
        for (index, &token) in tokens.iter().enumerate() {
            if token == "punct (" {
                let grouping = if index == 0 {
                    true
                } else {
                    let before = tokens[index - 1];
                    before.starts_with("newline ")
                        || before == "keyword return"
                        || before == "keyword uses"
                        || before == "ident requires"
                        || before == "keyword requires"
                        || (before.starts_with("punct ")
                            && before != "punct )"
                            && before != "punct ]"
                            && before != "punct }")
                };
                dropped[index] = grouping;
                open.push(index);
            } else if token == "punct )"
                && let Some(idx) = open.pop()
            {
                dropped[index] = dropped[idx];
            }
        }
        let mut kept = String::new();
        for (index, &token) in tokens.iter().enumerate() {
            if !dropped[index] && token != "punct ," && !token.starts_with("newline ") {
                kept.push_str(token);
                kept.push('\n');
            }
        }
        kept
    }

    fn strip_positions(dump: &str) -> String {
        let mut result = String::with_capacity(dump.len());
        for line in dump.split('\n') {
            let trimmed = line.trim_start_matches(' ');
            let start = line.len() - trimmed.len();
            let word_end = line[start..].find(' ').map_or(line.len(), |i| start + i);
            let no_pos = if word_end > start
                && word_end < line.len()
                && let Some(end) = position_end(line, word_end + 1)
            {
                format!("{}{}", &line[..word_end], &line[end..])
            } else {
                line.to_owned()
            };
            let no_ends = remove_ends(&no_pos);
            result.push_str(&shorten_hidden_names(&no_ends));
            result.push('\n');
        }
        result
    }

    fn remove_ends(text: &str) -> String {
        let marker = " end=";
        let mut out = String::with_capacity(text.len());
        let mut pos = 0;
        while let Some(rel) = text[pos..].find(marker) {
            let hit = pos + rel;
            out.push_str(&text[pos..hit]);
            if let Some(end) = position_end(text, hit + marker.len()) {
                pos = end;
            } else {
                out.push_str(marker);
                pos = hit + marker.len();
            }
        }
        out.push_str(&text[pos..]);
        out
    }

    fn shorten_hidden_names(text: &str) -> String {
        let marker = "__for_";
        if !text.contains(marker) {
            return text.to_owned();
        }
        let bytes = text.as_bytes();
        let mut out = String::with_capacity(text.len());
        let mut pos = 0;
        while let Some(rel) = text[pos..].find(marker) {
            let hit = pos + rel;
            out.push_str(&text[pos..hit]);
            out.push_str(marker);
            let after_marker = hit + marker.len();
            let mut first_end = after_marker;
            while first_end < bytes.len() && bytes[first_end].is_ascii_digit() {
                first_end += 1;
            }
            if first_end > after_marker && bytes.get(first_end) == Some(&b'_') {
                let mut second_end = first_end + 1;
                while second_end < bytes.len() && bytes[second_end].is_ascii_digit() {
                    second_end += 1;
                }
                if second_end > first_end + 1 {
                    pos = second_end;
                    continue;
                }
            }
            pos = after_marker;
        }
        out.push_str(&text[pos..]);
        out
    }

    fn trim_comment_end(text: &str) -> String {
        let mut current = text.to_owned();
        loop {
            let mut trimmed = current.trim_end_matches(' ').to_owned();
            for esc in ["\\t", "\\r", "\\n"] {
                if let Some(stripped) = trimmed.strip_suffix(esc) {
                    trimmed = stripped.to_owned();
                }
            }
            if trimmed == current {
                return current;
            }
            current = trimmed;
        }
    }

    fn comment_text(line: &str) -> Option<&str> {
        if !line.starts_with("comment ") {
            return None;
        }
        let mut pos = 0;
        for _ in 0..5 {
            pos = pos + line[pos..].find(' ')? + 1;
        }
        line[pos..].strip_prefix('"')?.strip_suffix('"')
    }

    fn is_moving(file: &str, number: usize, text: &str) -> bool {
        MOVING_COMMENTS
            .iter()
            .any(|m| m.file == file && m.number == number && m.text == text)
    }

    fn list_comments(dump: &str, file: &str, keep_placement: bool) -> String {
        use std::fmt::Write as _;

        let mut texts = Vec::new();
        let mut attached = Vec::new();
        for line in dump.split('\n') {
            if let Some(quoted) = comment_text(line) {
                texts.push(trim_comment_end(quoted));
            } else {
                let fields: Vec<&str> = line.split(' ').filter(|s| !s.is_empty()).collect();
                if fields.len() == 4
                    && fields[0] == "attached"
                    && let Ok(index) = fields[3].parse::<usize>()
                {
                    let kind = if fields[1].starts_with("file") {
                        "file"
                    } else {
                        &fields[1][..1]
                    };
                    if attached.len() <= index {
                        attached.resize(index + 1, String::new());
                    }
                    attached[index] = format!("{kind} {}", fields[2]);
                }
            }
        }
        let mut out = String::new();
        for (index, text) in texts.iter().enumerate() {
            out.push_str(text);
            if keep_placement && !is_moving(file, index, text) {
                let place = attached.get(index).map_or("", String::as_str);
                let _ = write!(out, "  [{place}]");
            }
            out.push('\n');
        }
        out
    }

    fn first_diff(label: &str, want: &str, got: &str) -> String {
        let want_lines: Vec<&str> = want.split('\n').collect();
        let got_lines: Vec<&str> = got.split('\n').collect();
        let mut idx = 0;
        while idx < want_lines.len() && idx < got_lines.len() && want_lines[idx] == got_lines[idx] {
            idx += 1;
        }
        let w = want_lines.get(idx).copied().unwrap_or("<eof>");
        let g = got_lines.get(idx).copied().unwrap_or("<eof>");
        format!("{label} differs at line {}: want {w:?}, got {g:?}", idx + 1)
    }

    fn check_formatted(
        source: &str,
        moving_file: &str,
        keep_placement: bool,
        preparsed: Option<(&str, &Trivia)>,
    ) -> Result<(), String> {
        let before_tree_owned;
        let before_triv_owned;
        let (before_tree, before_triv) = if let Some((tree, triv)) = preparsed {
            (tree, triv)
        } else {
            let Ok((parsed_before, triv)) = parser::parse_with_trivia(source, 0) else {
                return match nox_fmt::format_source(source, config::create_default_config()) {
                    Err(_) => Ok(()),
                    Ok(_) => Err(String::from(
                        "unparseable source did not fail format_source",
                    )),
                };
            };
            before_tree_owned = strip_positions(&astdump::dump(&parsed_before.file));
            before_triv_owned = triv;
            (before_tree_owned.as_str(), &before_triv_owned)
        };

        let once = nox_fmt::format_source(source, config::create_default_config())?;
        let twice = nox_fmt::format_source(&once, config::create_default_config())?;
        if once != twice {
            return Err(first_diff("formatting twice", &once, &twice));
        }

        let before_toks = keep_tokens(&lexer::dump_tokens(
            &lexer::lex(source).map_err(|e| e.message)?,
        ));
        let after_toks = keep_tokens(&lexer::dump_tokens(
            &lexer::lex(&once).map_err(|e| e.message)?,
        ));
        if before_toks != after_toks {
            return Err(first_diff("tokens", &before_toks, &after_toks));
        }

        let (after_parsed, after_triv) =
            parser::parse_with_trivia(&once, 0).map_err(|e| e.message)?;
        let before_comments =
            list_comments(&triviadump::dump(before_triv), moving_file, keep_placement);
        let after_comments =
            list_comments(&triviadump::dump(&after_triv), moving_file, keep_placement);
        if before_comments != after_comments {
            return Err(first_diff("comments", &before_comments, &after_comments));
        }

        let after_tree = strip_positions(&astdump::dump(&after_parsed.file));
        if before_tree != after_tree {
            return Err(first_diff("tree", before_tree, &after_tree));
        }
        Ok(())
    }

    // ---- fmt-stable suite (selfhost/tests/src/fmtstable.nra)

    #[test]
    fn fmt_stable() {
        const EDGE_CASES: &[(&str, &str)] = &[
            ("only_comments.nra", "// a\n\n\n/* b */\n"),
            ("crlf.nra", "// a\r\nfunction f() {\r\n  // b\r\n}\r\n"),
            ("empty.nra", ""),
        ];

        enum StableCase {
            File(PathBuf, String),
            Edge(&'static str, &'static str),
        }

        let root = narra_src();
        let mut paths = find_nra_recursive(&root.join("testdata"));
        paths.extend(find_nra_recursive(&root.join("selfhost/src")));

        let mut cases: Vec<StableCase> = paths
            .into_iter()
            .map(|p| {
                let rel = p
                    .strip_prefix(&root)
                    .unwrap_or(&p)
                    .to_string_lossy()
                    .into_owned();
                StableCase::File(p, rel)
            })
            .collect();
        for &(name, src) in EDGE_CASES {
            cases.push(StableCase::Edge(name, src));
        }

        run_suite(
            "fmt-stable",
            &cases,
            |c| match c {
                StableCase::File(_, rel) => rel.clone(),
                StableCase::Edge(name, _) => format!("edge/{name}"),
            },
            |c| match c {
                StableCase::File(path, _) => {
                    let source = fs::read_to_string(path).map_err(|e| e.to_string())?;
                    let file_name = path
                        .file_name()
                        .and_then(|s| s.to_str())
                        .unwrap_or_default();
                    check_formatted(&source, file_name, true, None)
                }
                StableCase::Edge(name, src) => check_formatted(src, name, true, None),
            },
        );
    }

    // ---- fmt-comments suite (selfhost/tests/src/fmtcomments.nra + tools/fmtgaps.nra)

    fn is_sampled(relative: &str) -> bool {
        let mut hash = 0_u64;
        for byte in relative.bytes() {
            hash = (hash * 31 + u64::from(byte)) % 1_000_003;
        }
        let mut z = 20_261_203_u64
            .wrapping_add(hash)
            .wrapping_add(0x9e37_79b9_7f4a_7c15);
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        ((z ^ (z >> 31)) % 8) == 0
    }

    fn trim_end_ws(source: &str) -> &str {
        source.trim_end_matches(['\n', '\r', ' ', '\t'])
    }

    enum GapKind {
        Insert {
            offset: usize,
            comment: &'static str,
        },
        End {
            trim: bool,
            comment: &'static str,
        },
    }

    struct GapSpec {
        label: String,
        kind: GapKind,
    }

    impl GapSpec {
        fn build(&self, source: &str) -> String {
            match self.kind {
                GapKind::Insert { offset, comment } => {
                    format!("{}{comment}{}", &source[..offset], &source[offset..])
                }
                GapKind::End { trim, comment } => {
                    let base = if trim { trim_end_ws(source) } else { source };
                    format!("{base}{comment}")
                }
            }
        }
    }

    struct GapFile {
        source: String,
        original_tree: String,
        file_name: String,
        gaps: Vec<GapSpec>,
        next_gap: std::sync::atomic::AtomicUsize,
        failed: std::sync::atomic::AtomicBool,
        error: Mutex<Option<String>>,
    }

    fn build_gap_file(path: &Path) -> Result<Option<GapFile>, String> {
        let source = fs::read_to_string(path).map_err(|e| e.to_string())?;
        let Ok((parsed, _)) = parser::parse_with_trivia(&source, 0) else {
            return Ok(None);
        };
        let Ok(tokens) = lexer::lex(&source) else {
            return Ok(None);
        };
        let original_tree = strip_positions(&astdump::dump(&parsed.file));
        let line_index = LineIndex::new(&source);
        let file_name = path
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or_default()
            .to_owned();

        let mut gaps = Vec::with_capacity(tokens.len() * 2 + 5);
        for token in &tokens {
            if token.kind == TokenKind::TokEof {
                continue;
            }
            let offset = token.start;
            if token.kind == TokenKind::TokNewline {
                let line_start = line_index
                    .line_range(usize::try_from(token.line - 1).unwrap_or(0))
                    .start;
                if source[line_start..offset].contains("//") {
                    continue;
                }
            }
            let pos_label = format!("{}:{}", token.line, token.column);
            gaps.push(GapSpec {
                label: format!("{pos_label} block"),
                kind: GapKind::Insert {
                    offset,
                    comment: "/* c */",
                },
            });
            gaps.push(GapSpec {
                label: format!("{pos_label} line"),
                kind: GapKind::Insert {
                    offset,
                    comment: "// c\n",
                },
            });
        }
        gaps.push(GapSpec {
            label: String::from("end-block"),
            kind: GapKind::End {
                trim: false,
                comment: "/* c */",
            },
        });
        gaps.push(GapSpec {
            label: String::from("end-line"),
            kind: GapKind::End {
                trim: false,
                comment: "// c\n",
            },
        });
        gaps.push(GapSpec {
            label: String::from("bare-block"),
            kind: GapKind::End {
                trim: true,
                comment: "/* c */",
            },
        });
        gaps.push(GapSpec {
            label: String::from("bare-line"),
            kind: GapKind::End {
                trim: true,
                comment: "// c",
            },
        });
        gaps.push(GapSpec {
            label: String::from("bare-line-newline"),
            kind: GapKind::End {
                trim: true,
                comment: "// c\n",
            },
        });

        Ok(Some(GapFile {
            source,
            original_tree,
            file_name,
            gaps,
            next_gap: std::sync::atomic::AtomicUsize::new(0),
            failed: std::sync::atomic::AtomicBool::new(false),
            error: Mutex::new(None),
        }))
    }

    fn run_gap_spec(file: &GapFile, spec: &GapSpec) -> Result<(), String> {
        let variant = spec.build(&file.source);
        let Ok((vp, vtriv)) = parser::parse_with_trivia(&variant, 0) else {
            return Ok(());
        };
        if strip_positions(&astdump::dump(&vp.file)) != file.original_tree {
            return Ok(());
        }
        check_formatted(
            &variant,
            &file.file_name,
            false,
            Some((&file.original_tree, &vtriv)),
        )
        .map_err(|err| format!("{}: {err}", spec.label))
    }

    #[test]
    fn fmt_comments() {
        let root = narra_src();
        let fmt_dir = root.join("testdata/fmt");
        let mut seen = BTreeSet::new();
        for path in find_nra_recursive(&fmt_dir) {
            seen.insert(path);
        }
        for path in find_nra_recursive(&root.join("testdata")) {
            let rel = path
                .strip_prefix(&root)
                .unwrap_or(&path)
                .to_string_lossy()
                .replace('\\', "/");
            if !rel.contains("/fmt/")
                && is_sampled(&rel)
                && fs::metadata(&path).is_ok_and(|m| m.len() <= 20_000)
            {
                seen.insert(path);
            }
        }
        let cases: Vec<PathBuf> = seen.into_iter().collect();
        let labels: Vec<String> = cases
            .iter()
            .map(|p| {
                p.strip_prefix(&root)
                    .unwrap_or(p)
                    .to_string_lossy()
                    .into_owned()
            })
            .collect();

        let mut results: Vec<Result<(), String>> = vec![Ok(()); cases.len()];
        let mut prepared: Vec<(usize, GapFile)> = Vec::with_capacity(cases.len());
        for (idx, path) in cases.iter().enumerate() {
            match build_gap_file(path) {
                Ok(Some(file)) => prepared.push((idx, file)),
                Ok(None) => {}
                Err(err) => results[idx] = Err(err),
            }
        }

        let workers = std::thread::available_parallelism()
            .map_or(1, std::num::NonZeroUsize::get)
            .min(prepared.len().max(1));
        let cursor = std::sync::atomic::AtomicUsize::new(0);
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| {
                    loop {
                        let file_pos = cursor.load(Ordering::Acquire);
                        let Some((_, file)) = prepared.get(file_pos) else {
                            break;
                        };
                        let gap_idx = if file.failed.load(Ordering::Relaxed) {
                            file.gaps.len()
                        } else {
                            file.next_gap.fetch_add(1, Ordering::Relaxed)
                        };
                        if let Some(spec) = file.gaps.get(gap_idx) {
                            if let Err(err) = run_gap_spec(file, spec) {
                                file.failed.store(true, Ordering::Relaxed);
                                let mut slot = file.error.lock();
                                if slot.is_none() {
                                    *slot = Some(err);
                                }
                            }
                        } else {
                            let _ = cursor.compare_exchange(
                                file_pos,
                                file_pos + 1,
                                Ordering::Release,
                                Ordering::Relaxed,
                            );
                        }
                    }
                });
            }
        });

        for (idx, file) in prepared {
            if let Some(err) = file.error.into_inner() {
                results[idx] = Err(err);
            }
        }
        collect_suite_results("fmt-comments", &labels, &results);
    }
}
