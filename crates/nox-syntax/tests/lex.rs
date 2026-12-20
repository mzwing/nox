//! Lexer golden tests against `$NARRA_SRC/testdata/lex` and `lex/position_limit`

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;

    use nox_syntax::lexer::{self, POSITION_LIMIT};

    fn testdata_dir() -> PathBuf {
        let root =
            std::env::var("NARRA_SRC").expect("NARRA_SRC must be set (run via devenv shell)");
        PathBuf::from(root).join("testdata")
    }

    #[test]
    fn test_lex_goldens() {
        let dir = testdata_dir().join("lex");
        let mut files: Vec<PathBuf> = fs::read_dir(&dir)
            .expect("read testdata/lex")
            .filter_map(|entry| {
                let path = entry.ok()?.path();
                (path.extension().and_then(|e| e.to_str()) == Some("nra")).then_some(path)
            })
            .collect();
        files.sort();
        assert!(!files.is_empty(), "expected .nra files in testdata/lex");

        let mut passed = 0_usize;
        let mut total = 0_usize;
        let mut diffs = Vec::new();

        for path in &files {
            total += 1;
            let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            let source = fs::read_to_string(path).expect("read .nra");
            let golden_path = path.with_extension("lex");
            let want = fs::read_to_string(&golden_path).expect("read .lex");

            let got = match lexer::lex(&source) {
                Ok(tokens) => lexer::dump_tokens(&tokens),
                Err(error) => format!("error {}\n", lexer::format_lex_error(&error)),
            };

            if got == want {
                passed += 1;
            } else if diffs.len() < 5 {
                diffs.push(format!("=== {name} ===\nwant:\n{want}\ngot:\n{got}"));
            }
        }

        let limit = usize::try_from(POSITION_LIMIT).expect("positive POSITION_LIMIT");
        let limit_msg = format!(
            "a source line or column must be below {POSITION_LIMIT}; split the file or the line"
        );
        let limit_cases = [
            (
                "column below",
                format!("x{}y\n", " ".repeat(limit - 3)),
                None,
            ),
            (
                "column at",
                format!("x{}y\n", " ".repeat(limit - 2)),
                Some(format!("error 1:{POSITION_LIMIT}: {limit_msg}\n")),
            ),
            ("line below", format!("{}x\n", "\n".repeat(limit - 2)), None),
            (
                "line at",
                format!("{}x\n", "\n".repeat(limit - 1)),
                Some(format!("error {POSITION_LIMIT}:1: {limit_msg}\n")),
            ),
        ];

        total += 1;
        let mut limit_ok = true;
        for (label, source, wanted) in limit_cases {
            match (lexer::lex(&source), wanted) {
                (Ok(_), None) => {}
                (Err(err), Some(want)) => {
                    let got = format!("error {}\n", lexer::format_lex_error(&err));
                    if got != want {
                        limit_ok = false;
                        if diffs.len() < 5 {
                            diffs.push(format!(
                                "=== lex/position_limit ({label}) ===\nwant: {want}\ngot: {got}"
                            ));
                        }
                    }
                }
                (res, want) => {
                    limit_ok = false;
                    if diffs.len() < 5 {
                        diffs.push(format!(
                            "=== lex/position_limit ({label}) ===\nwant: {want:?}\ngot: {res:?}"
                        ));
                    }
                }
            }
        }
        if limit_ok {
            passed += 1;
        }

        println!("lex: {passed}/{total}");
        assert!(passed == total, "lex diffs:\n{}", diffs.join("\n"));
    }
}
