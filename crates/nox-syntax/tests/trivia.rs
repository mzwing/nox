//! Trivia golden and corpus consistency tests against `$NARRA_SRC`

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::{Path, PathBuf};

    use nox_syntax::{parser, triviadump};

    const EDGE_CASES: &[(&str, &str)] = &[
        ("only_comments.nra", "// a\n/* b */\n"),
        ("crlf.nra", "// a\r\nfunction f() {\r\n  // b\r\n}\r\n"),
        ("template.nra", "const a = `x ${1 + (2)} y` // c\n"),
    ];

    fn narra_root() -> PathBuf {
        PathBuf::from(
            std::env::var("NARRA_SRC").expect("NARRA_SRC must be set (run via devenv shell)"),
        )
    }

    fn collect_nra_recursive(dir: &Path, out: &mut Vec<PathBuf>) {
        let mut children = Vec::new();
        let mut files = Vec::new();
        for entry in fs::read_dir(dir).expect("read dir").filter_map(Result::ok) {
            let Ok(kind) = entry.file_type() else {
                continue;
            };
            let path = entry.path();
            if kind.is_dir() {
                children.push(path);
            } else if kind.is_file() && path.extension().and_then(|e| e.to_str()) == Some("nra") {
                files.push(path);
            }
        }
        files.sort();
        out.extend(files);
        children.sort();
        for child in children {
            collect_nra_recursive(&child, out);
        }
    }

    #[test]
    fn test_trivia_goldens() {
        let root = narra_root();
        let fmt_dir = root.join("testdata/fmt");
        let mut golden_files: Vec<PathBuf> = fs::read_dir(&fmt_dir)
            .expect("read testdata/fmt")
            .filter_map(|entry| {
                let path = entry.ok()?.path();
                let name = path.file_name()?.to_str()?;
                (name.starts_with("trivia_")
                    && path.extension().and_then(|e| e.to_str()) == Some("nra"))
                .then_some(path)
            })
            .collect();
        golden_files.sort();
        assert!(
            !golden_files.is_empty(),
            "expected trivia_*.nra in testdata/fmt"
        );

        let mut passed = 0_usize;
        let mut total = 0_usize;
        let mut diffs = Vec::new();

        for path in &golden_files {
            total += 1;
            let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            let source = fs::read_to_string(path).expect("read .nra");
            let want = fs::read_to_string(path.with_extension("out")).expect("read .out");
            let got = match parser::parse_with_trivia(&source, 0) {
                Ok((_, trivia)) => triviadump::dump(&trivia),
                Err(diag) => format!("error {}\n", parser::format_diagnostic(&diag)),
            };
            if got == want {
                passed += 1;
            } else if diffs.len() < 5 {
                diffs.push(format!("=== golden/{name} ===\nwant:\n{want}\ngot:\n{got}"));
            }
        }

        let mut corpus = Vec::new();
        collect_nra_recursive(&root.join("testdata"), &mut corpus);
        collect_nra_recursive(&root.join("selfhost/src"), &mut corpus);

        for path in &corpus {
            total += 1;
            let source = fs::read_to_string(path).expect("read corpus .nra");
            if let Some(problem) = triviadump::check(&source) {
                if diffs.len() < 5 {
                    diffs.push(format!("=== check/{} ===\n{problem}", path.display()));
                }
            } else {
                passed += 1;
            }
        }

        for &(name, source) in EDGE_CASES {
            total += 1;
            if let Some(problem) = triviadump::check(source) {
                if diffs.len() < 5 {
                    diffs.push(format!("=== check/edge/{name} ===\n{problem}"));
                }
            } else {
                passed += 1;
            }
        }

        println!("trivia: {passed}/{total}");
        assert!(passed == total, "trivia diffs:\n{}", diffs.join("\n"));
    }
}
