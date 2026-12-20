//! Parser and AST dump golden tests against `$NARRA_SRC/testdata/{parse,astdump}`

#[cfg(test)]
mod tests {
    use std::collections::HashSet;
    use std::fs;
    use std::path::{Path, PathBuf};

    use nox_syntax::{astdump, idcheck, lexer, parser};

    const AST_KINDS: &[&str] = &[
        "file",
        "import",
        "func",
        "const",
        "struct",
        "enum",
        "distinct",
        "alias",
        "test",
        "trait",
        "impl",
        "variant",
        "field",
        "param",
        "type",
        "block",
        "var",
        "assign",
        "exprstmt",
        "return",
        "if",
        "while",
        "for",
        "break",
        "continue",
        "yield",
        "int",
        "float",
        "string",
        "char",
        "bool",
        "template",
        "ident",
        "field-expr",
        "is",
        "index",
        "map",
        "call",
        "arg",
        "unary",
        "binary",
        "structlit",
        "init",
        "array",
        "match",
        "arm",
        "blockexpr",
        "arrow",
        "await",
        "async",
        "pat-wildcard",
        "pat-name",
        "pat-ctor",
        "pat-struct",
        "fieldpat",
        "pat-tuple",
        "pat-lit",
    ];

    fn testdata_dir() -> PathBuf {
        let root =
            std::env::var("NARRA_SRC").expect("NARRA_SRC must be set (run via devenv shell)");
        PathBuf::from(root).join("testdata")
    }

    fn list_nra_files(dir: &Path) -> Vec<PathBuf> {
        let mut files: Vec<PathBuf> = fs::read_dir(dir)
            .expect("read directory")
            .filter_map(|entry| {
                let path = entry.ok()?.path();
                (path.extension().and_then(|e| e.to_str()) == Some("nra")).then_some(path)
            })
            .collect();
        files.sort();
        files
    }

    #[test]
    fn test_parse_goldens() {
        let dir = testdata_dir().join("parse");
        let files = list_nra_files(&dir);
        assert!(!files.is_empty(), "expected .nra files in testdata/parse");

        let mut passed = 0_usize;
        let mut total = 0_usize;
        let mut diffs = Vec::new();

        for path in &files {
            total += 1;
            let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            let source = fs::read_to_string(path).expect("read .nra");
            let want = fs::read_to_string(path.with_extension("ast")).expect("read .ast");

            let got = match parser::parse(&source, 0) {
                Ok(result) => {
                    if let Err(err) = idcheck::check_id_list(
                        &idcheck::collect_ids(&result.file),
                        0,
                        result.next_id,
                    ) {
                        format!("idcheck error: {err}\n")
                    } else if lexer::lex(&source).as_ref().ok() != Some(&result.tokens) {
                        String::from("tokens differ from lex\n")
                    } else {
                        astdump::dump(&result.file)
                    }
                }
                Err(diag) => format!("error {}\n", parser::format_diagnostic(&diag)),
            };

            if got == want {
                passed += 1;
            } else if diffs.len() < 5 {
                diffs.push(format!("=== {name} ===\nwant:\n{want}\ngot:\n{got}"));
            }
        }

        println!("parse: {passed}/{total}");
        assert!(passed == total, "parse diffs:\n{}", diffs.join("\n"));
    }

    #[test]
    fn test_astdump_goldens() {
        let dir = testdata_dir().join("astdump");
        let files = list_nra_files(&dir);
        assert!(!files.is_empty(), "expected .nra files in testdata/astdump");

        let mut passed = 0_usize;
        let mut total = 0_usize;
        let mut diffs = Vec::new();
        let mut seen_kinds = HashSet::new();

        for path in &files {
            total += 1;
            let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            let source = fs::read_to_string(path).expect("read .nra");
            let want = fs::read_to_string(path.with_extension("ast")).expect("read .ast");

            let got = match parser::parse(&source, 0) {
                Ok(result) => {
                    if let Err(err) = idcheck::check_id_list(
                        &idcheck::collect_ids(&result.file),
                        0,
                        result.next_id,
                    ) {
                        format!("idcheck error: {err}\n")
                    } else {
                        astdump::dump(&result.file)
                    }
                }
                Err(diag) => format!("error {}\n", parser::format_diagnostic(&diag)),
            };

            for line in want.lines() {
                let trimmed = line.trim_start_matches(' ');
                if !trimmed.is_empty() && !trimmed.starts_with('.') {
                    let word = trimmed.split(' ').next().unwrap_or("");
                    seen_kinds.insert(word.to_owned());
                }
            }

            if got == want {
                passed += 1;
            } else if diffs.len() < 5 {
                diffs.push(format!("=== {name} ===\nwant:\n{want}\ngot:\n{got}"));
            }
        }

        total += 1;
        let missing: Vec<&&str> = AST_KINDS
            .iter()
            .filter(|&&kind| !seen_kinds.contains(kind))
            .collect();
        if missing.is_empty() {
            passed += 1;
        } else if diffs.len() < 5 {
            diffs.push(format!(
                "=== coverage/astdump ===\nmissing kinds: {missing:?}"
            ));
        }

        println!("astdump: {passed}/{total}");
        assert!(passed == total, "astdump diffs:\n{}", diffs.join("\n"));
    }
}
