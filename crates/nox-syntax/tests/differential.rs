//! Differential check against `narrac parse` over `$NARRA_SRC/selfhost`, `$NARRA_SRC/std/src`
//! and `UniMusic` (when present)

#![feature(nonpoison_mutex, sync_nonpoison)]

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::sync::nonpoison::Mutex;

    use nox_syntax::{astdump, idcheck, lexer, parser, triviadump};

    const UNIMUSIC_DIR: &str = "/Users/mzwing/repos/LiteUni/UniMusic";

    fn collect_nra_recursive(dir: &Path, out: &mut Vec<PathBuf>) {
        let mut entries: Vec<PathBuf> = fs::read_dir(dir)
            .expect("read dir")
            .filter_map(|entry| Some(entry.ok()?.path()))
            .collect();
        entries.sort();
        for path in entries {
            if path.is_dir() {
                collect_nra_recursive(&path, out);
            } else if path.extension().and_then(|e| e.to_str()) == Some("nra") {
                out.push(path);
            }
        }
    }

    fn run_narrac_parse(path: &Path) -> Result<String, String> {
        let output = Command::new("narrac")
            .arg("parse")
            .arg(path)
            .output()
            .expect("run narrac parse");
        match output.status.code() {
            Some(0) => Ok(String::from_utf8(output.stdout).expect("utf-8 stdout")),
            Some(1) => Err(String::from_utf8(output.stderr).expect("utf-8 stderr")),
            other => panic!(
                "unexpected narrac parse exit {other:?} on {}: {}",
                path.display(),
                String::from_utf8_lossy(&output.stderr)
            ),
        }
    }

    #[test]
    fn test_differential_narrac_parse() {
        if Command::new("narrac").arg("--version").output().is_err() {
            println!("differential: skipped (narrac not on PATH)");
            return;
        }
        let narra_src =
            std::env::var("NARRA_SRC").expect("NARRA_SRC must be set (run via devenv shell)");
        let root = PathBuf::from(narra_src);

        let mut files = Vec::new();
        collect_nra_recursive(&root.join("selfhost"), &mut files);
        collect_nra_recursive(&root.join("std/src"), &mut files);
        let unimusic = Path::new(UNIMUSIC_DIR);
        let unimusic_present = unimusic.is_dir();
        if unimusic_present {
            collect_nra_recursive(unimusic, &mut files);
        }
        assert!(!files.is_empty(), "expected .nra files in corpus");

        let total = files.len();
        let workers = std::thread::available_parallelism().map_or(4, std::num::NonZeroUsize::get);
        let next = std::sync::atomic::AtomicUsize::new(0);
        let passed = std::sync::atomic::AtomicUsize::new(0);
        let diffs: Mutex<Vec<String>> = Mutex::new(Vec::new());

        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| {
                    loop {
                        let index = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some(path) = files.get(index) else {
                            break;
                        };
                        let source = fs::read_to_string(path).expect("read .nra");
                        let expected = run_narrac_parse(path);
                        let got = match parser::parse(&source, 0) {
                            Ok(result) => {
                                if let Err(err) = idcheck::check_id_list(
                                    &idcheck::collect_ids(&result.file),
                                    0,
                                    result.next_id,
                                ) {
                                    Err(format!("idcheck error: {err}\n"))
                                } else if lexer::lex(&source).as_ref().ok() != Some(&result.tokens)
                                {
                                    Err(String::from("tokens differ from lex\n"))
                                } else if let Some(problem) = triviadump::check(&source) {
                                    Err(format!("trivia check error: {problem}\n"))
                                } else {
                                    Ok(astdump::dump(&result.file))
                                }
                            }
                            Err(diag) => {
                                Err(format!("error {}\n", parser::format_diagnostic(&diag)))
                            }
                        };
                        if got == expected {
                            passed.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        } else {
                            let mut guard = diffs.lock();
                            if guard.len() < 5 {
                                let entry = format!(
                                    "=== {} ===\nwant: {:?}\ngot: {:?}",
                                    path.display(),
                                    expected,
                                    got
                                );
                                guard.push(entry);
                            }
                            drop(guard);
                        }
                    }
                });
            }
        });

        let passed_count = passed.load(std::sync::atomic::Ordering::Relaxed);
        let diff_list = diffs.into_inner();
        println!(
            "differential (selfhost + std/src{}): {passed_count}/{total}",
            if unimusic_present { " + UniMusic" } else { "" }
        );
        assert!(
            passed_count == total,
            "differential diffs:\n{}",
            diff_list.join("\n")
        );
    }
}
