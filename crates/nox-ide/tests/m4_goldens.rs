//! Golden tests matching `narrac query` and M4 LSP navigation outputs

#[cfg(test)]
mod m4_goldens {
    use lsp_types::Position;
    use nox_db::{AnalysisHost, uri};
    use nox_syntax::line_index::PositionEncoding;
    use serde_json::Value;

    struct QueryCase {
        cmd: String,
        want: String,
        exit_code: i32,
        expect_stderr: bool,
    }

    fn parse_golden_queries(path: &str) -> Vec<QueryCase> {
        let text = std::fs::read_to_string(path).expect("read queries.txt");
        let mut cases: Vec<QueryCase> = Vec::new();
        for line in text.lines() {
            if let Some(cmd) = line.strip_prefix("> ") {
                cases.push(QueryCase {
                    cmd: cmd.trim().to_owned(),
                    want: String::new(),
                    exit_code: 0,
                    expect_stderr: false,
                });
            } else if let Some(case) = cases.last_mut() {
                if let Some(code_str) = line.strip_prefix("# exit ") {
                    case.exit_code = code_str.trim().parse().expect("exit code");
                } else if line == "# stderr" {
                    case.expect_stderr = true;
                } else {
                    case.want.push_str(line);
                    case.want.push('\n');
                }
            }
        }
        cases
    }

    fn run_query_suite(suite: &str) {
        let narra_src = uri::clean_windows_path(&std::env::var("NARRA_SRC").expect("NARRA_SRC"));
        let pkg_dir = format!("{narra_src}/testdata/query/{suite}");
        let cases = parse_golden_queries(&format!("{pkg_dir}/queries.txt"));

        let mut host = AnalysisHost::new();
        let snap = host.snapshot();

        for case in cases {
            if case.exit_code == 2 {
                // CLI flag-parsing usage errors belong to the CLI binary, not nox-ide
                continue;
            }
            let parts: Vec<&str> = case.cmd.split_whitespace().collect();
            let mut idx = 0;
            let mut dir_override: Option<String> = None;
            let mut json = false;
            while idx < parts.len() {
                if parts[idx] == "--package" && idx + 1 < parts.len() {
                    let arg = parts[idx + 1];
                    dir_override = Some(if std::path::Path::new(arg).is_absolute() {
                        arg.to_owned()
                    } else {
                        format!("{pkg_dir}/{arg}")
                    });
                    idx += 2;
                } else if parts[idx] == "--json" {
                    json = true;
                    idx += 1;
                } else {
                    break;
                }
            }
            assert_eq!(
                parts.len() - idx,
                2,
                "unexpected command shape `{}` in {suite}",
                case.cmd
            );
            let command = parts[idx];
            let operand = parts[idx + 1];
            let load_dir = if suite == "std_modules" && dir_override.is_none() {
                None
            } else {
                Some(dir_override.as_deref().unwrap_or(pkg_dir.as_str()))
            };

            let result =
                nox_ide::run_query(&snap, load_dir, json, command, operand).expect("not cancelled");
            match (result, case.exit_code) {
                (Ok(out), 0) => assert_eq!(out, case.want, "{suite}: `{}`", case.cmd),
                (Err(err), 1) => {
                    let (stdout, stderr) = err.format_failure(json);
                    if dir_override.is_some() {
                        // Missing-path stat errors include OS-specific path formatting
                        let combined = if case.expect_stderr { stderr } else { stdout };
                        assert!(
                            !combined.is_empty(),
                            "{suite}: `{}` should emit failure",
                            case.cmd
                        );
                    } else if case.expect_stderr {
                        assert_eq!(stderr, case.want, "{suite} stderr: `{}`", case.cmd);
                    } else {
                        assert_eq!(stdout, case.want, "{suite} stdout: `{}`", case.cmd);
                    }
                }
                (other, code) => panic!(
                    "{suite}: unexpected {other:?} for `{}` (want exit {code})",
                    case.cmd
                ),
            }
        }
    }

    #[test]
    fn all_query_golden_suites_match_upstream() {
        let suites = [
            "async_generators",
            "basic",
            "check_error",
            "doc_comments",
            "dynamic_traits",
            "for_await",
            "from_marker",
            "hovers",
            "hovers_error",
            "hovers_names",
            "hovers_shared_write",
            "named_args",
            "recursion",
            "refinement_types",
            "simd_vectors",
            "std_modules",
            "tagged_templates",
            "typeof_names",
            "uses_lists",
        ];
        for suite in suites {
            run_query_suite(suite);
        }
    }

    fn run_lsp_session_requests(session_name: &str) {
        let narra_src = uri::clean_windows_path(&std::env::var("NARRA_SRC").expect("NARRA_SRC"));
        let pkg_dir = format!("{narra_src}/testdata/lsp/{session_name}");
        let session = std::fs::read_to_string(format!("{pkg_dir}/session.txt")).expect("session");
        let expected =
            std::fs::read_to_string(format!("{pkg_dir}/expected.txt")).expect("expected");
        let requests: Vec<Value> = session
            .lines()
            .filter(|line| line.starts_with('{'))
            .map(|line| serde_json::from_str::<Value>(line).expect("req json"))
            .collect();
        let responses: Vec<Value> = expected
            .lines()
            .filter(|line| line.starts_with('{'))
            .map(|line| serde_json::from_str::<Value>(line).expect("resp json"))
            .collect();

        let mut host = AnalysisHost::new();
        let root_uri = uri::path_to_uri(&pkg_dir);
        let mut encoding = PositionEncoding::Utf16;

        for req in requests {
            let method = req["method"].as_str().unwrap_or("");
            if method == "initialize" {
                if let Some(encodings) =
                    req["params"]["capabilities"]["general"]["positionEncodings"].as_array()
                    && encodings.iter().any(|v| v.as_str() == Some("utf-8"))
                {
                    encoding = PositionEncoding::Utf8;
                }
                continue;
            }
            if method == "textDocument/didOpen" {
                let td = &req["params"]["textDocument"];
                let uri = td["uri"]
                    .as_str()
                    .expect("uri")
                    .replace("file://$ROOT", &root_uri);
                let version = i32::try_from(td["version"].as_i64().unwrap_or(1)).unwrap_or(1);
                let text = td["text"].as_str().expect("text");
                host.open_document(uri, version, text);
                continue;
            }
            if method == "textDocument/didChange" {
                let td = &req["params"]["textDocument"];
                let uri = td["uri"]
                    .as_str()
                    .expect("uri")
                    .replace("file://$ROOT", &root_uri);
                let version = i32::try_from(td["version"].as_i64().unwrap_or(1)).unwrap_or(1);
                let text = req["params"]["contentChanges"][0]["text"]
                    .as_str()
                    .expect("text");
                host.change_document(&uri, version, text);
                continue;
            }
            if method == "textDocument/didClose" {
                let uri = req["params"]["textDocument"]["uri"]
                    .as_str()
                    .expect("uri")
                    .replace("file://$ROOT", &root_uri);
                host.close_document(&uri);
                continue;
            }

            let Some(id) = req.get("id").and_then(Value::as_i64) else {
                continue;
            };
            let want_resp = responses
                .iter()
                .find(|r| r.get("id").and_then(Value::as_i64) == Some(id))
                .expect("expected resp");
            let snap = host.snapshot();

            match method {
                "textDocument/documentSymbol" => {
                    let uri = req["params"]["textDocument"]["uri"]
                        .as_str()
                        .expect("uri")
                        .replace("file://$ROOT", &root_uri);
                    let got = nox_ide::document_symbols(&snap, &uri, encoding).expect("ok");
                    let got_val = serde_json::to_value(got).expect("json");
                    assert_eq!(
                        got_val, want_resp["result"],
                        "{session_name} documentSymbol id={id}"
                    );
                }
                "textDocument/definition" => {
                    let (uri, pos) = req_uri_and_pos(&req, &root_uri);
                    let got = nox_ide::definition(&snap, &uri, pos, encoding).expect("ok");
                    let want_str = want_resp["result"]
                        .to_string()
                        .replace("file://$ROOT", &root_uri);
                    let want_val: Value = serde_json::from_str(&want_str).expect("want json");
                    let got_val = serde_json::to_value(got).expect("json");
                    assert_eq!(got_val, want_val, "{session_name} definition id={id}");
                }
                "textDocument/references" => {
                    let (uri, pos) = req_uri_and_pos(&req, &root_uri);
                    let include_decl = req["params"]["context"]["includeDeclaration"]
                        .as_bool()
                        .unwrap_or(false);
                    let got =
                        nox_ide::references(&snap, &uri, pos, include_decl, encoding).expect("ok");
                    let want_str = want_resp["result"]
                        .to_string()
                        .replace("file://$ROOT", &root_uri);
                    let want_val: Value = serde_json::from_str(&want_str).expect("want json");
                    let got_val = serde_json::to_value(got).expect("json");
                    assert_eq!(got_val, want_val, "{session_name} references id={id}");
                }
                "textDocument/hover" => {
                    let (uri, pos) = req_uri_and_pos(&req, &root_uri);
                    let got = nox_ide::hover(&snap, &uri, pos, encoding).expect("ok");
                    let got_val = serde_json::to_value(got).expect("json");
                    assert_eq!(got_val, want_resp["result"], "{session_name} hover id={id}");
                }
                _ => {}
            }
        }
    }

    fn req_uri_and_pos(req: &Value, root_uri: &str) -> (String, Position) {
        let uri = req["params"]["textDocument"]["uri"]
            .as_str()
            .expect("uri")
            .replace("file://$ROOT", root_uri);
        let pos = Position::new(
            u32::try_from(req["params"]["position"]["line"].as_u64().expect("line")).expect("u32"),
            u32::try_from(
                req["params"]["position"]["character"]
                    .as_u64()
                    .expect("char"),
            )
            .expect("u32"),
        );
        (uri, pos)
    }

    #[test]
    fn all_m4_lsp_navigation_and_hover_sessions_match_upstream() {
        let sessions = [
            "nav_symbols",
            "nav_definition",
            "nav_references",
            "nav_hover",
            "nav_stale",
            "hover_names",
            "hover_errors",
            "hover_shadow",
        ];
        for session in sessions {
            run_lsp_session_requests(session);
        }
    }
}
