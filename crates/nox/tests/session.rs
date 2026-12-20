//! Replay `$NARRA_SRC/testdata/lsp/*/session.txt` against `nox --serial`
//!
//! Allowed differences normalized before comparing with `expected.txt`:
//! - `initialize` `result.serverInfo`: `nox` (optional `version`) vs upstream `narrac`
//! - `initialize` `result.capabilities.textDocumentSync`: incremental (`change: 2`, optional `save`) vs upstream full (`change: 1`)
//! - `initialize` `result.capabilities`: permits `foldingRangeProvider`, `selectionRangeProvider`, `semanticTokensProvider`, `completionProvider`, `signatureHelpProvider`, `inlayHintProvider`, `codeActionProvider`, `renameProvider`, and `documentRangeFormattingProvider`
//! - `textDocument/publishDiagnostics` `params.version`: optional document version emitted by `nox`

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::{env, fs};

use serde_json::{Map, Value};

fn load_known_failures() -> BTreeSet<String> {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let path = manifest_dir.join("tests").join("known-failures.txt");
    let text = fs::read_to_string(&path)
        .unwrap_or_else(|err| panic!("failed to read {}: {err}", path.display()));
    text.lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .map(str::to_owned)
        .collect()
}

struct TempDir(PathBuf);

impl TempDir {
    fn new(name: &str) -> Self {
        let dir = env::temp_dir().join(format!("nox_session_cache_{name}_{}", std::process::id()));
        drop(fs::remove_dir_all(&dir));
        fs::create_dir_all(&dir).expect("create temp cache dir");
        Self(dir)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        drop(fs::remove_dir_all(&self.0));
    }
}

fn run_case(name: &str, case_dir: &Path) -> Result<(), String> {
    let session_path = case_dir.join("session.txt");
    let expected_path = case_dir.join("expected.txt");
    let session = fs::read_to_string(&session_path)
        .map_err(|err| format!("cannot read {}: {err}", session_path.display()))?;
    let expected = fs::read_to_string(&expected_path)
        .map_err(|err| format!("cannot read {}: {err}", expected_path.display()))?;

    let root_path = nox_db::uri::clean_windows_path(&case_dir.to_string_lossy());
    let root_uri = nox_db::uri::path_to_uri(&root_path);
    let input = build_input(&session, &root_uri, &root_path);

    let cache_dir = TempDir::new(name);
    let bin = env!("CARGO_BIN_EXE_nox");
    let mut cmd = Command::new(bin);
    cmd.arg("--serial")
        .env("XDG_CACHE_HOME", &cache_dir.0)
        .env("LOCALAPPDATA", &cache_dir.0)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if name.starts_with("incremental_") || name.starts_with("workspace_incremental") {
        cmd.arg("--trace");
    }

    let mut child = cmd
        .spawn()
        .map_err(|err| format!("failed to spawn {bin}: {err}"))?;
    if let Some(mut stdin) = child.stdin.take() {
        use std::io::Write;

        stdin
            .write_all(input.as_bytes())
            .map_err(|err| format!("failed to write stdin: {err}"))?;
    }
    let output = child
        .wait_with_output()
        .map_err(|err| format!("failed to wait for server: {err}"))?;

    let stdout =
        String::from_utf8(output.stdout).map_err(|err| format!("non-utf8 server stdout: {err}"))?;
    let stderr = String::from_utf8_lossy(&output.stderr);
    let exit_code = output.status.code().unwrap_or(1);

    let bodies = split_frames(&stdout)?;
    let mut actual = String::new();
    for body in bodies {
        let normalized = normalize_message(&body, &root_uri, &root_path)?;
        actual.push_str(&normalized);
        actual.push('\n');
    }
    if exit_code != 0 {
        use std::fmt::Write as _;

        let _ = writeln!(actual, "# exit {exit_code}");
    }
    if !stderr.is_empty() {
        actual.push_str("# stderr\n");
        actual.push_str(
            &stderr
                .replace(&root_uri, "file://$ROOT")
                .replace(&root_path, "$ROOT"),
        );
    }

    if actual == expected {
        Ok(())
    } else {
        Err(describe_diff(&expected, &actual))
    }
}

fn build_input(session: &str, root_uri: &str, root_path: &str) -> String {
    let mut out = String::new();
    let mut headers = String::new();
    for raw_line in session.split('\n') {
        let line = raw_line.trim_end_matches('\r');
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if let Some(header) = line.strip_prefix("> ") {
            headers.push_str(header);
            headers.push_str("\r\n");
        } else if line == "!nolength" {
            out.push_str(&headers);
            out.push_str("X-Test: no length\r\n\r\n");
            headers.clear();
        } else {
            use std::fmt::Write as _;

            let body = line
                .replace("file://$ROOT", root_uri)
                .replace("$ROOT", root_path);
            out.push_str(&headers);
            let _ = write!(out, "Content-Length: {}\r\n\r\n{body}", body.len());
            headers.clear();
        }
    }
    out
}

fn split_frames(output: &str) -> Result<Vec<String>, String> {
    let mut bodies = Vec::new();
    let mut pos = 0_usize;
    let prefix = "Content-Length: ";
    while pos < output.len() {
        let rest = &output[pos..];
        if !rest.starts_with(prefix) {
            return Err(format!(
                "output at byte {pos} is not a Content-Length header"
            ));
        }
        let Some(sep) = rest.find("\r\n\r\n") else {
            return Err(format!("no blank line after header at byte {pos}"));
        };
        let count_str = &rest[prefix.len()..sep];
        let count = count_str
            .parse::<usize>()
            .map_err(|_| format!("invalid Content-Length at byte {pos}"))?;
        let start = sep + 4;
        if start + count > rest.len() {
            return Err(format!(
                "message at byte {pos} is shorter than Content-Length {count}"
            ));
        }
        bodies.push(rest[start..start + count].to_owned());
        pos += start + count;
    }
    Ok(bodies)
}

fn normalize_message(body: &str, root_uri: &str, root_path: &str) -> Result<String, String> {
    let replaced = body
        .replace(root_uri, "file://$ROOT")
        .replace(root_path, "$ROOT");
    let mut val: Value = serde_json::from_str(&replaced)
        .map_err(|err| format!("server emitted invalid json: {err}\nbody: {replaced}"))?;

    if let Some(obj) = val.as_object_mut() {
        if let Some(result) = obj.get_mut("result").and_then(Value::as_object_mut)
            && result.contains_key("capabilities")
            && result.contains_key("serverInfo")
        {
            normalize_initialize_result(result)?;
        }
        if obj.get("method").and_then(Value::as_str) == Some("textDocument/publishDiagnostics")
            && let Some(params) = obj.get_mut("params").and_then(Value::as_object_mut)
        {
            params.remove("version");
        }
    }

    serde_json::to_string(&val).map_err(|err| format!("serialize normalized json: {err}"))
}

fn normalize_initialize_result(result: &mut Map<String, Value>) -> Result<(), String> {
    let server_info = result
        .get("serverInfo")
        .and_then(Value::as_object)
        .ok_or("serverInfo is not an object")?;
    let server_name = server_info.get("name").and_then(Value::as_str);
    if server_name != Some("nox") {
        return Err(format!("unexpected serverInfo.name: {server_name:?}"));
    }
    let mut norm_info = Map::new();
    norm_info.insert("name".to_owned(), Value::String("narrac".to_owned()));
    result.insert("serverInfo".to_owned(), Value::Object(norm_info));

    let caps = result
        .get_mut("capabilities")
        .and_then(Value::as_object_mut)
        .ok_or("capabilities is not an object")?;
    let sync = caps
        .get("textDocumentSync")
        .and_then(Value::as_object)
        .ok_or("capabilities.textDocumentSync is missing")?;
    if sync.get("openClose").and_then(Value::as_bool) != Some(true) {
        return Err("capabilities.textDocumentSync.openClose must be true".to_owned());
    }
    if sync.get("change").and_then(Value::as_i64) != Some(2) {
        return Err(format!(
            "capabilities.textDocumentSync.change must be 2, got {:?}",
            sync.get("change")
        ));
    }

    // Rebuild capabilities in upstream key order after validating our incremental sync
    let mut norm_sync = Map::new();
    norm_sync.insert("openClose".to_owned(), Value::Bool(true));
    norm_sync.insert("change".to_owned(), Value::from(1));

    let mut norm_caps = Map::new();
    for key in [
        "positionEncoding",
        "textDocumentSync",
        "documentFormattingProvider",
        "hoverProvider",
        "definitionProvider",
        "referencesProvider",
        "documentSymbolProvider",
    ] {
        if key == "textDocumentSync" {
            norm_caps.insert(key.to_owned(), Value::Object(norm_sync.clone()));
        } else if let Some(val) = caps.get(key) {
            norm_caps.insert(key.to_owned(), val.clone());
        }
    }
    *caps = norm_caps;
    Ok(())
}

fn describe_diff(expected: &str, actual: &str) -> String {
    use std::fmt::Write as _;

    let exp_lines: Vec<&str> = expected.lines().collect();
    let act_lines: Vec<&str> = actual.lines().collect();
    let max = exp_lines.len().max(act_lines.len());
    let mut out = String::new();
    let mut diffs = 0_usize;
    for idx in 0..max {
        let e = exp_lines.get(idx).copied().unwrap_or("<EOF>");
        let a = act_lines.get(idx).copied().unwrap_or("<EOF>");
        if e != a {
            let _ = writeln!(out, "line {}:\n  want: {e}\n  got:  {a}", idx + 1);
            diffs += 1;
            if diffs >= 5 {
                break;
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lsp_sessions() {
        let narra_src = env::var("NARRA_SRC").expect("NARRA_SRC must be set for lsp golden tests");
        let lsp_dir = Path::new(&narra_src).join("testdata").join("lsp");
        assert!(
            lsp_dir.is_dir(),
            "missing lsp testdata directory: {}",
            lsp_dir.display()
        );

        let mut cases: Vec<(String, PathBuf)> = fs::read_dir(&lsp_dir)
            .expect("read testdata/lsp")
            .filter_map(|entry| {
                let entry = entry.ok()?;
                let path = entry.path();
                path.is_dir().then(|| {
                    let name = entry.file_name().to_string_lossy().into_owned();
                    (name, path)
                })
            })
            .collect();
        cases.sort_by(|a, b| a.0.cmp(&b.0));
        assert!(
            !cases.is_empty(),
            "no test cases found in {}",
            lsp_dir.display()
        );

        let known_failures = load_known_failures();
        let case_names: BTreeSet<&str> = cases.iter().map(|(name, _)| name.as_str()).collect();
        for known in &known_failures {
            assert!(
                case_names.contains(known.as_str()),
                "known-failures.txt lists unknown case: {known}"
            );
        }

        let mut passed = 0_usize;
        let mut pending = 0_usize;
        let mut failures: Vec<String> = Vec::new();
        let mut xpasses: Vec<String> = Vec::new();

        for (name, path) in &cases {
            let result = run_case(name, path);
            let is_known = known_failures.contains(name);
            match (result, is_known) {
                (Ok(()), false) => passed += 1,
                (Err(_), true) => pending += 1,
                (Ok(()), true) => xpasses.push(name.clone()),
                (Err(diff), false) => failures.push(format!("=== {name} ===\n{diff}")),
            }
        }

        let total = cases.len();
        println!("lsp: {passed}/{total} passed ({pending} pending in known-failures.txt)");

        assert!(
            xpasses.is_empty(),
            "cases in known-failures.txt now pass (remove them): {xpasses:?}"
        );
        if !failures.is_empty() {
            let shown: Vec<&str> = failures.iter().take(5).map(String::as_str).collect();
            panic!(
                "{} unexpected lsp session failures:\n{}",
                failures.len(),
                shown.join("\n")
            );
        }
    }
}
