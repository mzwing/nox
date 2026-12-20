//! Integration tests for `nox` async loop, flycheck, formatting, incremental sync, config, and cancellation

use std::fs;
use std::io::BufReader;
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::time::{SystemTime, UNIX_EPOCH};

use serde_json::{Value, json};

struct LspClient {
    child: Child,
    stdin: Option<ChildStdin>,
    stdout: BufReader<ChildStdout>,
}

impl LspClient {
    fn spawn(extra_args: &[&str]) -> Self {
        let bin = env!("CARGO_BIN_EXE_nox");
        let mut child = Command::new(bin)
            .args(extra_args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn nox");
        let stdin = child.stdin.take();
        let stdout = BufReader::new(child.stdout.take().expect("stdout"));
        Self {
            child,
            stdin,
            stdout,
        }
    }

    fn send(&mut self, msg: &Value) {
        use std::io::Write;

        let body = serde_json::to_string(msg).expect("serialize message");
        let frame = format!("Content-Length: {}\r\n\r\n{body}", body.len());
        let stdin = self.stdin.as_mut().expect("stdin open");
        stdin.write_all(frame.as_bytes()).expect("write frame");
        stdin.flush().expect("flush stdin");
    }

    fn recv(&mut self) -> Value {
        use std::io::{BufRead, Read};

        let mut length: Option<usize> = None;
        let mut line = String::new();
        loop {
            line.clear();
            let n = self.stdout.read_line(&mut line).expect("read header");
            assert!(n > 0, "unexpected EOF while reading LSP header");
            let trimmed = line.trim();
            if trimmed.is_empty() {
                break;
            }
            if let Some((name, val)) = trimmed.split_once(':')
                && name.trim().eq_ignore_ascii_case("content-length")
            {
                length = Some(val.trim().parse().expect("valid Content-Length"));
            }
        }
        let len = length.expect("missing Content-Length header");
        let mut buf = vec![0_u8; len];
        self.stdout.read_exact(&mut buf).expect("read body");
        serde_json::from_slice(&buf).expect("parse json body")
    }

    fn shutdown_and_exit(mut self) -> i32 {
        self.send(&json!({"jsonrpc":"2.0","id":999,"method":"shutdown"}));
        loop {
            let msg = self.recv();
            if msg.get("id").and_then(Value::as_i64) == Some(999) {
                assert_eq!(msg.get("result"), Some(&Value::Null), "shutdown result");
                break;
            }
        }
        self.send(&json!({"jsonrpc":"2.0","method":"exit"}));
        drop(self.stdin.take());
        let status = self.child.wait().expect("wait child");
        status.code().unwrap_or(1)
    }
}

impl Drop for LspClient {
    fn drop(&mut self) {
        drop(self.stdin.take());
        drop(self.child.kill());
        drop(self.child.wait());
    }
}

struct TempDir(PathBuf);

impl TempDir {
    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        drop(fs::remove_dir_all(&self.0));
    }
}

fn temp_dir(name: &str) -> TempDir {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let dir = std::env::temp_dir().join(format!("nox_test_{name}_{}_{nanos}", std::process::id()));
    fs::create_dir_all(&dir).expect("create temp dir");
    TempDir(dir)
}

fn path_to_uri(path: &Path) -> String {
    nox_db::uri::path_to_uri(&path.to_string_lossy())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn incremental_sync_and_validation_over_stdio() {
        let tmp = temp_dir("cross_platform");
        let file = tmp.path().join("main.nra");
        let uri = path_to_uri(&file);

        let mut client = LspClient::spawn(&[]);
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "capabilities": { "general": { "positionEncodings": ["utf-8"] } },
                "initializationOptions": { "checkOnSave": false, "nativeDiagnostics": false }
            }
        }));
        let init = client.recv();
        assert_eq!(
            init["result"]["capabilities"]["positionEncoding"], "utf-8",
            "utf-8 negotiated"
        );
        assert_eq!(
            init["result"]["capabilities"]["textDocumentSync"]["change"], 2,
            "incremental sync"
        );
        client.send(&json!({"jsonrpc":"2.0","method":"initialized","params":{}}));

        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": uri,
                    "languageId": "narra",
                    "version": 1,
                    "text": "function f() {}\n"
                }
            }
        }));
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": uri, "version": 2 },
                "contentChanges": [{
                    "range": {
                        "start": { "line": 0, "character": 9 },
                        "end": { "line": 0, "character": 10 }
                    },
                    "text": "main"
                }]
            }
        }));
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/hover",
            "params": { "textDocument": { "uri": uri } }
        }));
        let missing_pos = client.recv();
        assert_eq!(
            missing_pos["error"]["code"], -32602,
            "missing position error"
        );

        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "textDocument/documentSymbol",
            "params": { "textDocument": { "uri": uri } }
        }));
        let sym = client.recv();
        assert_eq!(sym["id"], 3, "documentSymbol response id");
        assert_eq!(
            sym["result"][0]["name"], "main",
            "incremental edit updated symbol name"
        );

        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "textDocument/foldingRange",
            "params": { "textDocument": { "uri": uri } }
        }));
        let fold = client.recv();
        assert_eq!(fold["id"], 4, "foldingRange response id");
        assert!(fold["result"].is_array(), "foldingRange returns array");

        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 5,
            "method": "textDocument/selectionRange",
            "params": {
                "textDocument": { "uri": uri },
                "positions": [{ "line": 0, "character": 10 }]
            }
        }));
        let sel = client.recv();
        assert_eq!(sel["id"], 5, "selectionRange response id");
        assert_eq!(
            sel["result"].as_array().map(Vec::len),
            Some(1),
            "selectionRange returns one chain per position"
        );

        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 6,
            "method": "textDocument/semanticTokens/full",
            "params": { "textDocument": { "uri": uri } }
        }));
        let tokens = client.recv();
        assert_eq!(tokens["id"], 6, "semanticTokens response id");
        assert!(
            tokens["result"]["data"].is_array(),
            "semanticTokens returns data array"
        );

        assert_eq!(client.shutdown_and_exit(), 0, "clean exit code");
    }

    #[test]
    fn definition_and_references_resolve_declarations_over_stdio() {
        let tmp = temp_dir("nav_m3");
        let dir = tmp.path();
        let src = dir.join("src");
        fs::create_dir_all(&src).expect("create src");
        fs::write(
            dir.join("narra.toml"),
            "[package]\nname = \"app\"\n\n[[binary]]\nname = \"app\"\nentry = \"main.run\"\n",
        )
        .expect("write manifest");
        let helper = src.join("helper.nra");
        let helper_code = "export function add(a: int, b: int): int {\n  return a + b\n}\n";
        fs::write(&helper, helper_code).expect("write helper");
        let main = src.join("main.nra");
        let main_code = "import { add } from \"app/helper\"\nexport function run(arguments: Array<string>): int {\n  return add(1, 2)\n}\n";
        fs::write(&main, main_code).expect("write main");

        let main_uri = path_to_uri(&main);
        let helper_uri = path_to_uri(&helper);

        let mut client = LspClient::spawn(&[]);
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "capabilities": {},
                "initializationOptions": { "nativeDiagnostics": false }
            }
        }));
        drop(client.recv());
        client.send(&json!({"jsonrpc":"2.0","method":"initialized","params":{}}));

        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": main_uri,
                    "languageId": "narra",
                    "version": 1,
                    "text": main_code
                }
            }
        }));

        // Definition from `add` in import line jumps to helper.nra
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/definition",
            "params": {
                "textDocument": { "uri": main_uri },
                "position": { "line": 0, "character": 10 }
            }
        }));
        let def = client.recv();
        assert_eq!(def["id"], 2, "definition response id");
        assert_eq!(
            def["result"]["uri"], helper_uri,
            "definition jumps to helper"
        );
        assert_eq!(def["result"]["range"]["start"]["line"], 0);

        // References with includeDeclaration from helper.nra lists the declaration
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "textDocument/references",
            "params": {
                "textDocument": { "uri": helper_uri },
                "position": { "line": 0, "character": 17 },
                "context": { "includeDeclaration": true }
            }
        }));
        let refs = client.recv();
        assert_eq!(refs["id"], 3, "references response id");
        let list = refs["result"].as_array().expect("references array");
        assert!(!list.is_empty(), "references includes declaration");
        assert_eq!(list[0]["uri"], helper_uri);

        assert_eq!(client.shutdown_and_exit(), 0, "clean exit code");
    }

    #[cfg(unix)]
    #[test]
    fn did_save_flycheck_publishes_and_clears_diagnostics() {
        let tmp = temp_dir("flycheck_save");
        let dir = tmp.path();
        let src = dir.join("src");
        fs::create_dir_all(&src).expect("create src");
        fs::write(
            dir.join("narra.toml"),
            "[package]\nname = \"app\"\n\n[[binary]]\nname = \"app\"\nentry = \"main.run\"\n",
        )
        .expect("write manifest");
        let main = src.join("main.nra");
        let bad_code =
            "export function run(arguments: Array<string>): int {\n  return \"bad\"\n}\n";
        fs::write(&main, bad_code).expect("write broken main");
        let uri = path_to_uri(&main);

        let mut client = LspClient::spawn(&[]);
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "capabilities": {},
                "initializationOptions": { "nativeDiagnostics": false }
            }
        }));
        let init = client.recv();
        assert_eq!(init["result"]["serverInfo"]["name"], "nox");
        assert_eq!(
            init["result"]["capabilities"]["textDocumentSync"]["change"],
            2
        );
        client.send(&json!({"jsonrpc":"2.0","method":"initialized","params":{}}));

        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": uri,
                    "languageId": "narra",
                    "version": 1,
                    "text": bad_code
                }
            }
        }));
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didSave",
            "params": { "textDocument": { "uri": uri } }
        }));

        let diag1 = client.recv();
        assert_eq!(diag1["method"], "textDocument/publishDiagnostics");
        assert_eq!(diag1["params"]["uri"], uri);
        assert_eq!(diag1["params"]["version"], 1);
        let list1 = diag1["params"]["diagnostics"]
            .as_array()
            .expect("diagnostics array");
        assert_eq!(list1.len(), 1);
        assert_eq!(list1[0]["code"], "E0119");
        assert_eq!(list1[0]["source"], "narrac");
        assert_eq!(list1[0]["range"]["start"]["line"], 1);
        assert_eq!(list1[0]["range"]["start"]["character"], 9);

        let good_code = "export function run(arguments: Array<string>): int {\n  return 0\n}\n";
        fs::write(&main, good_code).expect("write fixed main");
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": uri, "version": 2 },
                "contentChanges": [{ "text": good_code }]
            }
        }));
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didSave",
            "params": { "textDocument": { "uri": uri } }
        }));

        let diag2 = client.recv();
        assert_eq!(diag2["method"], "textDocument/publishDiagnostics");
        assert_eq!(diag2["params"]["uri"], uri);
        assert_eq!(diag2["params"]["version"], 2);
        assert_eq!(diag2["params"]["diagnostics"], json!([]));

        assert_eq!(client.shutdown_and_exit(), 0);
    }

    #[cfg(unix)]
    #[test]
    fn formatting_and_incremental_sync_respect_config_and_encodings() {
        let tmp = temp_dir("fmt_inc");
        let dir = tmp.path();
        let src = dir.join("src");
        fs::create_dir_all(&src).expect("create src");
        fs::write(
            dir.join("narra.toml"),
            "[package]\nname = \"app\"\n\n[[binary]]\nname = \"app\"\nentry = \"main.run\"\n\n[fmt]\nprintWidth = 60\n",
        )
        .expect("write manifest");
        let main = src.join("main.nra");
        let uri = path_to_uri(&main);
        let missing_uri = path_to_uri(&src.join("missing.nra"));

        for (encoding_offer, expected_end_char) in [("utf-8", 10), ("utf-16", 7)] {
            let mut client = LspClient::spawn(&[]);
            client.send(&json!({
                "jsonrpc": "2.0",
                "id": 1,
                "method": "initialize",
                "params": {
                    "capabilities": {
                        "general": { "positionEncodings": [encoding_offer] }
                    },
                    "initializationOptions": { "nativeDiagnostics": false }
                }
            }));
            let init = client.recv();
            assert_eq!(
                init["result"]["capabilities"]["positionEncoding"],
                encoding_offer
            );
            client.send(&json!({"jsonrpc":"2.0","method":"initialized","params":{}}));

            let initial = "export function run(arguments:Array<string>):int{\nreturn 0\n}\n// é😀 ";
            client.send(&json!({
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": {
                        "uri": uri,
                        "languageId": "narra",
                        "version": 1,
                        "text": initial
                    }
                }
            }));

            // Incremental edit: insert spaces before `0` -> `return   0`
            client.send(&json!({
                "jsonrpc": "2.0",
                "method": "textDocument/didChange",
                "params": {
                    "textDocument": { "uri": uri, "version": 2 },
                    "contentChanges": [{
                        "range": {
                            "start": { "line": 1, "character": 7 },
                            "end": { "line": 1, "character": 7 }
                        },
                        "text": "   "
                    }]
                }
            }));

            client.send(&json!({
                "jsonrpc": "2.0",
                "id": 2,
                "method": "textDocument/formatting",
                "params": {
                    "textDocument": { "uri": uri },
                    "options": { "tabSize": 2, "insertSpaces": true }
                }
            }));
            let fmt1 = client.recv();
            assert_eq!(fmt1["id"], 2);
            let edits = fmt1["result"].as_array().expect("formatting edits");
            assert_eq!(edits.len(), 2, "unchanged closing brace is omitted: {fmt1}");
            assert_eq!(
                edits[0]["range"],
                json!({
                    "start": { "line": 0, "character": 0 },
                    "end": { "line": 2, "character": 0 }
                })
            );
            assert_eq!(
                edits[0]["newText"],
                "export function run(arguments: Array<string>): int {\n  return 0\n"
            );
            assert_eq!(
                edits[1]["range"]["start"],
                json!({ "line": 3, "character": 0 })
            );
            assert_eq!(edits[1]["range"]["end"]["line"], 3);
            assert_eq!(edits[1]["range"]["end"]["character"], expected_end_char);
            assert_eq!(edits[1]["newText"], "// é😀\n");

            // Apply minimal line-diff edits sequentially in reverse line order
            client.send(&json!({
                "jsonrpc": "2.0",
                "method": "textDocument/didChange",
                "params": {
                    "textDocument": { "uri": uri, "version": 3 },
                    "contentChanges": [
                        {
                            "range": edits[1]["range"],
                            "text": edits[1]["newText"]
                        },
                        {
                            "range": edits[0]["range"],
                            "text": edits[0]["newText"]
                        }
                    ]
                }
            }));
            client.send(&json!({
                "jsonrpc": "2.0",
                "id": 3,
                "method": "textDocument/formatting",
                "params": {
                    "textDocument": { "uri": uri },
                    "options": { "tabSize": 2, "insertSpaces": true }
                }
            }));
            let fmt2 = client.recv();
            assert_eq!(fmt2["result"], json!([]));

            // Syntax error -> null
            client.send(&json!({
                "jsonrpc": "2.0",
                "method": "textDocument/didChange",
                "params": {
                    "textDocument": { "uri": uri, "version": 4 },
                    "contentChanges": [{ "text": "export function run( {\n" }]
                }
            }));
            client.send(&json!({
                "jsonrpc": "2.0",
                "id": 4,
                "method": "textDocument/formatting",
                "params": {
                    "textDocument": { "uri": uri },
                    "options": { "tabSize": 2, "insertSpaces": true }
                }
            }));
            let fmt3 = client.recv();
            assert_eq!(fmt3["result"], Value::Null);

            // Missing file -> -32602
            client.send(&json!({
                "jsonrpc": "2.0",
                "id": 5,
                "method": "textDocument/formatting",
                "params": { "textDocument": { "uri": missing_uri } }
            }));
            let fmt4 = client.recv();
            assert_eq!(fmt4["error"]["code"], -32602);
            assert!(
                fmt4["error"]["message"]
                    .as_str()
                    .is_some_and(|m| m.ends_with("missing.nra: No such file or directory")),
                "unexpected missing file error: {fmt4}"
            );

            assert_eq!(client.shutdown_and_exit(), 0);
        }
    }

    #[cfg(unix)]
    #[test]
    fn config_toggles_check_on_save_over_stdio() {
        use std::os::unix::fs::PermissionsExt;

        let tmp = temp_dir("config_toggle");
        let dir = tmp.path();
        let script = dir.join("fake-narrac");
        let marker = dir.join("invoked");
        fs::write(
            &script,
            format!("#!/bin/sh\ntouch \"{}\"\n", marker.display()),
        )
        .expect("write script");
        let mut perms = fs::metadata(&script).expect("meta").permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&script, perms).expect("chmod");

        let file = dir.join("lone.nra");
        fs::write(&file, "export function f(): int { return 0 }\n").expect("write file");
        let uri = path_to_uri(&file);

        let mut client = LspClient::spawn(&[]);
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "capabilities": {},
                "initializationOptions": {
                    "checkOnSave": false,
                    "nativeDiagnostics": false,
                    "narracPath": script.to_string_lossy()
                }
            }
        }));
        drop(client.recv());
        client.send(&json!({"jsonrpc":"2.0","method":"initialized","params":{}}));

        // checkOnSave = false -> didSave must not run fake-narrac
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": uri,
                    "languageId": "narra",
                    "version": 1,
                    "text": "export function f(): int { return 0 }\n"
                }
            }
        }));
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didSave",
            "params": { "textDocument": { "uri": uri } }
        }));
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/documentSymbol",
            "params": { "textDocument": { "uri": uri } }
        }));
        let sym = client.recv();
        assert_eq!(sym["id"], 2);
        assert!(
            !marker.exists(),
            "checkOnSave=false should not spawn narrac"
        );

        // Re-enable via didChangeConfiguration -> didSave runs fake-narrac and publishes []
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "workspace/didChangeConfiguration",
            "params": { "settings": { "checkOnSave": true } }
        }));
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didSave",
            "params": { "textDocument": { "uri": uri } }
        }));
        let diag = client.recv();
        assert_eq!(diag["method"], "textDocument/publishDiagnostics");
        assert_eq!(diag["params"]["diagnostics"], json!([]));
        assert!(marker.exists(), "checkOnSave=true should spawn narrac");

        assert_eq!(client.shutdown_and_exit(), 0);
    }

    #[cfg(unix)]
    #[test]
    fn flycheck_edit_during_run_omits_stale_version_and_did_close_clears() {
        use std::os::unix::fs::PermissionsExt;

        let tmp = temp_dir("stale_flycheck");
        let dir = tmp.path();
        let file = dir.join("main.nra");
        let disk_code =
            "export function run(arguments: Array<string>): int {\n  return \"bad\"\n}\n";
        fs::write(&file, disk_code).expect("write disk file");

        let script = dir.join("delayed-check");
        let gate = dir.join("proceed");
        let started = dir.join("started");
        fs::write(
            &script,
            format!(
                "#!/bin/sh\ntouch \"{}\"\nwhile [ ! -f \"{}\" ]; do sleep 0.02; done\nprintf '{{\"code\":\"E0119\",\"severity\":\"error\",\"message\":\"expected int, found string\",\"file\":\"{}\",\"range\":{{\"start\":[2,10],\"end\":[2,10]}},\"fixes\":[]}}\\n'\nexit 1\n",
                started.display(),
                gate.display(),
                file.display()
            ),
        )
        .expect("write delayed script");
        let mut perms = fs::metadata(&script).expect("meta").permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&script, perms).expect("chmod");

        let uri = path_to_uri(&file);
        let mut client = LspClient::spawn(&[]);
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "capabilities": { "workspace": { "configuration": true } },
                "initializationOptions": {
                    "nativeDiagnostics": false,
                    "narracPath": script.to_string_lossy()
                }
            }
        }));
        drop(client.recv());
        client.send(&json!({"jsonrpc":"2.0","method":"initialized","params":{}}));

        // Server requests workspace/configuration when client advertises support
        let cfg_req = client.recv();
        assert_eq!(cfg_req["method"], "workspace/configuration");
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": cfg_req["id"],
            "result": [{ "checkOnSave": true, "nativeDiagnostics": false }]
        }));

        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": uri,
                    "languageId": "narra",
                    "version": 1,
                    "text": disk_code
                }
            }
        }));
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didSave",
            "params": { "textDocument": { "uri": uri } }
        }));

        for _ in 0..500 {
            if started.exists() {
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(20));
        }
        assert!(started.exists(), "delayed flycheck should have started");

        // Edit the buffer to version 2 while flycheck is still checking version 1 on disk
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": uri, "version": 2 },
                "contentChanges": [{ "text": "export function run(arguments: Array<string>): int {\n  return 0\n}\n" }]
            }
        }));
        fs::write(&gate, "go").expect("release script");

        let diag = client.recv();
        assert_eq!(diag["method"], "textDocument/publishDiagnostics");
        assert_eq!(diag["params"]["uri"], uri);
        assert!(
            diag["params"].get("version").is_none(),
            "disk diagnostics must not be stamped with newer version 2: {diag}"
        );
        assert_eq!(diag["params"]["diagnostics"][0]["code"], "E0119");

        // Closing the document clears reported flycheck diagnostics
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didClose",
            "params": { "textDocument": { "uri": uri } }
        }));
        let cleared = client.recv();
        assert_eq!(cleared["method"], "textDocument/publishDiagnostics");
        assert_eq!(cleared["params"]["uri"], uri);
        assert_eq!(cleared["params"]["diagnostics"], json!([]));

        assert_eq!(client.shutdown_and_exit(), 0);
    }

    #[test]
    fn native_diagnostics_hover_and_debounce_over_stdio() {
        let tmp = temp_dir("native_m4");
        let dir = tmp.path();
        let src = dir.join("src");
        fs::create_dir_all(&src).expect("create src");
        fs::write(
            dir.join("narra.toml"),
            "[package]\nname = \"app\"\n\n[[binary]]\nname = \"app\"\nentry = \"main.run\"\n",
        )
        .expect("write manifest");
        let main = src.join("main.nra");
        let bad_code =
            "export function run(arguments: Array<string>): int {\n  return \"bad\"\n}\n";
        fs::write(&main, bad_code).expect("write broken main");
        let uri = path_to_uri(&main);

        let mut client = LspClient::spawn(&[]);
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "capabilities": {},
                "initializationOptions": { "checkOnSave": false }
            }
        }));
        let init = client.recv();
        assert_eq!(init["result"]["capabilities"]["hoverProvider"], true);
        client.send(&json!({"jsonrpc":"2.0","method":"initialized","params":{}}));

        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": uri,
                    "languageId": "narra",
                    "version": 1,
                    "text": bad_code
                }
            }
        }));
        let diag1 = client.recv();
        assert_eq!(diag1["method"], "textDocument/publishDiagnostics");
        assert_eq!(diag1["params"]["uri"], uri);
        assert_eq!(diag1["params"]["version"], 1);
        let list1 = diag1["params"]["diagnostics"]
            .as_array()
            .expect("diagnostics array");
        assert_eq!(list1.len(), 1);
        assert_eq!(list1[0]["code"], "E0119");

        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/hover",
            "params": {
                "textDocument": { "uri": uri },
                "position": { "line": 0, "character": 17 }
            }
        }));
        let hover = client.recv();
        assert_eq!(hover["id"], 2);
        assert_eq!(hover["result"]["contents"]["kind"], "markdown");
        assert!(
            hover["result"]["contents"]["value"]
                .as_str()
                .is_some_and(|v| v.contains("(Array<string>) => int")),
            "unexpected hover markdown: {hover}"
        );

        let good_code = "export function run(arguments: Array<string>): int {\n  return 0\n}\n";
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": uri, "version": 2 },
                "contentChanges": [{ "text": good_code }]
            }
        }));
        let diag2 = client.recv();
        assert_eq!(diag2["method"], "textDocument/publishDiagnostics");
        assert_eq!(diag2["params"]["uri"], uri);
        assert_eq!(diag2["params"]["version"], 2);
        assert_eq!(diag2["params"]["diagnostics"], json!([]));

        assert_eq!(client.shutdown_and_exit(), 0);
    }

    #[test]
    fn m6_ide_features_over_stdio() {
        let tmp = temp_dir("ide_m6");
        let dir = tmp.path();
        let src = dir.join("src");
        fs::create_dir_all(&src).expect("create src");
        fs::write(dir.join("narra.toml"), "[package]\nname = \"app\"\n").expect("write manifest");
        let main = src.join("main.nra");
        let code = "function add(left: int, right: int): int { return left + right }\n\nexport function run(_args: Array<string>): int {\n  const total = add(1, 2)\n  return total\n}\n";
        fs::write(&main, code).expect("write main");
        let uri = path_to_uri(&main);

        let mut client = LspClient::spawn(&[]);
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "capabilities": {},
                "initializationOptions": { "checkOnSave": false, "nativeDiagnostics": false }
            }
        }));
        let init = client.recv();
        let caps = &init["result"]["capabilities"];
        assert_eq!(caps["inlayHintProvider"], true);
        assert_eq!(caps["renameProvider"]["prepareProvider"], true);
        assert_eq!(
            caps["completionProvider"]["triggerCharacters"],
            json!([".", "\"", "/"])
        );
        assert_eq!(
            caps["signatureHelpProvider"]["triggerCharacters"],
            json!(["(", ","])
        );
        assert_eq!(
            caps["codeActionProvider"]["codeActionKinds"],
            json!([
                "quickfix",
                "source.fixAll",
                "source.fixAll.nox",
                "source.organizeImports",
                "source.organizeImports.nox"
            ])
        );
        client.send(&json!({"jsonrpc":"2.0","method":"initialized","params":{}}));

        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": uri,
                    "languageId": "narra",
                    "version": 1,
                    "text": code
                }
            }
        }));

        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/inlayHint",
            "params": {
                "textDocument": { "uri": uri },
                "range": {
                    "start": { "line": 0, "character": 0 },
                    "end": { "line": 10, "character": 0 }
                }
            }
        }));
        let hints = client.recv();
        assert_eq!(hints["id"], 2);
        let hint_labels: Vec<&str> = hints["result"]
            .as_array()
            .expect("inlayHint array")
            .iter()
            .filter_map(|h| h["label"].as_str())
            .collect();
        assert!(hint_labels.contains(&": int"), "hints: {hint_labels:?}");
        assert!(hint_labels.contains(&"left: "), "hints: {hint_labels:?}");

        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "textDocument/signatureHelp",
            "params": {
                "textDocument": { "uri": uri },
                "position": { "line": 3, "character": 23 }
            }
        }));
        let sig = client.recv();
        assert_eq!(sig["id"], 3);
        assert_eq!(sig["result"]["activeParameter"], 1);

        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "textDocument/prepareRename",
            "params": {
                "textDocument": { "uri": uri },
                "position": { "line": 3, "character": 9 }
            }
        }));
        let prep = client.recv();
        assert_eq!(prep["id"], 4);
        assert_eq!(prep["result"]["range"]["start"]["line"], 3);
        assert_eq!(prep["result"]["placeholder"], "total");

        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 5,
            "method": "textDocument/rename",
            "params": {
                "textDocument": { "uri": uri },
                "position": { "line": 3, "character": 9 },
                "newName": "function"
            }
        }));
        let bad_rename = client.recv();
        assert_eq!(bad_rename["id"], 5);
        assert_eq!(bad_rename["error"]["code"], -32602);

        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 6,
            "method": "textDocument/rename",
            "params": {
                "textDocument": { "uri": uri },
                "position": { "line": 3, "character": 9 },
                "newName": "sum"
            }
        }));
        let rename = client.recv();
        assert_eq!(rename["id"], 6);
        assert_eq!(
            rename["result"]["changes"][&uri].as_array().map(Vec::len),
            Some(2),
            "rename response: {rename}"
        );

        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": uri, "version": 2 },
                "contentChanges": [{
                    "range": {
                        "start": { "line": 4, "character": 9 },
                        "end": { "line": 4, "character": 14 }
                    },
                    "text": "tot"
                }]
            }
        }));
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 7,
            "method": "textDocument/completion",
            "params": {
                "textDocument": { "uri": uri },
                "position": { "line": 4, "character": 12 }
            }
        }));
        let comp = client.recv();
        assert_eq!(comp["id"], 7);
        assert!(
            comp["result"]
                .as_array()
                .is_some_and(|items| items.iter().any(|item| item["label"] == "total")),
            "completion response: {comp}"
        );

        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": uri, "version": 3 },
                "contentChanges": [{
                    "text": "export function run(_args: Array<string>): int {\n  const s = 'xy'\n  return 0\n}\n"
                }]
            }
        }));
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 8,
            "method": "textDocument/codeAction",
            "params": {
                "textDocument": { "uri": uri },
                "range": {
                    "start": { "line": 1, "character": 12 },
                    "end": { "line": 1, "character": 16 }
                },
                "context": { "only": ["refactor"] }
            }
        }));
        let filtered_actions = client.recv();
        assert_eq!(filtered_actions["id"], 8);
        assert_eq!(filtered_actions["result"], json!([]));

        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 9,
            "method": "textDocument/codeAction",
            "params": {
                "textDocument": { "uri": uri },
                "range": {
                    "start": { "line": 1, "character": 12 },
                    "end": { "line": 1, "character": 16 }
                },
                "context": { "only": ["quickfix"] }
            }
        }));
        let actions = client.recv();
        assert_eq!(actions["id"], 9);
        assert!(
            actions["result"]
                .as_array()
                .is_some_and(|list| list.iter().any(|a| a["title"] == "use double quotes")),
            "codeAction response: {actions}"
        );

        assert_eq!(client.shutdown_and_exit(), 0);
    }

    #[test]
    fn range_formatting_and_fmt_overrides_over_stdio() {
        let tmp = temp_dir("range_fmt_m7");
        let dir = tmp.path();
        let src = dir.join("src");
        fs::create_dir_all(&src).expect("create src");
        fs::write(dir.join("narra.toml"), "[package]\nname = \"app\"\n").expect("write manifest");
        fs::write(
            dir.join("narra-fmt.toml"),
            "ignores = [\"src/ignored.nra\"]\n",
        )
        .expect("write fmt config");

        let main = src.join("main.nra");
        let code = "import { z, a } from \"app/util\"\nimport { len } from \"std/string\"\n\nexport function first():int{return 1}\n\nexport function second():int{return 2}\n";
        fs::write(&main, code).expect("write main");
        let uri = path_to_uri(&main);
        let ignored_uri = path_to_uri(&src.join("ignored.nra"));
        fs::write(
            src.join("ignored.nra"),
            "export function skip():int{return 0}\n",
        )
        .expect("write ignored");

        let mut client = LspClient::spawn(&[]);
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "capabilities": {},
                "initializationOptions": {
                    "checkOnSave": false,
                    "nativeDiagnostics": false,
                    "fmt": { "preset": "mzwing" }
                }
            }
        }));
        let init = client.recv();
        assert_eq!(
            init["result"]["capabilities"]["documentRangeFormattingProvider"],
            true
        );
        client.send(&json!({"jsonrpc":"2.0","method":"initialized","params":{}}));

        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": uri,
                    "languageId": "narra",
                    "version": 1,
                    "text": code
                }
            }
        }));

        // Range formatting only line 3 (`first`), leaving `second` unformatted
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/rangeFormatting",
            "params": {
                "textDocument": { "uri": uri },
                "range": {
                    "start": { "line": 3, "character": 0 },
                    "end": { "line": 4, "character": 0 }
                }
            }
        }));
        let range_fmt = client.recv();
        assert_eq!(range_fmt["id"], 2);
        let edits = range_fmt["result"].as_array().expect("range edits");
        assert!(!edits.is_empty(), "range edits: {range_fmt}");
        assert!(
            edits
                .iter()
                .all(|e| e["range"]["start"]["line"].as_u64() == Some(3)),
            "only line 3 should be edited: {range_fmt}"
        );

        // Full formatting applies `mzwing` `sortImports`
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "textDocument/formatting",
            "params": { "textDocument": { "uri": uri } }
        }));
        let full_fmt = client.recv();
        assert_eq!(full_fmt["id"], 3);
        let full_edits = full_fmt["result"].as_array().expect("full edits");
        assert_eq!(full_edits[0]["range"]["start"]["line"], 0);
        assert_eq!(full_edits[0]["range"]["end"]["line"], 1);
        assert_eq!(full_edits[0]["newText"], "");
        assert_eq!(full_edits[1]["range"]["start"]["line"], 2);
        assert_eq!(
            full_edits[1]["newText"],
            "import { a, z } from \"app/util\"\n"
        );

        // Ignored file returns empty edits
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "textDocument/formatting",
            "params": { "textDocument": { "uri": ignored_uri } }
        }));
        let ignored = client.recv();
        assert_eq!(ignored["result"], json!([]));

        assert_eq!(client.shutdown_and_exit(), 0);
    }

    #[test]
    fn lint_tags_fix_all_and_organize_imports_over_stdio() {
        let tmp = temp_dir("lint_m7");
        let dir = tmp.path();
        let src = dir.join("src");
        fs::create_dir_all(&src).expect("create src");
        fs::write(dir.join("narra.toml"), "[package]\nname = \"app\"\n").expect("write manifest");
        let util = src.join("util.nra");
        fs::write(
            &util,
            "export function helper(): int { return 1 }\nexport function other(): int { return 2 }\n",
        )
        .expect("write util");
        let main = src.join("main.nra");
        let code = "import { helper } from \"app/util\"\nimport { other } from \"app/util\"\nimport { length } from \"std/string\"\n\nexport function run(): void {\n  const unused = helper() + other()\n  if (true) {}\n  if (1 == length(\"x\")) {\n    return\n  }\n  return\n}\n";
        fs::write(&main, code).expect("write main");
        let uri = path_to_uri(&main);

        let recv_diag_for = |client: &mut LspClient| -> Value {
            loop {
                let msg = client.recv();
                if msg["method"] == "textDocument/publishDiagnostics" && msg["params"]["uri"] == uri
                {
                    return msg;
                }
            }
        };

        let mut client = LspClient::spawn(&[]);
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "capabilities": {},
                "initializationOptions": { "checkOnSave": false }
            }
        }));
        drop(client.recv());
        client.send(&json!({"jsonrpc":"2.0","method":"initialized","params":{}}));

        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": uri,
                    "languageId": "narra",
                    "version": 1,
                    "text": code
                }
            }
        }));

        let diag_msg = recv_diag_for(&mut client);
        let diags = diag_msg["params"]["diagnostics"]
            .as_array()
            .expect("diagnostics array");
        assert!(
            diags.iter().any(|d| {
                d["source"] == "narrac" && d["code"] == "E0921" && d["tags"] == json!([1])
            }),
            "expected E0921 UNNECESSARY tag in {diag_msg}"
        );
        assert!(
            diags
                .iter()
                .any(|d| { d["source"] == "nox" && d["code"] == "yoda" && d["severity"] == 1 }),
            "expected yoda lint in {diag_msg}"
        );
        assert!(
            diags.iter().any(|d| {
                d["source"] == "nox"
                    && d["code"] == "no-empty"
                    && d["severity"] == 2
                    && d["tags"] == json!([1])
            }),
            "expected no-empty warning + UNNECESSARY tag in {diag_msg}"
        );
        assert!(
            diags.iter().any(|d| {
                d["source"] == "nox" && d["code"] == "no-useless-return" && d["tags"] == json!([1])
            }),
            "expected no-useless-return UNNECESSARY tag in {diag_msg}"
        );

        // Quickfix actions include `isPreferred: true` SafeFix and attached diagnostic
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/codeAction",
            "params": {
                "textDocument": { "uri": uri },
                "range": {
                    "start": { "line": 7, "character": 0 },
                    "end": { "line": 8, "character": 0 }
                },
                "context": { "only": ["quickfix"] }
            }
        }));
        let quick = client.recv();
        assert_eq!(quick["id"], 2);
        assert!(
            quick["result"]
                .as_array()
                .is_some_and(|list| list.iter().any(|a| {
                    a["kind"] == "quickfix"
                        && a["isPreferred"] == true
                        && a["diagnostics"][0]["code"] == "yoda"
                })),
            "expected preferred quickfix for yoda: {quick}"
        );

        // `source.fixAll.nox` emits a single workspace edit applying multiple safe fixes
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "textDocument/codeAction",
            "params": {
                "textDocument": { "uri": uri },
                "range": {
                    "start": { "line": 0, "character": 0 },
                    "end": { "line": 12, "character": 0 }
                },
                "context": { "only": ["source.fixAll.nox"] }
            }
        }));
        let fix_all = client.recv();
        assert_eq!(fix_all["id"], 3);
        let fix_edits = fix_all["result"][0]["edit"]["changes"][&uri]
            .as_array()
            .expect("fixAll edits");
        assert!(
            fix_edits.iter().any(|e| e["newText"]
                .as_str()
                .is_some_and(|s| s.contains("length(\"x\") == 1"))),
            "expected yoda fix inside fixAll: {fix_all}"
        );
        assert_eq!(fix_all["result"][0]["kind"], "source.fixAll.nox");

        // `source.organizeImports.nox` deduplicates and sorts std/ before app/
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "textDocument/codeAction",
            "params": {
                "textDocument": { "uri": uri },
                "range": {
                    "start": { "line": 0, "character": 0 },
                    "end": { "line": 3, "character": 0 }
                },
                "context": { "only": ["source.organizeImports.nox"] }
            }
        }));
        let org = client.recv();
        assert_eq!(org["id"], 4);
        assert_eq!(org["result"][0]["kind"], "source.organizeImports.nox");
        let org_text: String = org["result"][0]["edit"]["changes"][&uri]
            .as_array()
            .expect("organizeImports edits")
            .iter()
            .filter_map(|e| e["newText"].as_str())
            .collect();
        assert!(
            org_text.contains("helper, other"),
            "merged duplicate imports: {org}"
        );

        // Dynamic `didChangeConfiguration` disabling lint leaves only compiler diagnostics
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "workspace/didChangeConfiguration",
            "params": { "settings": { "lint": false } }
        }));
        let after_disable = recv_diag_for(&mut client);
        let after_list = after_disable["params"]["diagnostics"]
            .as_array()
            .expect("diagnostics array after disable");
        assert!(
            after_list.iter().all(|d| d["source"] == "narrac"),
            "expected no nox lint diagnostics after lint=false: {after_disable}"
        );
        assert!(
            after_list.iter().any(|d| d["code"] == "E0921"),
            "expected E0921 to remain: {after_disable}"
        );

        assert_eq!(client.shutdown_and_exit(), 0);
    }

    #[test]
    fn wave2_nox_lsp_subcommand_nox_toml_directives_and_config_sections() {
        let tmp = temp_dir("wave2_nox");
        let root = tmp.path();
        fs::write(root.join("narra.toml"), "[package]\nname = \"app\"\n").expect("manifest");
        fs::write(
            root.join("nox.toml"),
            concat!(
                "[fmt]\n",
                "preset = \"mzwing\"\n",
                "[fmt.sortImports]\n",
                "enable = true\n",
                "[lint.rules]\n",
                "yoda = \"error\"\n",
            ),
        )
        .expect("nox.toml");
        let src_dir = root.join("src");
        fs::create_dir_all(&src_dir).expect("create src");
        let file = src_dir.join("main.nra");
        let uri = path_to_uri(&file);
        let src = concat!(
            "import { z, a } from \"app/b\"\n",
            "import { s } from \"std/string\"\n",
            "// nox-fmt-ignore-next-line\n",
            "export function kept(a:int):int{return a+1}\n",
            "export function check(x: int): int {\n",
            "    // nox-ignore-next-line yoda\n",
            "    if (1 == x) { return 1 }\n",
            "    if (2 == x) { return 2 }\n",
            "    return kept(x) + missing_symbol\n",
            "}\n",
        );
        fs::write(&file, src).expect("write main.nra");

        let mut client = LspClient::spawn(&["lsp"]);
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "rootUri": path_to_uri(root),
                "capabilities": {},
                "initializationOptions": {
                    "nox": {
                        "checkOnSave": false,
                        "lint": { "enable": true }
                    }
                }
            }
        }));
        let init = client.recv();
        assert_eq!(init["result"]["serverInfo"]["name"], "nox");
        client.send(&json!({"jsonrpc":"2.0","method":"initialized","params":{}}));

        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": uri,
                    "languageId": "narra",
                    "version": 1,
                    "text": src
                }
            }
        }));

        let wait_diags = |client: &mut LspClient, version: i64| loop {
            let msg = client.recv();
            if msg["method"] == "textDocument/publishDiagnostics"
                && msg["params"]["uri"] == uri
                && msg["params"]["version"] == version
            {
                return msg["params"]["diagnostics"]
                    .as_array()
                    .cloned()
                    .unwrap_or_default();
            }
        };

        let diags = wait_diags(&mut client, 1);
        assert_eq!(
            diags
                .iter()
                .filter(|d| d["source"] == "nox" && d["code"] == "yoda")
                .count(),
            1,
            "expected exactly 1 yoda lint (1 suppressed by nox-ignore-next-line), got: {diags:?}"
        );
        assert!(
            !diags
                .iter()
                .any(|d| d["source"] == "nox" && d["range"]["start"]["line"] == 6),
            "expected nox-ignore-next-line suppression on line 6, got: {diags:?}"
        );
        assert!(
            diags.iter().any(|d| d["source"] == "narrac"),
            "expected compiler diagnostic with source narrac, got: {diags:?}"
        );

        // `formatting` respects unified `nox.toml` `[fmt]` and `// nox-fmt-ignore-next-line`
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/formatting",
            "params": {
                "textDocument": { "uri": uri },
                "options": { "tabSize": 4, "insertSpaces": true }
            }
        }));
        let fmt_resp = loop {
            let msg = client.recv();
            if msg["id"] == 2 {
                break msg;
            }
        };
        let edits = fmt_resp["result"].as_array().expect("formatting edits");
        let joined: String = edits
            .iter()
            .filter_map(|e| e["newText"].as_str())
            .collect::<Vec<_>>()
            .join("\n");
        assert!(
            joined.contains("import { a, z } from \"app/b\""),
            "edits: {edits:?}"
        );
        assert!(
            !joined.contains("export function kept(a: int)"),
            "edits: {edits:?}"
        );

        // `didChangeConfiguration` accepts `"nox"` and legacy `"narra"` nested config sections
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "workspace/didChangeConfiguration",
            "params": { "settings": { "nox": { "lint": { "enable": false } } } }
        }));
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": uri, "version": 2 },
                "contentChanges": [{ "text": src }]
            }
        }));
        let post_toggle = wait_diags(&mut client, 2);
        assert!(
            !post_toggle.iter().any(|d| d["source"] == "nox"),
            "expected nox lints disabled via didChangeConfiguration.settings.nox: {post_toggle:?}"
        );
        assert!(
            post_toggle.iter().any(|d| d["source"] == "narrac"),
            "expected compiler diagnostics still active: {post_toggle:?}"
        );

        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "workspace/didChangeConfiguration",
            "params": { "settings": { "narra": { "lint": { "enable": true } } } }
        }));
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": uri, "version": 3 },
                "contentChanges": [{ "text": src }]
            }
        }));
        let reenabled = wait_diags(&mut client, 3);
        assert!(
            reenabled.iter().any(|d| d["source"] == "nox"),
            "expected nox lints re-enabled via didChangeConfiguration.settings.narra: {reenabled:?}"
        );

        assert_eq!(client.shutdown_and_exit(), 0);
    }

    #[test]
    fn rejects_relative_and_runtime_narrac_path_overrides() {
        if Command::new("narrac").arg("--version").output().is_err() {
            println!("server_features: skipped narrac_path_guard (narrac not on PATH)");
            return;
        }
        let tmp = temp_dir("narrac_path_guard");
        let dir = tmp.path();
        let src = dir.join("src");
        fs::create_dir_all(&src).expect("create src");
        fs::write(
            dir.join("narra.toml"),
            "[package]\nname = \"app\"\n\n[[binary]]\nname = \"app\"\nentry = \"main.run\"\n",
        )
        .expect("write manifest");
        let main = src.join("main.nra");
        let bad_code =
            "export function run(arguments: Array<string>): int {\n  return \"bad\"\n}\n";
        let good_code = "export function run(arguments: Array<string>): int {\n  return 0\n}\n";
        fs::write(&main, bad_code).expect("write broken main");
        let uri = path_to_uri(&main);

        let mut client = LspClient::spawn(&[]);
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "capabilities": { "workspace": { "configuration": true } },
                "initializationOptions": {
                    "nativeDiagnostics": false,
                    "checkOnSave": true,
                    "narracPath": "./evil"
                }
            }
        }));
        let _init = client.recv();
        client.send(&json!({"jsonrpc":"2.0","method":"initialized","params":{}}));
        let init_cfg_req = client.recv();
        assert_eq!(init_cfg_req["method"], "workspace/configuration");
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": init_cfg_req["id"],
            "result": [{}]
        }));

        // Relative `./evil` in initializationOptions was rejected, so default `narrac` runs on save
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": uri,
                    "languageId": "narra",
                    "version": 1,
                    "text": bad_code
                }
            }
        }));
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didSave",
            "params": { "textDocument": { "uri": uri } }
        }));
        let diag1 = client.recv();
        assert_eq!(diag1["method"], "textDocument/publishDiagnostics");
        assert_eq!(diag1["params"]["version"], 1);
        assert_eq!(diag1["params"]["diagnostics"][0]["code"], "E0119");

        // Runtime `didChangeConfiguration` cannot overwrite `narracPath` even with an absolute path
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "workspace/didChangeConfiguration",
            "params": { "settings": { "narracPath": "/nonexistent/bogus-narrac" } }
        }));
        fs::write(&main, good_code).expect("write fixed main");
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": uri, "version": 2 },
                "contentChanges": [{ "text": good_code }]
            }
        }));
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didSave",
            "params": { "textDocument": { "uri": uri } }
        }));
        let diag2 = client.recv();
        assert_eq!(diag2["method"], "textDocument/publishDiagnostics");
        assert_eq!(diag2["params"]["version"], 2);
        assert_eq!(diag2["params"]["diagnostics"], json!([]));

        // Runtime `workspace/configuration` pull response cannot overwrite `narracPath` either
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "workspace/didChangeConfiguration",
            "params": { "settings": null }
        }));
        let cfg_req = client.recv();
        assert_eq!(cfg_req["method"], "workspace/configuration");
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": cfg_req["id"],
            "result": [{ "nox": { "narracPath": "/nonexistent/bogus-narrac" } }]
        }));
        fs::write(&main, bad_code).expect("restore broken main");
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": uri, "version": 3 },
                "contentChanges": [{ "text": bad_code }]
            }
        }));
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didSave",
            "params": { "textDocument": { "uri": uri } }
        }));
        let diag3 = client.recv();
        assert_eq!(diag3["method"], "textDocument/publishDiagnostics");
        assert_eq!(diag3["params"]["version"], 3);
        assert_eq!(diag3["params"]["diagnostics"][0]["code"], "E0119");

        assert_eq!(client.shutdown_and_exit(), 0);
    }
}
