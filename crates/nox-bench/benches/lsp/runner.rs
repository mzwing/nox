use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};
use std::{env, fs, io};

use rustc_hash::FxHashMap;
use serde_json::{Value, json};

use crate::script::{Action, Method, Position, Script};
use crate::server::Server;

/// LSP error codes of a request the server dropped instead of answering
const REQUEST_CANCELLED: i64 = -32800;
const CONTENT_MODIFIED: i64 = -32801;

pub(crate) struct StepResult {
    pub(crate) samples: Vec<Duration>,
    pub(crate) requests: usize,
    pub(crate) dropped: usize,
}

pub(crate) struct SessionResult {
    pub(crate) steps: Vec<StepResult>,
    pub(crate) peak_rss: u64,
}

struct Document {
    uri: String,
    text: String,
    version: i64,
    inserted: Option<(Position, String)>,
}

struct CacheDir(PathBuf);

impl CacheDir {
    fn new() -> io::Result<Self> {
        static NEXT_ID: AtomicU64 = AtomicU64::new(0);
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let path = env::temp_dir().join(format!("nox-bench-cache-{}-{id}", std::process::id()));
        drop(fs::remove_dir_all(&path));
        fs::create_dir_all(&path)?;
        Ok(Self(path))
    }
}

impl Drop for CacheDir {
    fn drop(&mut self) {
        drop(fs::remove_dir_all(&self.0));
    }
}

struct Runner<'a> {
    command: &'a [String],
    root: &'a Path,
    cache_dir: CacheDir,
    options: &'a Value,
    timeout: Duration,
    server: Option<Server>,
    ranged_changes: bool,
    documents: FxHashMap<String, Document>,
    peak_rss: u64,
}

pub(crate) fn run(
    script: &Script,
    command: &[String],
    root: &Path,
    timeout: Duration,
) -> io::Result<SessionResult> {
    let mut runner = Runner {
        command,
        root,
        cache_dir: CacheDir::new()?,
        options: script.options.as_ref().unwrap_or(&Value::Null),
        timeout,
        server: None,
        ranged_changes: false,
        documents: FxHashMap::default(),
        peak_rss: 0,
    };
    let mut steps = Vec::with_capacity(script.steps.len());
    for step in &script.steps {
        let mut result = StepResult {
            samples: Vec::with_capacity(step.repeat),
            requests: 0,
            dropped: 0,
        };
        for _ in 0..step.repeat {
            let start = Instant::now();
            let mut end = start;
            for action in &step.actions {
                end = runner
                    .perform(action, start, &mut result)?
                    .unwrap_or_else(Instant::now);
            }
            result.samples.push(end - start);
        }
        steps.push(result);
    }
    runner.stop()?;
    Ok(SessionResult {
        steps,
        peak_rss: runner.peak_rss,
    })
}

impl Runner<'_> {
    /// Runs one action and returns when its awaited message arrived, if it awaits one
    fn perform(
        &mut self,
        action: &Action,
        step_start: Instant,
        result: &mut StepResult,
    ) -> io::Result<Option<Instant>> {
        match action {
            Action::Start => {
                self.stop()?;
                self.start().map(Some)
            }
            Action::Open(file) => {
                let path = self.root.join(file);
                let document = Document {
                    uri: file_uri(&path),
                    text: fs::read_to_string(&path)?,
                    version: 1,
                    inserted: None,
                };
                let params = json!({ "textDocument": {
                    "uri": document.uri,
                    "languageId": "narra",
                    "version": document.version,
                    "text": document.text,
                } });
                self.documents.insert(file.clone(), document);
                self.server()?.notify("textDocument/didOpen", &params)?;
                Ok(None)
            }
            Action::Change {
                file,
                position,
                text,
            } => {
                let params = self.change(file, *position, text)?;
                self.server()?.notify("textDocument/didChange", &params)?;
                Ok(None)
            }
            Action::Diagnostics(file) => {
                let document = self.document(file)?;
                let (uri, version) = (document.uri.clone(), document.version);
                // Without a version, the first publish since the step began answers it
                let received = self.server()?.wait_for(|received| {
                    let params = &received.message["params"];
                    received.message["method"] == "textDocument/publishDiagnostics"
                        && params["uri"] == uri.as_str()
                        && params
                            .get("version")
                            .map_or(received.at >= step_start, |found| found == version)
                })?;
                Ok(Some(received.at))
            }
            Action::Request {
                method,
                file,
                position,
                count,
            } => {
                let params = self.request_params(*method, file, *position)?;
                let server = self.server()?;
                let ids = if *count == 1 {
                    vec![server.request(method.name(), &params)?]
                } else {
                    server.request_batch(method.name(), &params, *count)?
                };
                let mut last = step_start;
                for id in ids {
                    let received = server.wait_response(id)?;
                    if let Some(error) = received.message.get("error") {
                        let code = error["code"].as_i64();
                        if code != Some(REQUEST_CANCELLED) && code != Some(CONTENT_MODIFIED) {
                            return Err(io::Error::other(format!(
                                "{} failed: {error}",
                                method.name()
                            )));
                        }
                        result.dropped += 1;
                    }
                    last = last.max(received.at);
                }
                result.requests += count;
                Ok(Some(last))
            }
        }
    }

    fn start(&mut self) -> io::Result<Instant> {
        let mut server = Server::spawn(self.command, self.root, &self.cache_dir.0, self.timeout)?;
        let root_uri = file_uri(self.root);
        let id = server.request(
            "initialize",
            &json!({
                "processId": std::process::id(),
                "rootUri": root_uri,
                "workspaceFolders": [{ "uri": root_uri, "name": "bench" }],
                "capabilities": {},
                "initializationOptions": self.options,
            }),
        )?;
        let initialized = server.wait_response(id)?;
        let sync = &initialized.message["result"]["capabilities"]["textDocumentSync"];
        self.ranged_changes = sync.as_i64().or_else(|| sync["change"].as_i64()) == Some(2);
        server.notify("initialized", &json!({}))?;
        self.server = Some(server);
        self.documents.clear();
        Ok(initialized.at)
    }

    fn stop(&mut self) -> io::Result<()> {
        if let Some(server) = self.server.take() {
            self.peak_rss = self.peak_rss.max(server.shutdown()?);
        }
        Ok(())
    }

    fn server(&mut self) -> io::Result<&mut Server> {
        self.server
            .as_mut()
            .ok_or_else(|| io::Error::other("no server; the step needs `start` first"))
    }

    fn document(&self, file: &str) -> io::Result<&Document> {
        self.documents
            .get(file)
            .ok_or_else(|| io::Error::other(format!("{file} is not open")))
    }

    /// Inserts `text` at `position`, or removes it again when the last change inserted the same edit
    fn change(&mut self, file: &str, position: Position, text: &str) -> io::Result<Value> {
        let ranged = self.ranged_changes;
        let document = self
            .documents
            .get_mut(file)
            .ok_or_else(|| io::Error::other(format!("{file} is not open")))?;
        let offset = byte_offset(&document.text, position).ok_or_else(|| {
            io::Error::other(format!(
                "{file} has no position {}:{}",
                position.line, position.character
            ))
        })?;
        let reverting = document
            .inserted
            .as_ref()
            .is_some_and(|(last_pos, last_text)| *last_pos == position && last_text == text);
        let (range, inserted_text) = if reverting {
            document.text.replace_range(offset..offset + text.len(), "");
            document.inserted = None;
            (
                json!({ "start": lsp_position(position), "end": lsp_position(end_of(position, text)) }),
                "",
            )
        } else {
            document.text.insert_str(offset, text);
            document.inserted = Some((position, text.to_owned()));
            (
                json!({ "start": lsp_position(position), "end": lsp_position(position) }),
                text,
            )
        };
        document.version += 1;
        let change = if ranged {
            json!({ "range": range, "text": inserted_text })
        } else {
            json!({ "text": document.text })
        };
        Ok(json!({
            "textDocument": { "uri": document.uri, "version": document.version },
            "contentChanges": [change],
        }))
    }

    fn request_params(
        &self,
        method: Method,
        file: &str,
        position: Option<Position>,
    ) -> io::Result<Value> {
        let mut params = json!({ "textDocument": { "uri": self.document(file)?.uri } });
        if let Some(position) = position {
            params["position"] = lsp_position(position);
        }
        match method {
            Method::References => params["context"] = json!({ "includeDeclaration": true }),
            Method::Formatting => params["options"] = json!({ "tabSize": 2, "insertSpaces": true }),
            Method::Definition | Method::Hover | Method::Symbols => {}
        }
        Ok(params)
    }
}

/// Session positions count characters, which equal UTF-16 units on the BMP text the scripts point at
fn byte_offset(text: &str, position: Position) -> Option<usize> {
    let line_start = if position.line == 0 {
        0
    } else {
        text.match_indices('\n').nth(position.line as usize - 1)?.0 + 1
    };
    let tail = &text[line_start..];
    let raw_line = tail.split('\n').next().unwrap_or(tail);
    let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
    let column = line
        .char_indices()
        .nth(position.character as usize)
        .map_or(line.len(), |(index, _)| index);
    Some(line_start + column)
}

fn end_of(start: Position, text: &str) -> Position {
    match text.rsplit_once('\n') {
        Some((head, tail)) => Position {
            line: start.line + u32::try_from(head.matches('\n').count() + 1).unwrap_or(u32::MAX),
            character: u32::try_from(tail.encode_utf16().count()).unwrap_or(u32::MAX),
        },
        None => Position {
            line: start.line,
            character: start.character
                + u32::try_from(text.encode_utf16().count()).unwrap_or(u32::MAX),
        },
    }
}

fn lsp_position(position: Position) -> Value {
    json!({ "line": position.line, "character": position.character })
}

fn file_uri(path: &Path) -> String {
    let text = path.to_string_lossy().replace('\\', "/");
    if text.starts_with('/') {
        format!("file://{text}")
    } else {
        format!("file:///{text}")
    }
}
