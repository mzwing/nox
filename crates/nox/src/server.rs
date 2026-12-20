use std::io::{self, BufWriter};
use std::path::PathBuf;
use std::thread;
use std::time::{Duration, Instant};

use crossbeam_channel::{Receiver, select};
use lsp_types::{
    CodeActionKind, CodeActionOptions, CodeActionProviderCapability, CompletionOptions,
    ConfigurationItem, ConfigurationParams, DidChangeConfigurationParams,
    DidChangeTextDocumentParams, DidCloseTextDocumentParams, DidOpenTextDocumentParams,
    DidSaveTextDocumentParams, FoldingRangeProviderCapability, OneOf, Position, Range,
    RenameOptions, SaveOptions, SelectionRangeProviderCapability, SemanticTokensFullOptions,
    SemanticTokensOptions, SemanticTokensServerCapabilities, ServerCapabilities,
    SignatureHelpOptions, TextDocumentSyncCapability, TextDocumentSyncKind,
    TextDocumentSyncOptions, TextDocumentSyncSaveOptions, WorkDoneProgressOptions,
};
use nox_db::uri::{self, PositionEncoding};
use nox_db::{Analysis, AnalysisHost, DbConfig};
use nox_flycheck::{FlycheckEvent, FlycheckHandle};
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::{Map, Value};

use crate::config::ServerConfig;
use crate::diagnostics::{self, DiagTrigger, DiagnosticsUpdate};
use crate::protocol::{
    self, Frame, INVALID_PARAMS, INVALID_REQUEST, METHOD_NOT_FOUND, PARSE_ERROR,
    SERVER_NOT_INITIALIZED,
};
use crate::scheduler::{
    self, CancelReason, CancelToken, InteractiveFn, JobError, ProbeKey, Scheduler, WorkerMessage,
};
use crate::{flycheck_bridge, formatting, json_error};

const DIAGNOSTIC_DEBOUNCE: Duration = Duration::from_millis(15);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct RunOptions {
    pub(crate) serial: bool,
    pub(crate) full_check: bool,
    pub(crate) trace: bool,
}

struct ServerState {
    options: RunOptions,
    initialized: bool,
    shutdown_requested: bool,
    encoding: PositionEncoding,
    client_supports_workspace_config: bool,
    config: ServerConfig,
    host: AnalysisHost,
    flycheck: FlycheckHandle,
    scheduler: Scheduler,
    next_outgoing_id: i64,
    pending_config_requests: FxHashSet<i64>,
    debounce: Option<(Instant, u64)>,
    pending_diag_triggers: Vec<DiagTrigger>,
    in_flight_diag_triggers: Vec<DiagTrigger>,
    reported_native: FxHashMap<String, Vec<String>>,
    reported_flycheck: FxHashMap<String, Vec<String>>,
    saved_runs: FxHashMap<(String, u64), (String, Analysis)>,
}

enum Control {
    Continue,
    Exit(i32),
}

pub(crate) fn run(options: RunOptions) -> i32 {
    let (worker_tx, worker_rx) = crossbeam_channel::unbounded::<WorkerMessage>();
    let (flycheck_tx, flycheck_rx) = crossbeam_channel::unbounded::<FlycheckEvent>();
    let config = ServerConfig::for_serial(options.serial);
    let flycheck = FlycheckHandle::new(PathBuf::from(&config.narrac_path), flycheck_tx);
    let scheduler = Scheduler::new(&worker_tx);
    let mut host = AnalysisHost::with_config(DbConfig {
        full_check: options.full_check,
        trace: options.trace,
    });
    host.set_lint_override(config.lint.to_lint_override(options.serial));

    let mut state = ServerState {
        options,
        initialized: false,
        shutdown_requested: false,
        encoding: PositionEncoding::Utf16,
        client_supports_workspace_config: false,
        config,
        host,
        flycheck,
        scheduler,
        next_outgoing_id: 1,
        pending_config_requests: FxHashSet::default(),
        debounce: None,
        pending_diag_triggers: Vec::new(),
        in_flight_diag_triggers: Vec::new(),
        reported_native: FxHashMap::default(),
        reported_flycheck: FxHashMap::default(),
        saved_runs: FxHashMap::default(),
    };

    let mut stdout = BufWriter::new(io::stdout().lock());

    if options.serial {
        return run_serial(&mut state, &worker_rx, &flycheck_rx, &mut stdout);
    }

    let (frame_tx, frame_rx) = crossbeam_channel::unbounded::<Frame>();
    let reader_thread = thread::Builder::new()
        .name("nox-reader".to_owned())
        .spawn(move || {
            loop {
                let frame = protocol::read_frame(&mut io::stdin().lock());
                let is_eof = matches!(frame, Frame::EndOfInput);
                if frame_tx.send(frame).is_err() || is_eof {
                    break;
                }
            }
        })
        .ok();

    let exit_code = run_event_loop(&mut state, &frame_rx, &worker_rx, &flycheck_rx, &mut stdout);
    state.scheduler.cancel_all();
    state.flycheck.cancel_all();
    drop(reader_thread);
    exit_code
}

fn run_serial(
    state: &mut ServerState,
    worker_rx: &Receiver<WorkerMessage>,
    flycheck_rx: &Receiver<FlycheckEvent>,
    stdout: &mut BufWriter<io::StdoutLock<'_>>,
) -> i32 {
    loop {
        let frame = protocol::read_frame(&mut io::stdin().lock());
        match handle_frame(state, frame, stdout) {
            Control::Continue => {}
            Control::Exit(code) => return code,
        }
        drain_pending_outputs(state, worker_rx, flycheck_rx, stdout);
    }
}

fn run_event_loop(
    state: &mut ServerState,
    frame_rx: &Receiver<Frame>,
    worker_rx: &Receiver<WorkerMessage>,
    flycheck_rx: &Receiver<FlycheckEvent>,
    stdout: &mut BufWriter<io::StdoutLock<'_>>,
) -> i32 {
    loop {
        let timer = match state.debounce {
            Some((deadline, _)) => {
                crossbeam_channel::after(deadline.saturating_duration_since(Instant::now()))
            }
            None => crossbeam_channel::never(),
        };

        select! {
            recv(frame_rx) -> msg => {
                let Ok(frame) = msg else {
                    return 1;
                };
                if let Control::Exit(code) = handle_frame(state, frame, stdout) {
                    return code;
                }
            }
            recv(worker_rx) -> msg => {
                if let Ok(worker_msg) = msg {
                    emit_worker_message(state, worker_msg, stdout);
                }
            }
            recv(flycheck_rx) -> msg => {
                if let Ok(event) = msg {
                    emit_flycheck_event(state, event, stdout);
                }
            }
            recv(timer) -> _ => {
                if let Some((_, target_rev)) = state.debounce.take()
                    && state.host.revision() == target_rev
                    && state.config.native_diagnostics
                {
                    submit_pending_diagnostics(state);
                }
            }
        }
    }
}

fn drain_pending_outputs(
    state: &mut ServerState,
    worker_rx: &Receiver<WorkerMessage>,
    flycheck_rx: &Receiver<FlycheckEvent>,
    stdout: &mut BufWriter<io::StdoutLock<'_>>,
) {
    while let Ok(msg) = worker_rx.try_recv() {
        emit_worker_message(state, msg, stdout);
    }
    while let Ok(event) = flycheck_rx.try_recv() {
        emit_flycheck_event(state, event, stdout);
    }
}

fn handle_frame(
    state: &mut ServerState,
    frame: Frame,
    stdout: &mut BufWriter<io::StdoutLock<'_>>,
) -> Control {
    match frame {
        Frame::EndOfInput => Control::Exit(1),
        Frame::Malformed(reason) => {
            send(
                stdout,
                &protocol::make_error(Value::Null, PARSE_ERROR, &format!("parse error: {reason}")),
            );
            Control::Continue
        }
        Frame::Message(body) => handle_body(state, &body, stdout),
    }
}

fn handle_body(
    state: &mut ServerState,
    body: &str,
    stdout: &mut BufWriter<io::StdoutLock<'_>>,
) -> Control {
    let message: Value = match serde_json::from_str(body) {
        Ok(val) => val,
        Err(err) => {
            let reason = json_error::locate_json_error(body).unwrap_or_else(|| err.to_string());
            send(
                stdout,
                &protocol::make_error(Value::Null, PARSE_ERROR, &format!("parse error: {reason}")),
            );
            return Control::Continue;
        }
    };

    let obj = message.as_object();
    let maybe_id = obj.and_then(|m| m.get("id")).cloned();

    if let Some(ref id_val) = maybe_id
        && obj.is_some_and(|m| {
            m.get("method").is_none() && (m.contains_key("result") || m.contains_key("error"))
        })
    {
        handle_client_response(state, id_val, obj.and_then(|m| m.get("result")), stdout);
        return Control::Continue;
    }

    let id = maybe_id.clone().unwrap_or(Value::Null);
    let Some(method) = obj
        .and_then(|m| m.get("method"))
        .and_then(Value::as_str)
        .map(str::to_owned)
    else {
        send(
            stdout,
            &protocol::make_error(id, INVALID_REQUEST, "invalid request: no method"),
        );
        return Control::Continue;
    };

    let params = obj
        .and_then(|m| m.get("params"))
        .cloned()
        .unwrap_or(Value::Null);

    if method == "exit" && maybe_id.is_none() {
        return Control::Exit(i32::from(!state.shutdown_requested));
    }

    if maybe_id.is_none() {
        if !state.initialized || state.shutdown_requested {
            return Control::Continue;
        }
        handle_notification(state, &method, params, stdout);
        return Control::Continue;
    }

    if method == "initialize" && !state.initialized {
        let reply = handle_initialize(state, id, &params);
        send(stdout, &reply);
        return Control::Continue;
    }

    if !state.initialized {
        send(
            stdout,
            &protocol::make_error(id, SERVER_NOT_INITIALIZED, "the server is not initialized"),
        );
        return Control::Continue;
    }

    handle_request(state, id, &method, &params, stdout);
    Control::Continue
}

fn handle_initialize(state: &mut ServerState, id: Value, params: &Value) -> Value {
    let mut encoding = PositionEncoding::Utf16;
    if let Some(offered) = params
        .pointer("/capabilities/general/positionEncodings")
        .and_then(Value::as_array)
    {
        for item in offered {
            if item.as_str() == Some("utf-8") {
                encoding = PositionEncoding::Utf8;
            }
        }
    }
    state.encoding = encoding;
    state.client_supports_workspace_config = params
        .pointer("/capabilities/workspace/configuration")
        .and_then(Value::as_bool)
        .unwrap_or(false);

    if let Some(init_opts) = params.get("initializationOptions")
        && state.config.apply_init_options(init_opts)
    {
        state
            .flycheck
            .set_narrac_path(PathBuf::from(&state.config.narrac_path));
        state
            .host
            .set_lint_override(state.config.lint.to_lint_override(state.options.serial));
    }

    state.initialized = true;

    let encoding_str = match encoding {
        PositionEncoding::Utf8 => "utf-8",
        PositionEncoding::Utf16 => "utf-16",
    };

    let capabilities = ServerCapabilities {
        position_encoding: Some(lsp_types::PositionEncodingKind::new(encoding_str)),
        text_document_sync: Some(TextDocumentSyncCapability::Options(
            TextDocumentSyncOptions {
                open_close: Some(true),
                change: Some(TextDocumentSyncKind::INCREMENTAL),
                save: Some(TextDocumentSyncSaveOptions::SaveOptions(SaveOptions {
                    include_text: Some(false),
                })),
                ..Default::default()
            },
        )),
        hover_provider: Some(lsp_types::HoverProviderCapability::Simple(true)),
        completion_provider: Some(CompletionOptions {
            trigger_characters: Some(vec![".".to_owned(), "\"".to_owned(), "/".to_owned()]),
            ..Default::default()
        }),
        signature_help_provider: Some(SignatureHelpOptions {
            trigger_characters: Some(vec!["(".to_owned(), ",".to_owned()]),
            retrigger_characters: Some(vec![",".to_owned()]),
            ..Default::default()
        }),
        definition_provider: Some(OneOf::Left(true)),
        references_provider: Some(OneOf::Left(true)),
        document_symbol_provider: Some(OneOf::Left(true)),
        code_action_provider: Some(CodeActionProviderCapability::Options(CodeActionOptions {
            code_action_kinds: Some(vec![
                CodeActionKind::QUICKFIX,
                CodeActionKind::SOURCE_FIX_ALL,
                CodeActionKind::new("source.fixAll.nox"),
                CodeActionKind::SOURCE_ORGANIZE_IMPORTS,
                CodeActionKind::new("source.organizeImports.nox"),
            ]),
            ..Default::default()
        })),
        rename_provider: Some(OneOf::Right(RenameOptions {
            prepare_provider: Some(true),
            work_done_progress_options: WorkDoneProgressOptions::default(),
        })),
        folding_range_provider: Some(FoldingRangeProviderCapability::Simple(true)),
        selection_range_provider: Some(SelectionRangeProviderCapability::Simple(true)),
        semantic_tokens_provider: Some(SemanticTokensServerCapabilities::SemanticTokensOptions(
            SemanticTokensOptions {
                legend: nox_ide::semantic_tokens_legend(),
                full: Some(SemanticTokensFullOptions::Bool(true)),
                range: None,
                work_done_progress_options: WorkDoneProgressOptions::default(),
            },
        )),
        inlay_hint_provider: Some(OneOf::Left(true)),
        document_formatting_provider: Some(OneOf::Left(true)),
        document_range_formatting_provider: Some(OneOf::Left(true)),
        ..Default::default()
    };

    let mut server_info = Map::new();
    server_info.insert("name".to_owned(), Value::String("nox".to_owned()));
    server_info.insert(
        "version".to_owned(),
        Value::String(env!("CARGO_PKG_VERSION").to_owned()),
    );

    let mut result = Map::new();
    result.insert(
        "capabilities".to_owned(),
        serde_json::to_value(capabilities).unwrap_or(Value::Null),
    );
    result.insert("serverInfo".to_owned(), Value::Object(server_info));

    protocol::make_response(id, Value::Object(result))
}

fn handle_notification(
    state: &mut ServerState,
    method: &str,
    params: Value,
    stdout: &mut BufWriter<io::StdoutLock<'_>>,
) {
    match method {
        "initialized" => {
            if state.client_supports_workspace_config {
                request_workspace_config(state, stdout);
            }
        }
        "$/cancelRequest" => {
            if let Some(id) = params.get("id")
                && let Some(msg) = state.scheduler.cancel_request(id)
            {
                emit_worker_message(state, msg, stdout);
            }
        }
        "workspace/didChangeConfiguration" => {
            if let Ok(parsed) = serde_json::from_value::<DidChangeConfigurationParams>(params) {
                if parsed.settings.is_null() {
                    if state.client_supports_workspace_config {
                        request_workspace_config(state, stdout);
                    }
                } else if state.config.apply_workspace_settings(&parsed.settings) {
                    on_config_updated(state, stdout);
                }
            }
        }
        "textDocument/didOpen" => {
            if let Ok(parsed) = serde_json::from_value::<DidOpenTextDocumentParams>(params) {
                let uri = parsed.text_document.uri.to_string();
                state.host.open_document(
                    uri.clone(),
                    parsed.text_document.version,
                    parsed.text_document.text,
                );
                schedule_native_diagnostics(
                    state,
                    DiagTrigger {
                        uri,
                        is_close: false,
                    },
                    Duration::ZERO,
                    stdout,
                );
            }
        }
        "textDocument/didChange" => {
            if let Ok(parsed) = serde_json::from_value::<DidChangeTextDocumentParams>(params) {
                let uri = parsed.text_document.uri.to_string();
                if let Some(current) = state.host.document_text(&uri) {
                    let mut text = current.as_ref().to_owned();
                    for change in parsed.content_changes {
                        if let Some(range) = change.range {
                            let start = uri::offset_at(
                                &text,
                                range.start.line,
                                range.start.character,
                                state.encoding,
                            );
                            let end = uri::offset_at(
                                &text,
                                range.end.line,
                                range.end.character,
                                state.encoding,
                            );
                            let (lo, hi) = if start <= end {
                                (start, end)
                            } else {
                                (end, start)
                            };
                            text.replace_range(lo..hi, &change.text);
                        } else {
                            text = change.text;
                        }
                    }
                    state
                        .host
                        .change_document(&uri, parsed.text_document.version, text);
                    schedule_native_diagnostics(
                        state,
                        DiagTrigger {
                            uri,
                            is_close: false,
                        },
                        DIAGNOSTIC_DEBOUNCE,
                        stdout,
                    );
                }
            }
        }
        "textDocument/didClose" => {
            if let Ok(parsed) = serde_json::from_value::<DidCloseTextDocumentParams>(params) {
                let uri = parsed.text_document.uri.to_string();
                state.scheduler.clear_uri(&uri);
                if state.host.close_document(&uri) {
                    if state.config.native_diagnostics {
                        schedule_native_diagnostics(
                            state,
                            DiagTrigger {
                                uri,
                                is_close: true,
                            },
                            Duration::ZERO,
                            stdout,
                        );
                    } else if let Some(note) =
                        flycheck_bridge::clear_closed_uri(&uri, &mut state.reported_flycheck)
                    {
                        send(stdout, &note);
                    }
                }
            }
        }
        "textDocument/didSave" => {
            if let Ok(parsed) = serde_json::from_value::<DidSaveTextDocumentParams>(params) {
                let uri = parsed.text_document.uri.to_string();
                state.host.did_save(&uri, parsed.text.as_deref());
                if state.config.check_on_save
                    && !state.config.native_diagnostics
                    && let Some(path) = uri::uri_to_path(&uri)
                {
                    let spec = flycheck_bridge::build_check_spec(&path);
                    let key = spec.key.clone();
                    let snapshot = state.host.snapshot();
                    let generation = state.flycheck.trigger(spec);
                    state.saved_runs.retain(|(k, _), _| k != &key);
                    state.saved_runs.insert((key, generation), (uri, snapshot));
                }
            }
        }
        _ => {}
    }
}

macro_rules! json_opt {
    ($expr:expr) => {
        $expr.map(|opt| opt.map(|v| serde_json::to_value(v).unwrap_or(Value::Null)))
    };
}

fn handle_request(
    state: &mut ServerState,
    id: Value,
    method: &str,
    params: &Value,
    stdout: &mut BufWriter<io::StdoutLock<'_>>,
) {
    if method == "initialize" {
        send(
            stdout,
            &protocol::make_error(id, INVALID_REQUEST, "the server is already initialized"),
        );
        return;
    }
    if state.shutdown_requested {
        send(
            stdout,
            &protocol::make_error(id, INVALID_REQUEST, "the server is shutting down"),
        );
        return;
    }
    if method == "shutdown" {
        state.shutdown_requested = true;
        state.scheduler.cancel_all();
        state.flycheck.cancel_all();
        send(stdout, &protocol::make_response(id, Value::Null));
        return;
    }

    match method {
        "textDocument/formatting" => handle_formatting(state, id, params, stdout),
        "textDocument/rangeFormatting" => handle_range_formatting(state, id, params, stdout),
        "textDocument/documentSymbol" => handle_uri_ide_query(
            state,
            id,
            params,
            "textDocument/documentSymbol",
            |analysis, doc_uri, encoding| {
                json_opt!(nox_ide::document_symbols(analysis, doc_uri, encoding))
            },
            stdout,
        ),
        "textDocument/foldingRange" => handle_uri_ide_query(
            state,
            id,
            params,
            "textDocument/foldingRange",
            |analysis, doc_uri, encoding| {
                json_opt!(nox_ide::folding_ranges(analysis, doc_uri, encoding))
            },
            stdout,
        ),
        "textDocument/semanticTokens/full" => handle_uri_ide_query(
            state,
            id,
            params,
            "textDocument/semanticTokens/full",
            |analysis, doc_uri, encoding| {
                json_opt!(nox_ide::semantic_tokens(analysis, doc_uri, encoding))
            },
            stdout,
        ),
        "textDocument/selectionRange" => handle_selection_range(state, id, params, stdout),
        "textDocument/hover" => handle_position_ide_query(
            state,
            id,
            params,
            "textDocument/hover",
            |analysis, doc_uri, position, encoding| {
                json_opt!(nox_ide::hover(analysis, doc_uri, position, encoding))
            },
            stdout,
        ),
        "textDocument/completion" => handle_position_ide_query(
            state,
            id,
            params,
            "textDocument/completion",
            |analysis, doc_uri, position, encoding| {
                json_opt!(nox_ide::completion(analysis, doc_uri, position, encoding))
            },
            stdout,
        ),
        "textDocument/signatureHelp" => handle_position_ide_query(
            state,
            id,
            params,
            "textDocument/signatureHelp",
            |analysis, doc_uri, position, encoding| {
                json_opt!(nox_ide::signature_help(
                    analysis, doc_uri, position, encoding
                ))
            },
            stdout,
        ),
        "textDocument/definition" => handle_position_ide_query(
            state,
            id,
            params,
            "textDocument/definition",
            |analysis, doc_uri, position, encoding| {
                json_opt!(nox_ide::definition(analysis, doc_uri, position, encoding))
            },
            stdout,
        ),
        "textDocument/references" => handle_references(state, id, params, stdout),
        "textDocument/inlayHint" => handle_inlay_hints(state, id, params, stdout),
        "textDocument/codeAction" => handle_code_actions(state, id, params, stdout),
        "textDocument/prepareRename" => handle_position_ide_query(
            state,
            id,
            params,
            "textDocument/prepareRename",
            |analysis, doc_uri, position, encoding| {
                json_opt!(nox_ide::prepare_rename(
                    analysis, doc_uri, position, encoding
                ))
            },
            stdout,
        ),
        "textDocument/rename" => handle_rename(state, id, params, stdout),
        _ => send(
            stdout,
            &protocol::make_error(id, METHOD_NOT_FOUND, &format!("method not found: {method}")),
        ),
    }
}

fn handle_formatting(
    state: &mut ServerState,
    id: Value,
    params: &Value,
    stdout: &mut BufWriter<io::StdoutLock<'_>>,
) {
    let uri = match extract_document_uri(params) {
        Ok(uri) => uri,
        Err(msg) => {
            send(stdout, &protocol::make_error(id, INVALID_PARAMS, msg));
            return;
        }
    };
    let minimal_diff = !state.options.serial;
    dispatch_formatting(
        state,
        id,
        uri,
        move |open_text, path, encoding, lsp_fmt, token| {
            formatting::format_document(open_text, path, encoding, minimal_diff, lsp_fmt, token)
        },
        stdout,
    );
}

fn handle_range_formatting(
    state: &mut ServerState,
    id: Value,
    params: &Value,
    stdout: &mut BufWriter<io::StdoutLock<'_>>,
) {
    let (uri, range) = match extract_uri_and_range(params) {
        Ok(parsed) => parsed,
        Err(msg) => {
            send(stdout, &protocol::make_error(id, INVALID_PARAMS, msg));
            return;
        }
    };
    dispatch_formatting(
        state,
        id,
        uri,
        move |open_text, path, encoding, lsp_fmt, token| {
            formatting::format_document_range(open_text, path, range, encoding, lsp_fmt, token)
        },
        stdout,
    );
}

fn dispatch_formatting(
    state: &mut ServerState,
    id: Value,
    uri: String,
    run_fmt: impl FnOnce(
        Option<&str>,
        &str,
        PositionEncoding,
        &crate::config::LspFmtConfig,
        &CancelToken,
    ) -> Result<Option<Vec<lsp_types::TextEdit>>, JobError>
    + Send
    + 'static,
    stdout: &mut BufWriter<io::StdoutLock<'_>>,
) {
    let snapshot = state.host.snapshot();
    let encoding = state.encoding;
    let lsp_fmt = state.config.fmt.clone();

    let run = move |token: &CancelToken| -> Result<Value, JobError> {
        token.check()?;
        let path = uri::uri_to_path(&uri).ok_or_else(|| JobError::Rpc {
            code: INVALID_PARAMS,
            message: format!("not a file URI: {uri}"),
        })?;
        let open_text = token.analysis.document(&uri).map(|d| d.text.as_ref());
        let edits = run_fmt(open_text, &path, encoding, &lsp_fmt, token)?;
        token.check()?;
        Ok(edits.map_or(Value::Null, |list| {
            serde_json::to_value(list).unwrap_or(Value::Null)
        }))
    };

    dispatch_interactive(state, id, None, snapshot, Box::new(run), stdout);
}

fn handle_uri_ide_query(
    state: &mut ServerState,
    id: Value,
    params: &Value,
    method: &'static str,
    compute: impl FnOnce(&Analysis, &str, PositionEncoding) -> nox_db::Cancellable<Option<Value>>
    + Send
    + 'static,
    stdout: &mut BufWriter<io::StdoutLock<'_>>,
) {
    let uri = match extract_document_uri(params) {
        Ok(uri) => uri,
        Err(msg) => {
            send(stdout, &protocol::make_error(id, INVALID_PARAMS, msg));
            return;
        }
    };
    dispatch_ide_query(state, id, Some(method), uri, compute, stdout);
}

fn dispatch_ide_query(
    state: &mut ServerState,
    id: Value,
    probe_method: Option<&'static str>,
    uri: String,
    compute: impl FnOnce(&Analysis, &str, PositionEncoding) -> nox_db::Cancellable<Option<Value>>
    + Send
    + 'static,
    stdout: &mut BufWriter<io::StdoutLock<'_>>,
) {
    let probe_key = probe_method.map(|method| ProbeKey {
        method: method.to_owned(),
        uri: uri.clone(),
    });
    let snapshot = state.host.snapshot();
    let encoding = state.encoding;

    let run = move |token: &CancelToken| -> Result<Value, JobError> {
        token.check()?;
        let answer = compute(&token.analysis, &uri, encoding)
            .map_err(|_| JobError::Cancel(CancelReason::ContentModified))?;
        token.check()?;
        Ok(answer.unwrap_or(Value::Null))
    };

    dispatch_interactive(state, id, probe_key, snapshot, Box::new(run), stdout);
}

fn handle_selection_range(
    state: &mut ServerState,
    id: Value,
    params: &Value,
    stdout: &mut BufWriter<io::StdoutLock<'_>>,
) {
    let uri = match extract_document_uri(params) {
        Ok(uri) => uri,
        Err(msg) => {
            send(stdout, &protocol::make_error(id, INVALID_PARAMS, msg));
            return;
        }
    };
    let Some(positions) = params
        .get("positions")
        .and_then(|v| serde_json::from_value::<Vec<Position>>(v.clone()).ok())
    else {
        send(
            stdout,
            &protocol::make_error(id, INVALID_PARAMS, "positions is missing"),
        );
        return;
    };
    dispatch_ide_query(
        state,
        id,
        Some("textDocument/selectionRange"),
        uri,
        move |analysis, doc_uri, encoding| {
            json_opt!(nox_ide::selection_ranges(
                analysis, doc_uri, &positions, encoding
            ))
        },
        stdout,
    );
}

fn extract_uri_and_position(params: &Value) -> Result<(String, Position), &'static str> {
    let uri = extract_document_uri(params)?;
    let line = params
        .pointer("/position/line")
        .and_then(Value::as_i64)
        .and_then(|v| u32::try_from(v).ok());
    let character = params
        .pointer("/position/character")
        .and_then(Value::as_i64)
        .and_then(|v| u32::try_from(v).ok());
    match (line, character) {
        (Some(line), Some(character)) => Ok((uri, Position { line, character })),
        _ => Err("position is missing"),
    }
}

fn extract_uri_and_range(params: &Value) -> Result<(String, Range), &'static str> {
    let uri = extract_document_uri(params)?;
    let range = params
        .get("range")
        .and_then(|v| serde_json::from_value::<Range>(v.clone()).ok())
        .ok_or("range is missing")?;
    Ok((uri, range))
}

fn handle_position_ide_query(
    state: &mut ServerState,
    id: Value,
    params: &Value,
    method: &'static str,
    compute: impl FnOnce(
        &Analysis,
        &str,
        Position,
        PositionEncoding,
    ) -> nox_db::Cancellable<Option<Value>>
    + Send
    + 'static,
    stdout: &mut BufWriter<io::StdoutLock<'_>>,
) {
    let (uri, position) = match extract_uri_and_position(params) {
        Ok(parsed) => parsed,
        Err(msg) => {
            send(stdout, &protocol::make_error(id, INVALID_PARAMS, msg));
            return;
        }
    };
    dispatch_ide_query(
        state,
        id,
        Some(method),
        uri,
        move |analysis, doc_uri, encoding| compute(analysis, doc_uri, position, encoding),
        stdout,
    );
}

fn handle_references(
    state: &mut ServerState,
    id: Value,
    params: &Value,
    stdout: &mut BufWriter<io::StdoutLock<'_>>,
) {
    let (uri, position) = match extract_uri_and_position(params) {
        Ok(parsed) => parsed,
        Err(msg) => {
            send(stdout, &protocol::make_error(id, INVALID_PARAMS, msg));
            return;
        }
    };
    let include_declaration = params
        .pointer("/context/includeDeclaration")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    dispatch_ide_query(
        state,
        id,
        Some("textDocument/references"),
        uri,
        move |analysis, doc_uri, encoding| {
            json_opt!(nox_ide::references(
                analysis,
                doc_uri,
                position,
                include_declaration,
                encoding
            ))
        },
        stdout,
    );
}

fn handle_inlay_hints(
    state: &mut ServerState,
    id: Value,
    params: &Value,
    stdout: &mut BufWriter<io::StdoutLock<'_>>,
) {
    let (uri, range) = match extract_uri_and_range(params) {
        Ok(parsed) => parsed,
        Err(msg) => {
            send(stdout, &protocol::make_error(id, INVALID_PARAMS, msg));
            return;
        }
    };
    dispatch_ide_query(
        state,
        id,
        None,
        uri,
        move |analysis, doc_uri, encoding| {
            json_opt!(nox_ide::inlay_hints(analysis, doc_uri, range, encoding))
        },
        stdout,
    );
}

fn parse_code_action_kinds(params: &Value) -> Option<Vec<CodeActionKind>> {
    let items = params.pointer("/context/only")?.as_array()?;
    if items.is_empty() {
        return None;
    }
    Some(
        items
            .iter()
            .filter_map(Value::as_str)
            .map(|s| CodeActionKind::from(s.to_owned()))
            .collect(),
    )
}

fn handle_code_actions(
    state: &mut ServerState,
    id: Value,
    params: &Value,
    stdout: &mut BufWriter<io::StdoutLock<'_>>,
) {
    let (uri, range) = match extract_uri_and_range(params) {
        Ok(parsed) => parsed,
        Err(msg) => {
            send(stdout, &protocol::make_error(id, INVALID_PARAMS, msg));
            return;
        }
    };
    let only = parse_code_action_kinds(params);
    dispatch_ide_query(
        state,
        id,
        None,
        uri,
        move |analysis, doc_uri, encoding| {
            nox_ide::code_actions_for_kinds(analysis, doc_uri, range, only.as_deref(), encoding)
                .map(|actions| Some(serde_json::to_value(actions).unwrap_or(Value::Null)))
        },
        stdout,
    );
}

fn handle_rename(
    state: &mut ServerState,
    id: Value,
    params: &Value,
    stdout: &mut BufWriter<io::StdoutLock<'_>>,
) {
    let (uri, position) = match extract_uri_and_position(params) {
        Ok(parsed) => parsed,
        Err(msg) => {
            send(stdout, &protocol::make_error(id, INVALID_PARAMS, msg));
            return;
        }
    };
    let Some(new_name) = params
        .get("newName")
        .and_then(Value::as_str)
        .map(str::to_owned)
    else {
        send(
            stdout,
            &protocol::make_error(id, INVALID_PARAMS, "newName is missing"),
        );
        return;
    };
    let snapshot = state.host.snapshot();
    let encoding = state.encoding;

    let run = move |token: &CancelToken| -> Result<Value, JobError> {
        token.check()?;
        let outcome = nox_ide::rename(&token.analysis, &uri, position, &new_name, encoding)
            .map_err(|_| JobError::Cancel(CancelReason::ContentModified))?;
        token.check()?;
        match outcome {
            Ok(edit) => Ok(edit.map_or(Value::Null, |v| {
                serde_json::to_value(v).unwrap_or(Value::Null)
            })),
            Err(message) => Err(JobError::Rpc {
                code: INVALID_PARAMS,
                message,
            }),
        }
    };

    dispatch_interactive(state, id, None, snapshot, Box::new(run), stdout);
}

fn dispatch_interactive(
    state: &mut ServerState,
    id: Value,
    probe_key: Option<ProbeKey>,
    snapshot: Analysis,
    work: InteractiveFn,
    stdout: &mut BufWriter<io::StdoutLock<'_>>,
) {
    if state.options.serial {
        let token = CancelToken::new(snapshot);
        let msg = match work(&token) {
            Ok(result) => WorkerMessage::Response { id, result },
            Err(JobError::Cancel(reason)) => scheduler::cancel_message(id, reason),
            Err(JobError::Rpc { code, message }) => WorkerMessage::Error { id, code, message },
        };
        emit_worker_message(state, msg, stdout);
        return;
    }

    let cancelled = state
        .scheduler
        .submit_interactive(id, probe_key, snapshot, work);
    for msg in cancelled {
        emit_worker_message(state, msg, stdout);
    }
}

fn push_diag_trigger(queue: &mut Vec<DiagTrigger>, trigger: DiagTrigger) {
    if let Some(existing) = queue.iter_mut().find(|item| item.uri == trigger.uri) {
        existing.is_close = trigger.is_close;
    } else {
        queue.push(trigger);
    }
}

fn schedule_native_diagnostics(
    state: &mut ServerState,
    trigger: DiagTrigger,
    delay: Duration,
    stdout: &mut BufWriter<io::StdoutLock<'_>>,
) {
    if !state.config.native_diagnostics {
        return;
    }
    push_diag_trigger(&mut state.pending_diag_triggers, trigger);
    if state.options.serial {
        flush_serial_diagnostics(state, stdout);
        return;
    }
    if delay.is_zero() {
        state.debounce = None;
        submit_pending_diagnostics(state);
    } else {
        state.debounce = Some((Instant::now() + delay, state.host.revision()));
    }
}

fn flush_serial_diagnostics(state: &mut ServerState, stdout: &mut BufWriter<io::StdoutLock<'_>>) {
    let triggers = std::mem::take(&mut state.pending_diag_triggers);
    if triggers.is_empty() {
        return;
    }
    let snapshot = state.host.snapshot();
    if let Ok(updates) =
        diagnostics::compute_diagnostics(&snapshot, &triggers, state.encoding, true)
    {
        publish_native_updates(state, updates, stdout);
    }
}

fn submit_pending_diagnostics(state: &mut ServerState) {
    let mut combined = std::mem::take(&mut state.in_flight_diag_triggers);
    for trigger in state.pending_diag_triggers.drain(..) {
        push_diag_trigger(&mut combined, trigger);
    }
    if combined.is_empty() {
        return;
    }
    state.in_flight_diag_triggers.clone_from(&combined);
    let snapshot = state.host.snapshot();
    let encoding = state.encoding;
    state.scheduler.submit_diagnostics(
        snapshot,
        Box::new(move |snap| {
            diagnostics::compute_diagnostics(snap, &combined, encoding, false).ok()
        }),
    );
}

fn publish_native_updates(
    state: &mut ServerState,
    updates: Vec<DiagnosticsUpdate>,
    stdout: &mut BufWriter<io::StdoutLock<'_>>,
) {
    let host = &state.host;
    let notes =
        diagnostics::apply_diagnostics_updates(updates, &mut state.reported_native, |uri| {
            host.document_version(uri)
        });
    send_batch(stdout, &notes);
}

fn request_workspace_config(state: &mut ServerState, stdout: &mut BufWriter<io::StdoutLock<'_>>) {
    let req_id = state.next_outgoing_id;
    state.next_outgoing_id += 1;
    state.pending_config_requests.insert(req_id);

    let params = ConfigurationParams {
        items: vec![ConfigurationItem {
            scope_uri: None,
            section: None,
        }],
    };
    let req = protocol::make_request(
        req_id,
        "workspace/configuration",
        serde_json::to_value(params).unwrap_or(Value::Null),
    );
    send(stdout, &req);
}

fn handle_client_response(
    state: &mut ServerState,
    id: &Value,
    result: Option<&Value>,
    stdout: &mut BufWriter<io::StdoutLock<'_>>,
) {
    let Some(num_id) = id.as_i64() else {
        return;
    };
    if !state.pending_config_requests.remove(&num_id) {
        return;
    }
    if let Some(Value::Array(items)) = result {
        let mut changed = false;
        for item in items {
            changed |= state.config.apply_workspace_settings(item);
        }
        if changed {
            on_config_updated(state, stdout);
        }
    }
}

fn on_config_updated(state: &mut ServerState, stdout: &mut BufWriter<io::StdoutLock<'_>>) {
    state
        .host
        .set_lint_override(state.config.lint.to_lint_override(state.options.serial));
    if !state.config.check_on_save || state.config.native_diagnostics {
        state.flycheck.cancel_all();
    }
    if state.config.native_diagnostics {
        let mut open_uris: Vec<String> = state
            .host
            .open_documents()
            .map(|doc| doc.uri.clone())
            .collect();
        open_uris.sort();
        for uri in open_uris {
            push_diag_trigger(
                &mut state.pending_diag_triggers,
                DiagTrigger {
                    uri,
                    is_close: false,
                },
            );
        }
        if !state.pending_diag_triggers.is_empty() {
            if state.options.serial {
                flush_serial_diagnostics(state, stdout);
            } else {
                state.debounce = None;
                submit_pending_diagnostics(state);
            }
        }
    } else {
        state.debounce = None;
        state.pending_diag_triggers.clear();
        state.in_flight_diag_triggers.clear();
    }
}

fn emit_worker_message(
    state: &mut ServerState,
    msg: WorkerMessage,
    stdout: &mut BufWriter<io::StdoutLock<'_>>,
) {
    match msg {
        WorkerMessage::Response { id, result } => {
            send(stdout, &protocol::make_response(id, result));
        }
        WorkerMessage::Error { id, code, message } => {
            send(stdout, &protocol::make_error(id, code, &message));
        }
        WorkerMessage::Diagnostics { revision, updates } => {
            if revision == state.host.revision() && state.config.native_diagnostics {
                state.in_flight_diag_triggers.clear();
                publish_native_updates(state, updates, stdout);
            }
        }
    }
}

fn emit_flycheck_event(
    state: &mut ServerState,
    event: FlycheckEvent,
    stdout: &mut BufWriter<io::StdoutLock<'_>>,
) {
    match event {
        FlycheckEvent::Finished {
            key,
            generation,
            diagnostics,
            ..
        } => {
            if !state.config.check_on_save || state.config.native_diagnostics {
                return;
            }
            let saved = state.saved_runs.remove(&(key.clone(), generation));
            let (saved_uri, saved_snapshot) = match saved {
                Some((uri, snap)) => (Some(uri), Some(snap)),
                None => (None, None),
            };
            let current_snapshot = state.host.snapshot();
            let notifications = flycheck_bridge::build_publish_notifications(
                &key,
                diagnostics,
                saved_uri.as_deref(),
                saved_snapshot.as_ref(),
                &current_snapshot,
                state.encoding,
                !state.options.serial,
                &mut state.reported_flycheck,
            );
            send_batch(stdout, &notifications);
        }
        FlycheckEvent::Error { .. } => {
            // Do not clear existing diagnostics or crash on transient check invocation failure
        }
    }
}

fn extract_document_uri(params: &Value) -> Result<String, &'static str> {
    params
        .pointer("/textDocument/uri")
        .and_then(Value::as_str)
        .filter(|uri| !uri.is_empty())
        .map(str::to_owned)
        .ok_or("textDocument.uri is missing")
}

fn send(stdout: &mut BufWriter<io::StdoutLock<'_>>, msg: &Value) {
    drop(protocol::write_message(stdout, msg));
}

fn send_batch(stdout: &mut BufWriter<io::StdoutLock<'_>>, messages: &[Value]) {
    use std::io::Write;

    if messages.is_empty() {
        return;
    }
    for msg in messages {
        drop(protocol::queue_message(stdout, msg));
    }
    drop(stdout.flush());
}
