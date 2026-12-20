use std::collections::VecDeque;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::Arc;
use std::sync::nonpoison::{Condvar, Mutex};
use std::thread::{self, JoinHandle};

use crossbeam_channel::Sender;
use rustc_hash::FxHashMap;

use crate::{CheckSpec, FlycheckEvent, hash, json};

const MAX_PIPE_BYTES: u64 = 16 * 1024 * 1024;

type ActiveChildSlot = Arc<Mutex<Option<Child>>>;

struct CachedRun {
    narrac_path: PathBuf,
    content_hash: u64,
    diagnostics: Vec<crate::FileDiagnostic>,
}

struct SharedState {
    narrac_path: PathBuf,
    generations: FxHashMap<String, u64>,
    pending: VecDeque<(String, u64, CheckSpec)>,
    active_children: FxHashMap<String, ActiveChildSlot>,
    cache: FxHashMap<String, CachedRun>,
    shutdown: bool,
}

/// Asynchronous runner for `narrac check --json`
pub struct FlycheckHandle {
    shared: Arc<Mutex<SharedState>>,
    condvar: Arc<Condvar>,
    worker: Option<JoinHandle<()>>,
}

impl std::fmt::Debug for FlycheckHandle {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("FlycheckHandle").finish_non_exhaustive()
    }
}

impl FlycheckHandle {
    /// Spawn a background worker that sends check results on `sender`
    #[must_use]
    pub fn new(narrac_path: PathBuf, sender: Sender<FlycheckEvent>) -> Self {
        let shared = Arc::new(Mutex::new(SharedState {
            narrac_path,
            generations: FxHashMap::default(),
            pending: VecDeque::new(),
            active_children: FxHashMap::default(),
            cache: FxHashMap::default(),
            shutdown: false,
        }));
        let condvar = Arc::new(Condvar::new());
        let worker_shared = Arc::clone(&shared);
        let worker_condvar = Arc::clone(&condvar);
        let worker = thread::Builder::new()
            .name("nox-flycheck".to_owned())
            .spawn(move || run_worker(&worker_shared, &worker_condvar, &sender))
            .ok();
        Self {
            shared,
            condvar,
            worker,
        }
    }

    /// Update the `narrac` executable path and clear cached runs if it changed
    pub fn set_narrac_path(&self, path: PathBuf) {
        let mut state = self.shared.lock();
        if state.narrac_path != path {
            state.narrac_path = path;
            state.cache.clear();
        }
    }

    /// Schedule a check, superseding any queued or running check for the same key
    #[must_use]
    pub fn trigger(&self, spec: CheckSpec) -> u64 {
        let (generation, active_child) = {
            let mut state = self.shared.lock();
            let next_gen = state.generations.get(&spec.key).copied().unwrap_or(0) + 1;
            state.generations.insert(spec.key.clone(), next_gen);
            state.pending.retain(|(k, ..)| k != &spec.key);
            let child = state.active_children.get(&spec.key).cloned();
            state.pending.push_back((spec.key.clone(), next_gen, spec));
            drop(state);
            self.condvar.notify_one();
            (next_gen, child)
        };
        if let Some(slot) = active_child {
            kill_child_slot(&slot);
        }
        generation
    }

    /// Cancel any queued or running check for `key`
    pub fn cancel(&self, key: &str) {
        let active_child = {
            let mut state = self.shared.lock();
            let next_gen = state.generations.get(key).copied().unwrap_or(0) + 1;
            state.generations.insert(key.to_owned(), next_gen);
            state.pending.retain(|(k, ..)| k != key);
            state.active_children.get(key).cloned()
        };
        if let Some(slot) = active_child {
            kill_child_slot(&slot);
        }
    }

    /// Cancel all queued and running checks
    pub fn cancel_all(&self) {
        let active_children = {
            let mut state = self.shared.lock();
            for generation in state.generations.values_mut() {
                *generation += 1;
            }
            state.pending.clear();
            state.active_children.values().cloned().collect::<Vec<_>>()
        };
        for slot in active_children {
            kill_child_slot(&slot);
        }
    }
}

impl Drop for FlycheckHandle {
    fn drop(&mut self) {
        let active_children = {
            let mut state = self.shared.lock();
            state.shutdown = true;
            state.pending.clear();
            self.condvar.notify_all();
            state.active_children.values().cloned().collect::<Vec<_>>()
        };
        for slot in active_children {
            kill_child_slot(&slot);
        }
        if let Some(handle) = self.worker.take() {
            drop(handle.join());
        }
    }
}

fn kill_child_slot(slot: &ActiveChildSlot) {
    if let Some(child) = slot.lock().as_mut() {
        drop(child.kill());
    }
}

fn is_current(shared: &Mutex<SharedState>, key: &str, generation: u64) -> bool {
    let state = shared.lock();
    !state.shutdown && state.generations.get(key).copied() == Some(generation)
}

fn run_worker(
    shared: &Arc<Mutex<SharedState>>,
    condvar: &Arc<Condvar>,
    sender: &Sender<FlycheckEvent>,
) {
    loop {
        let (key, generation, spec, narrac_path) = {
            let mut state = shared.lock();
            while state.pending.is_empty() && !state.shutdown {
                condvar.wait(&mut state);
            }
            if state.shutdown {
                return;
            }
            let Some((key, generation, spec)) = state.pending.pop_front() else {
                continue;
            };
            if state.generations.get(&key).copied() != Some(generation) {
                continue;
            }
            (key, generation, spec, state.narrac_path.clone())
        };

        let content_hash = hash::hash_roots(&spec.hash_roots);

        {
            let state = shared.lock();
            if state.shutdown || state.generations.get(&key).copied() != Some(generation) {
                continue;
            }
            if let Some(cached) = state.cache.get(&key)
                && cached.content_hash == content_hash
                && cached.narrac_path == narrac_path
            {
                let diagnostics = cached.diagnostics.clone();
                drop(state);
                drop(sender.send(FlycheckEvent::Finished {
                    key,
                    generation,
                    diagnostics,
                    cached: true,
                }));
                continue;
            }
        }

        let outcome = execute_check(shared, &key, generation, &spec, &narrac_path);
        match outcome {
            CheckOutcome::Superseded => {}
            CheckOutcome::Success(diagnostics) => {
                let store_cache = {
                    let mut state = shared.lock();
                    if state.shutdown || state.generations.get(&key).copied() != Some(generation) {
                        false
                    } else {
                        state.cache.insert(
                            key.clone(),
                            CachedRun {
                                narrac_path,
                                content_hash,
                                diagnostics: diagnostics.clone(),
                            },
                        );
                        true
                    }
                };
                if store_cache {
                    drop(sender.send(FlycheckEvent::Finished {
                        key,
                        generation,
                        diagnostics,
                        cached: false,
                    }));
                }
            }
            CheckOutcome::Error(message) => {
                if is_current(shared, &key, generation) {
                    drop(sender.send(FlycheckEvent::Error {
                        key,
                        generation,
                        message,
                    }));
                }
            }
        }
    }
}

enum CheckOutcome {
    Superseded,
    Success(Vec<crate::FileDiagnostic>),
    Error(String),
}

fn execute_check(
    shared: &Mutex<SharedState>,
    key: &str,
    generation: u64,
    spec: &CheckSpec,
    narrac_path: &PathBuf,
) -> CheckOutcome {
    let mut cmd = Command::new(narrac_path);
    cmd.arg("check").arg("--json");
    if spec.dependents {
        cmd.arg("-dependents");
    }
    cmd.arg(safe_target_arg(&spec.target))
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let mut child = match cmd.spawn() {
        Ok(child) => child,
        Err(err) => {
            return CheckOutcome::Error(format!(
                "failed to spawn {}: {err}",
                narrac_path.display()
            ));
        }
    };

    let stdout_pipe = child.stdout.take();
    let stderr_pipe = child.stderr.take();
    let child_slot = Arc::new(Mutex::new(Some(child)));

    let cancelled_early = {
        let mut state = shared.lock();
        if state.shutdown || state.generations.get(key).copied() != Some(generation) {
            true
        } else {
            state
                .active_children
                .insert(key.to_owned(), Arc::clone(&child_slot));
            false
        }
    };

    if cancelled_early {
        kill_child_slot(&child_slot);
        let taken = { child_slot.lock().take() };
        if let Some(mut c) = taken {
            drop(c.wait());
        }
        return CheckOutcome::Superseded;
    }

    let (stdout_text, stderr_text) = read_pipes(stdout_pipe, stderr_pipe);
    let wait_result = {
        let taken = child_slot.lock().take();
        taken.map(|mut c| c.wait())
    };

    {
        let mut state = shared.lock();
        if let Some(current) = state.active_children.get(key)
            && Arc::ptr_eq(current, &child_slot)
        {
            state.active_children.remove(key);
        }
    }

    if !is_current(shared, key, generation) {
        return CheckOutcome::Superseded;
    }

    let status = match wait_result {
        Some(Ok(status)) => status,
        Some(Err(err)) => return CheckOutcome::Error(format!("flycheck wait failed: {err}")),
        None => return CheckOutcome::Superseded,
    };

    if stdout_text.trim().is_empty() {
        if status.success() {
            return CheckOutcome::Success(Vec::new());
        }
        let err_msg = stderr_text.trim();
        if err_msg.is_empty() {
            return CheckOutcome::Error(format!("narrac check exited with {status}"));
        }
        return CheckOutcome::Error(err_msg.to_owned());
    }

    match json::parse_json_lines(&stdout_text) {
        Ok(raw) => CheckOutcome::Success(json::convert_diagnostics(raw, spec)),
        Err(err) => CheckOutcome::Error(err),
    }
}

fn clean_windows_target(raw: &str) -> String {
    let mut cleaned = raw.replace('\\', "/");
    if let Some(rest) = cleaned.strip_prefix("//?/")
        && rest.as_bytes().get(1) == Some(&b':')
    {
        cleaned.drain(..4);
    }
    if cleaned.as_bytes().get(1) == Some(&b':') && cleaned.as_bytes()[0].is_ascii_lowercase() {
        cleaned[..1].make_ascii_uppercase();
    }
    cleaned
}

fn safe_target_arg(target: &Path) -> PathBuf {
    let guarded = if target.is_relative() && target.as_os_str().as_encoded_bytes().starts_with(b"-")
    {
        PathBuf::from(".").join(target)
    } else {
        target.to_path_buf()
    };
    if cfg!(windows)
        && let Some(raw) = guarded.to_str()
    {
        PathBuf::from(clean_windows_target(raw))
    } else {
        guarded
    }
}

fn read_capped_pipe<R: std::io::Read>(pipe: Option<R>, max_bytes: u64) -> String {
    use std::io::Read;

    let Some(pipe) = pipe else {
        return String::new();
    };
    let mut buf = String::new();
    drop(pipe.take(max_bytes).read_to_string(&mut buf));
    buf
}

fn read_pipes(
    stdout_pipe: Option<std::process::ChildStdout>,
    stderr_pipe: Option<std::process::ChildStderr>,
) -> (String, String) {
    thread::scope(|scope| {
        let stderr_handle = scope.spawn(move || read_capped_pipe(stderr_pipe, MAX_PIPE_BYTES));
        let stdout_buf = read_capped_pipe(stdout_pipe, MAX_PIPE_BYTES);
        let stderr_buf = stderr_handle.join().unwrap_or_default();
        (stdout_buf, stderr_buf)
    })
}

#[cfg(test)]
mod tests {
    use std::io;

    use super::*;

    #[test]
    fn guards_relative_leading_dash_targets() {
        assert_eq!(
            safe_target_arg(Path::new("-bad.nra")),
            PathBuf::from("./-bad.nra")
        );
        assert_eq!(
            safe_target_arg(Path::new("/-abs.nra")),
            PathBuf::from("/-abs.nra")
        );
        assert_eq!(
            safe_target_arg(Path::new("src/main.nra")),
            PathBuf::from("src/main.nra")
        );
        assert_eq!(
            clean_windows_target(r"\\?\c:\Users\runner\app\src\main.nra"),
            "C:/Users/runner/app/src/main.nra"
        );
        assert_eq!(clean_windows_target(r".\-bad.nra"), "./-bad.nra");
    }

    #[test]
    fn caps_pipe_reads_at_limit() {
        use std::io::Read;

        let oversized = io::repeat(b'x').take(1024);
        assert_eq!(read_capped_pipe(Some(oversized), 64).len(), 64);
        assert_eq!(read_capped_pipe::<io::Empty>(None, 64), "");
    }
}
