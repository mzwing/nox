use std::collections::VecDeque;
use std::sync::Arc;
use std::sync::atomic::{AtomicU8, Ordering};
use std::sync::nonpoison::{Condvar, Mutex};
use std::thread::{self, JoinHandle};

use crossbeam_channel::Sender;
use nox_db::Analysis;
use rustc_hash::FxHashMap;
use serde_json::Value;

use crate::diagnostics::DiagnosticsUpdate;
use crate::protocol::{self, CONTENT_MODIFIED, REQUEST_CANCELLED};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) struct ProbeKey {
    pub(crate) method: String,
    pub(crate) uri: String,
}

const CANCEL_NONE: u8 = 0;
const CANCEL_BY_CLIENT: u8 = 1;
const CANCEL_SUPERSEDED: u8 = 2;

pub(crate) struct CancelToken {
    pub(crate) analysis: Analysis,
    cancel_state: Arc<AtomicU8>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CancelReason {
    Cancelled,
    Superseded,
    ContentModified,
}

impl CancelToken {
    pub(crate) fn new(analysis: Analysis) -> Self {
        Self {
            analysis,
            cancel_state: Arc::new(AtomicU8::new(CANCEL_NONE)),
        }
    }

    pub(crate) fn check(&self) -> Result<(), CancelReason> {
        match self.cancel_state.load(Ordering::Acquire) {
            CANCEL_BY_CLIENT => return Err(CancelReason::Cancelled),
            CANCEL_SUPERSEDED => return Err(CancelReason::Superseded),
            _ => {}
        }
        if self.analysis.is_cancelled() {
            return Err(CancelReason::ContentModified);
        }
        Ok(())
    }
}

pub(crate) enum JobError {
    Cancel(CancelReason),
    Rpc { code: i32, message: String },
}

impl From<CancelReason> for JobError {
    fn from(reason: CancelReason) -> Self {
        Self::Cancel(reason)
    }
}

pub(crate) enum WorkerMessage {
    Response {
        id: Value,
        result: Value,
    },
    Error {
        id: Value,
        code: i32,
        message: String,
    },
    Diagnostics {
        revision: u64,
        updates: Vec<DiagnosticsUpdate>,
    },
}

pub(crate) type InteractiveFn = Box<dyn FnOnce(&CancelToken) -> Result<Value, JobError> + Send>;
type DiagnosticsFn = Box<dyn FnOnce(&Analysis) -> Option<Vec<DiagnosticsUpdate>> + Send>;

struct InteractiveJob {
    seq: u64,
    id: Value,
    id_key: String,
    probe_key: Option<ProbeKey>,
    analysis: Analysis,
    cancel_state: Arc<AtomicU8>,
    work: InteractiveFn,
}

struct DiagnosticsJob {
    generation: u64,
    analysis: Analysis,
    work: DiagnosticsFn,
}

struct SharedState {
    next_seq: u64,
    latest_diag_gen: u64,
    interactive: VecDeque<InteractiveJob>,
    pending_diagnostics: Option<DiagnosticsJob>,
    diagnostics_running: bool,
    active_flags: FxHashMap<String, Arc<AtomicU8>>,
    latest_probes: FxHashMap<ProbeKey, (u64, Arc<AtomicU8>)>,
    shutdown: bool,
}

pub(crate) struct Scheduler {
    shared: Arc<Mutex<SharedState>>,
    condvar: Arc<Condvar>,
    workers: Vec<JoinHandle<()>>,
}

impl Scheduler {
    pub(crate) fn new(tx: &Sender<WorkerMessage>) -> Self {
        let worker_count = thread::available_parallelism().map_or(4, |n| n.get().clamp(2, 8));
        let shared = Arc::new(Mutex::new(SharedState {
            next_seq: 1,
            latest_diag_gen: 0,
            interactive: VecDeque::new(),
            pending_diagnostics: None,
            diagnostics_running: false,
            active_flags: FxHashMap::default(),
            latest_probes: FxHashMap::default(),
            shutdown: false,
        }));
        let condvar = Arc::new(Condvar::new());
        let mut workers = Vec::with_capacity(worker_count);
        for index in 0..worker_count {
            let w_shared = Arc::clone(&shared);
            let w_condvar = Arc::clone(&condvar);
            let w_tx = tx.clone();
            if let Ok(handle) = thread::Builder::new()
                .name(format!("nox-worker-{index}"))
                .spawn(move || worker_loop(&w_shared, &w_condvar, &w_tx))
            {
                workers.push(handle);
            }
        }
        Self {
            shared,
            condvar,
            workers,
        }
    }

    pub(crate) fn submit_interactive(
        &self,
        id: Value,
        probe_key: Option<ProbeKey>,
        analysis: Analysis,
        work: InteractiveFn,
    ) -> Vec<WorkerMessage> {
        let mut immediate = Vec::new();
        let mut state = self.shared.lock();
        let seq = state.next_seq;
        state.next_seq += 1;

        let key = protocol::id_key(&id);
        let cancel_state = Arc::new(AtomicU8::new(CANCEL_NONE));

        if let Some(ref pkey) = probe_key {
            if let Some((_, prev_flag)) = state
                .latest_probes
                .insert(pkey.clone(), (seq, Arc::clone(&cancel_state)))
            {
                prev_flag.store(CANCEL_SUPERSEDED, Ordering::Release);
            }
            let mut idx = 0;
            while idx < state.interactive.len() {
                if state.interactive[idx].probe_key.as_ref() == Some(pkey)
                    && let Some(old) = state.interactive.remove(idx)
                {
                    old.cancel_state.store(CANCEL_SUPERSEDED, Ordering::Release);
                    state.active_flags.remove(&old.id_key);
                    immediate.push(cancel_message(old.id, CancelReason::Superseded));
                    continue;
                }
                idx += 1;
            }
        }

        state
            .active_flags
            .insert(key.clone(), Arc::clone(&cancel_state));
        state.interactive.push_back(InteractiveJob {
            seq,
            id,
            id_key: key,
            probe_key,
            analysis,
            cancel_state,
            work,
        });
        drop(state);
        self.condvar.notify_one();
        immediate
    }

    pub(crate) fn submit_diagnostics(&self, analysis: Analysis, work: DiagnosticsFn) {
        let mut state = self.shared.lock();
        state.latest_diag_gen += 1;
        state.pending_diagnostics = Some(DiagnosticsJob {
            generation: state.latest_diag_gen,
            analysis,
            work,
        });
        if !state.diagnostics_running {
            self.condvar.notify_one();
        }
    }

    pub(crate) fn cancel_request(&self, id: &Value) -> Option<WorkerMessage> {
        let key = protocol::id_key(id);
        let mut state = self.shared.lock();
        if let Some(pos) = state.interactive.iter().position(|job| job.id_key == key)
            && let Some(job) = state.interactive.remove(pos)
        {
            state.active_flags.remove(&job.id_key);
            drop(state);
            job.cancel_state.store(CANCEL_BY_CLIENT, Ordering::Release);
            return Some(cancel_message(job.id, CancelReason::Cancelled));
        }
        let active_flag = state.active_flags.get(&key).cloned();
        drop(state);
        if let Some(flag) = active_flag {
            flag.store(CANCEL_BY_CLIENT, Ordering::Release);
        }
        None
    }

    pub(crate) fn clear_uri(&self, uri: &str) {
        let mut state = self.shared.lock();
        state.latest_probes.retain(|pkey, _| pkey.uri != uri);
    }

    pub(crate) fn cancel_all(&self) {
        let mut state = self.shared.lock();
        state.interactive.clear();
        state.pending_diagnostics = None;
        for flag in state.active_flags.values() {
            flag.store(CANCEL_BY_CLIENT, Ordering::Release);
        }
    }
}

impl Drop for Scheduler {
    fn drop(&mut self) {
        let mut state = self.shared.lock();
        state.shutdown = true;
        state.interactive.clear();
        state.pending_diagnostics = None;
        for flag in state.active_flags.values() {
            flag.store(CANCEL_BY_CLIENT, Ordering::Release);
        }
        drop(state);
        self.condvar.notify_all();
        for handle in self.workers.drain(..) {
            drop(handle.join());
        }
    }
}

enum NextWork {
    Interactive(InteractiveJob),
    Diagnostics(DiagnosticsJob),
}

fn worker_loop(
    shared: &Arc<Mutex<SharedState>>,
    condvar: &Arc<Condvar>,
    tx: &Sender<WorkerMessage>,
) {
    loop {
        let work = {
            let mut state = shared.lock();
            loop {
                if state.shutdown {
                    drop(state);
                    return;
                }
                if let Some(job) = state.interactive.pop_front() {
                    drop(state);
                    break NextWork::Interactive(job);
                }
                if !state.diagnostics_running
                    && let Some(diag_job) = state.pending_diagnostics.take()
                {
                    state.diagnostics_running = true;
                    drop(state);
                    break NextWork::Diagnostics(diag_job);
                }
                condvar.wait(&mut state);
            }
        };

        match work {
            NextWork::Interactive(job) => run_interactive(shared, tx, job),
            NextWork::Diagnostics(job) => run_diagnostics(shared, condvar, tx, job),
        }
    }
}

fn run_interactive(shared: &Mutex<SharedState>, tx: &Sender<WorkerMessage>, job: InteractiveJob) {
    let token = CancelToken {
        analysis: job.analysis,
        cancel_state: job.cancel_state,
    };

    let outcome = match check_job_active(shared, &token, job.probe_key.as_ref(), job.seq) {
        Err(reason) => Err(JobError::Cancel(reason)),
        Ok(()) => (job.work)(&token),
    };

    let final_outcome = match outcome {
        Ok(val) => match check_job_active(shared, &token, job.probe_key.as_ref(), job.seq) {
            Ok(()) => Ok(val),
            Err(reason) => Err(JobError::Cancel(reason)),
        },
        Err(err) => Err(err),
    };

    shared.lock().active_flags.remove(&job.id_key);

    let msg = match final_outcome {
        Ok(result) => WorkerMessage::Response { id: job.id, result },
        Err(JobError::Cancel(reason)) => cancel_message(job.id, reason),
        Err(JobError::Rpc { code, message }) => WorkerMessage::Error {
            id: job.id,
            code,
            message,
        },
    };
    drop(tx.send(msg));
}

fn run_diagnostics(
    shared: &Mutex<SharedState>,
    condvar: &Condvar,
    tx: &Sender<WorkerMessage>,
    job: DiagnosticsJob,
) {
    let revision = job.analysis.revision();
    let result = if job.analysis.is_cancelled() {
        None
    } else {
        (job.work)(&job.analysis)
    };

    let still_latest = {
        let mut state = shared.lock();
        state.diagnostics_running = false;
        condvar.notify_one();
        job.generation == state.latest_diag_gen
    };

    if still_latest && let Some(updates) = result {
        drop(tx.send(WorkerMessage::Diagnostics { revision, updates }));
    }
}

fn check_job_active(
    shared: &Mutex<SharedState>,
    token: &CancelToken,
    probe_key: Option<&ProbeKey>,
    seq: u64,
) -> Result<(), CancelReason> {
    token.check()?;
    if let Some(pkey) = probe_key
        && shared.lock().latest_probes.get(pkey).map(|(s, _)| *s) != Some(seq)
    {
        return Err(CancelReason::Superseded);
    }
    Ok(())
}

pub(crate) fn cancel_message(id: Value, reason: CancelReason) -> WorkerMessage {
    let (code, message) = match reason {
        CancelReason::Cancelled => (REQUEST_CANCELLED, "request cancelled"),
        CancelReason::Superseded => (REQUEST_CANCELLED, "superseded by newer request"),
        CancelReason::ContentModified => (CONTENT_MODIFIED, "the content was modified"),
    };
    WorkerMessage::Error {
        id,
        code,
        message: message.to_owned(),
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Barrier;
    use std::time::Duration;

    use nox_db::AnalysisHost;

    use super::*;

    #[test]
    fn edit_cancels_in_flight_snapshot_with_content_modified() {
        let mut host = AnalysisHost::new();
        host.open_document("file:///a.nra", 1, "function f() {}");
        let snap = host.snapshot();

        let (tx, rx) = crossbeam_channel::unbounded();
        let scheduler = Scheduler::new(&tx);

        let started = Arc::new(Barrier::new(2));
        let proceed = Arc::new(Barrier::new(2));
        let started_w = Arc::clone(&started);
        let proceed_w = Arc::clone(&proceed);

        let cancelled = scheduler.submit_interactive(
            Value::from(1),
            None,
            snap,
            Box::new(move |token| {
                started_w.wait();
                proceed_w.wait();
                token.check()?;
                Ok(Value::Null)
            }),
        );
        assert!(cancelled.is_empty(), "single task should not be superseded");

        started.wait();
        host.change_document("file:///a.nra", 2, "function f() { 1 }");
        proceed.wait();

        match rx
            .recv_timeout(Duration::from_secs(2))
            .expect("worker reply")
        {
            WorkerMessage::Error { id, code, .. } => {
                assert_eq!(id, Value::from(1));
                assert_eq!(code, CONTENT_MODIFIED);
            }
            WorkerMessage::Response { .. } | WorkerMessage::Diagnostics { .. } => {
                panic!("expected ContentModified error");
            }
        }
    }

    #[test]
    fn newer_probe_for_same_method_and_doc_supersedes_queued_probe() {
        let mut host = AnalysisHost::new();
        host.open_document("file:///a.nra", 1, "function f() {}");
        let snap = host.snapshot();

        let (tx, rx) = crossbeam_channel::unbounded();
        let scheduler = Scheduler::new(&tx);
        let key = ProbeKey {
            method: "textDocument/hover".to_owned(),
            uri: "file:///a.nra".to_owned(),
        };

        // Hold worker pool briefly while queueing 2 probes on the same key
        let mut immediate = Vec::new();
        for id in 1..=3 {
            immediate.extend(scheduler.submit_interactive(
                Value::from(id),
                Some(key.clone()),
                snap.clone(),
                Box::new(move |token| {
                    thread::sleep(Duration::from_millis(30));
                    token.check()?;
                    Ok(Value::from(id))
                }),
            ));
        }

        let mut replies = Vec::new();
        for msg in immediate {
            replies.push(msg);
        }
        while replies.len() < 3 {
            replies.push(rx.recv_timeout(Duration::from_secs(3)).expect("reply"));
        }

        let mut winner = None;
        let mut cancelled_count = 0_usize;
        for msg in replies {
            match msg {
                WorkerMessage::Response { id, result } => {
                    winner = Some((id, result));
                }
                WorkerMessage::Error { code, .. } => {
                    assert_eq!(code, REQUEST_CANCELLED);
                    cancelled_count += 1;
                }
                WorkerMessage::Diagnostics { .. } => panic!("unexpected diagnostics"),
            }
        }
        assert_eq!(winner, Some((Value::from(3), Value::from(3))));
        assert_eq!(cancelled_count, 2);
    }

    #[test]
    fn interactive_runs_ahead_of_diagnostics() {
        let mut host = AnalysisHost::new();
        host.open_document("file:///a.nra", 1, "function f() {}");
        let snap = host.snapshot();

        let (tx, rx) = crossbeam_channel::unbounded();
        let scheduler = Scheduler::new(&tx);

        let diag_gate = Arc::new(Barrier::new(2));
        let diag_gate_w = Arc::clone(&diag_gate);
        scheduler.submit_diagnostics(
            snap.clone(),
            Box::new(move |_| {
                diag_gate_w.wait();
                Some(Vec::new())
            }),
        );

        let cancelled = scheduler.submit_interactive(
            Value::from(42),
            None,
            snap,
            Box::new(|_| Ok(Value::String("hover".to_owned()))),
        );
        assert!(cancelled.is_empty(), "interactive job should stay queued");

        // Even while diagnostics is blocked on diag_gate, interactive completes immediately
        let first = rx
            .recv_timeout(Duration::from_secs(2))
            .expect("interactive should not wait behind diagnostics");
        match first {
            WorkerMessage::Response { id, result } => {
                assert_eq!(id, Value::from(42));
                assert_eq!(result, Value::String("hover".to_owned()));
            }
            _ => panic!("expected interactive response first"),
        }

        diag_gate.wait();
        let second = rx
            .recv_timeout(Duration::from_secs(2))
            .expect("diagnostics should finish once unblocked");
        assert!(matches!(second, WorkerMessage::Diagnostics { .. }));
    }

    #[test]
    fn cancel_request_aborts_in_flight_job() {
        let mut host = AnalysisHost::new();
        host.open_document("file:///a.nra", 1, "function f() {}");
        let snap = host.snapshot();

        let (tx, rx) = crossbeam_channel::unbounded();
        let scheduler = Scheduler::new(&tx);

        let started = Arc::new(Barrier::new(2));
        let started_w = Arc::clone(&started);
        let cancelled = scheduler.submit_interactive(
            Value::from(7),
            None,
            snap,
            Box::new(move |token| {
                started_w.wait();
                while token.check().is_ok() {
                    thread::sleep(Duration::from_millis(5));
                }
                token.check()?;
                Ok(Value::Null)
            }),
        );
        assert!(cancelled.is_empty(), "single job starts uncancelled");

        started.wait();
        assert!(
            scheduler.cancel_request(&Value::from(7)).is_none(),
            "in-flight job cancels asynchronously via token"
        );

        match rx
            .recv_timeout(Duration::from_secs(2))
            .expect("cancel reply")
        {
            WorkerMessage::Error { id, code, .. } => {
                assert_eq!(id, Value::from(7));
                assert_eq!(code, REQUEST_CANCELLED);
            }
            _ => panic!("expected RequestCancelled error"),
        }
    }
}
