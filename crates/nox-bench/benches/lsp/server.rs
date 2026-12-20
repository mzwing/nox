use std::collections::VecDeque;
use std::io::{self, BufReader};
use std::path::Path;
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
use std::thread;
use std::time::{Duration, Instant};

use serde_json::{Value, json};

/// A message from the server, stamped when the reader thread finished reading it
pub(crate) struct Received {
    pub(crate) at: Instant,
    pub(crate) message: Value,
}

/// An LSP server process driven over stdio
pub(crate) struct Server {
    child: Child,
    stdin: Option<ChildStdin>,
    messages: Receiver<Received>,
    buffered: VecDeque<Received>,
    timeout: Duration,
    next_id: i64,
    reaped: bool,
}

impl Server {
    pub(crate) fn spawn(
        command: &[String],
        directory: &Path,
        cache_dir: &Path,
        timeout: Duration,
    ) -> io::Result<Self> {
        let mut child = Command::new(&command[0])
            .args(&command[1..])
            .current_dir(directory)
            .env("XDG_CACHE_HOME", cache_dir)
            .env("LOCALAPPDATA", cache_dir)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()?;
        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| io::Error::other("no stdin"))?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| io::Error::other("no stdout"))?;
        let (sender, messages) = mpsc::channel();
        thread::spawn(move || {
            let mut reader = BufReader::new(stdout);
            while let Ok(Some(message)) = read_frame(&mut reader) {
                if sender
                    .send(Received {
                        at: Instant::now(),
                        message,
                    })
                    .is_err()
                {
                    break;
                }
            }
        });
        Ok(Self {
            child,
            stdin: Some(stdin),
            messages,
            buffered: VecDeque::new(),
            timeout,
            next_id: 0,
            reaped: false,
        })
    }

    pub(crate) fn notify(&mut self, method: &str, params: &Value) -> io::Result<()> {
        self.write_messages(&[json!({ "jsonrpc": "2.0", "method": method, "params": params })])
    }

    pub(crate) fn request(&mut self, method: &str, params: &Value) -> io::Result<i64> {
        let id = self.take_id();
        self.write_messages(&[
            json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }),
        ])?;
        Ok(id)
    }

    pub(crate) fn request_batch(
        &mut self,
        method: &str,
        params: &Value,
        count: usize,
    ) -> io::Result<Vec<i64>> {
        let mut ids = Vec::with_capacity(count);
        let mut messages = Vec::with_capacity(count);
        for _ in 0..count {
            let id = self.take_id();
            ids.push(id);
            messages
                .push(json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }));
        }
        self.write_messages(&messages)?;
        Ok(ids)
    }

    const fn take_id(&mut self) -> i64 {
        self.next_id += 1;
        self.next_id
    }

    /// Reads messages until `wanted` accepts one, answering server-to-client requests on the way
    pub(crate) fn wait_for(
        &mut self,
        mut wanted: impl FnMut(&Received) -> bool,
    ) -> io::Result<Received> {
        if let Some(index) = self.buffered.iter().position(&mut wanted)
            && let Some(found) = self.buffered.remove(index)
        {
            return Ok(found);
        }
        let deadline = Instant::now() + self.timeout;
        loop {
            let received = self
                .messages
                .recv_timeout(deadline.saturating_duration_since(Instant::now()))
                .map_err(|error| match error {
                    RecvTimeoutError::Timeout => {
                        io::Error::new(io::ErrorKind::TimedOut, "server timed out")
                    }
                    RecvTimeoutError::Disconnected => io::Error::other("server closed its output"),
                })?;
            if let (Some(id), Some(method)) =
                (received.message.get("id"), received.message.get("method"))
            {
                let result = if method == "workspace/configuration" {
                    let items = received.message["params"]["items"]
                        .as_array()
                        .map_or(0, Vec::len);
                    Value::Array(vec![Value::Null; items])
                } else {
                    Value::Null
                };
                let id = id.clone();
                self.write_messages(&[json!({ "jsonrpc": "2.0", "id": id, "result": result })])?;
            } else if wanted(&received) {
                return Ok(received);
            } else {
                self.buffered.push_back(received);
            }
        }
    }

    pub(crate) fn wait_response(&mut self, id: i64) -> io::Result<Received> {
        self.wait_for(|received| {
            received.message.get("method").is_none() && received.message["id"] == id
        })
    }

    /// Shuts the server down and returns its peak resident set size in bytes
    pub(crate) fn shutdown(mut self) -> io::Result<u64> {
        let id = self.request("shutdown", &Value::Null)?;
        self.wait_response(id)?;
        self.notify("exit", &Value::Null)?;
        self.stdin.take();
        self.reap_peak_rss()
    }

    fn reap_peak_rss(&mut self) -> io::Result<u64> {
        #[cfg(not(unix))]
        self.child.wait()?;
        let peak = peak_rss(&self.child)?;
        self.reaped = true;
        Ok(peak)
    }

    fn write_messages(&mut self, messages: &[Value]) -> io::Result<()> {
        use std::io::Write;

        let mut bytes = Vec::new();
        for message in messages {
            let body = message.to_string();
            write!(bytes, "Content-Length: {}\r\n\r\n{body}", body.len())?;
        }
        let stdin = self
            .stdin
            .as_mut()
            .ok_or_else(|| io::Error::other("stdin closed"))?;
        stdin.write_all(&bytes)?;
        stdin.flush()
    }
}

impl Drop for Server {
    fn drop(&mut self) {
        if !self.reaped && self.child.kill().is_ok() {
            self.child.wait().ok();
        }
    }
}

fn read_frame(reader: &mut impl io::BufRead) -> io::Result<Option<Value>> {
    let mut length = None;
    let mut line = String::new();
    loop {
        line.clear();
        if reader.read_line(&mut line)? == 0 {
            return Ok(None);
        }
        let line = line.trim_end();
        if line.is_empty() {
            break;
        }
        if let Some(value) = line.strip_prefix("Content-Length: ") {
            length = value.parse().ok();
        }
    }
    let length = length.ok_or_else(|| io::Error::other("a frame without Content-Length"))?;
    let mut body = vec![0; length];
    reader.read_exact(&mut body)?;
    Ok(Some(serde_json::from_slice(&body)?))
}

#[cfg(unix)]
fn peak_rss(child: &Child) -> io::Result<u64> {
    let pid = libc::pid_t::try_from(child.id()).map_err(io::Error::other)?;
    let mut status = 0;
    let mut usage = std::mem::MaybeUninit::<libc::rusage>::zeroed();
    // SAFETY: pid is a child that std has not reaped, and both pointers are valid for writes
    if unsafe { libc::wait4(pid, &raw mut status, 0, usage.as_mut_ptr()) } < 0 {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: wait4 succeeded, so it filled usage
    let usage = unsafe { usage.assume_init() };
    let peak = u64::try_from(usage.ru_maxrss).map_err(io::Error::other)?;
    // ru_maxrss is in bytes on macOS and in KiB elsewhere
    Ok(if cfg!(target_os = "macos") {
        peak
    } else {
        peak * 1024
    })
}

#[cfg(windows)]
fn peak_rss(child: &Child) -> io::Result<u64> {
    use std::ffi::c_void;
    use std::mem::MaybeUninit;
    use std::os::windows::io::AsRawHandle;

    #[repr(C)]
    #[expect(dead_code, reason = "Win32 PROCESS_MEMORY_COUNTERS layout")]
    struct ProcessMemoryCounters {
        cb: u32,
        page_fault_count: u32,
        peak_working_set_size: usize,
        working_set_size: usize,
        quota_peak_paged_pool_usage: usize,
        quota_paged_pool_usage: usize,
        quota_peak_non_paged_pool_usage: usize,
        quota_non_paged_pool_usage: usize,
        pagefile_usage: usize,
        peak_pagefile_usage: usize,
    }

    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn K32GetProcessMemoryInfo(
            process: *mut c_void,
            ppsmem_counters: *mut ProcessMemoryCounters,
            cb: u32,
        ) -> i32;
    }

    let size = u32::try_from(size_of::<ProcessMemoryCounters>()).map_err(io::Error::other)?;
    let mut counters = MaybeUninit::<ProcessMemoryCounters>::zeroed();
    // SAFETY: child owns an open process handle, and counters points to size writable bytes
    let ok = unsafe { K32GetProcessMemoryInfo(child.as_raw_handle(), counters.as_mut_ptr(), size) };
    if ok == 0 {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: K32GetProcessMemoryInfo returned nonzero, so it initialized counters
    let counters = unsafe { counters.assume_init() };
    u64::try_from(counters.peak_working_set_size).map_err(io::Error::other)
}

#[cfg(not(any(unix, windows)))]
fn peak_rss(_child: &Child) -> io::Result<u64> {
    Ok(0)
}
