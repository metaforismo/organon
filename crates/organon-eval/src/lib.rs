//! Agent-Native RLVR Verifier:
//!   - Layer 1: Hardened `lexer_gate::scan_lean_strict` (comment/string/char-aware)
//!   - Layer 2: BLAKE3 content-addressed proof cache (`O(1)` repeated rollouts)
//!   - Layer 3: Persistent warm `OrganonDaemon` in-memory evaluator (`< 40 ms` per rollout,
//!     `trustLevel := 0`, `loadExts := false`, `Kernel.isDefEq`, full transitive axiom audit)
//!   - Layer 4: Semantic Mutation Testing (`generate_semantic_mutants`) against vacuous AI proofs
//!   - Compact `< 180` token diagnostics with actionable `repair_hint`s for autonomous agents.

pub mod lexer_gate;

use blake3::Hasher;
use lexer_gate::scan_lean_strict;
use num_bigint::BigInt;
use num_rational::BigRational;
use organon_ir::ScientificModel;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

/// Hard resource & DoS guardrails enforced by the Rust supervisor BEFORE and DURING
/// in-memory Lean 4 evaluation (prevents OOM, parser stack overflow, and hangs in multi-tenant RLVR).
#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
pub struct RuntimeLimits {
    /// Maximum UTF-8 byte length of a candidate Lean proof (default: 256 KiB).
    pub max_candidate_bytes: usize,
    /// Maximum delimiter nesting depth `(`, `[`, `{` outside comments/strings (default: 128).
    pub max_ast_depth: usize,
    /// Per-request watchdog timeout in milliseconds before killing & respawning the worker (default: 15,000 ms).
    pub eval_timeout_ms: u64,
}

impl Default for RuntimeLimits {
    fn default() -> Self {
        Self {
            max_candidate_bytes: 256 * 1024,
            max_ast_depth: 128,
            eval_timeout_ms: 15_000,
        }
    }
}

/// Fast O(n) pre-Lean DoS guardrail checking byte size and delimiter nesting depth
/// (respecting `--` line comments, nested `/- ... -/` block comments, char literals,
/// raw strings `r#"..."#`, quoted strings, and Unicode angle brackets `⟨...⟩`).
pub fn check_resource_limits(source: &str, limits: &RuntimeLimits) -> Option<String> {
    if source.len() > limits.max_candidate_bytes {
        return Some(format!(
            "CANDIDATE_TOO_LARGE: {} bytes exceeds limit {} bytes",
            source.len(),
            limits.max_candidate_bytes
        ));
    }
    let bytes = source.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    let mut depth = 0usize;
    let mut max_depth = 0usize;
    let mut block_comment = 0usize;
    let mut in_string = false;
    let mut prev_was_ident = false;

    while i < n {
        let b = bytes[i];
        if block_comment > 0 {
            if b == b'/' && i + 1 < n && bytes[i + 1] == b'-' {
                block_comment += 1;
                i += 2;
                continue;
            }
            if b == b'-' && i + 1 < n && bytes[i + 1] == b'/' {
                block_comment -= 1;
                i += 2;
                continue;
            }
            i += 1;
            continue;
        }
        if in_string {
            if b == b'\\' && i + 1 < n {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_string = false;
            }
            i += 1;
            continue;
        }
        if b == b'-' && i + 1 < n && bytes[i + 1] == b'-' {
            while i < n && bytes[i] != b'\n' {
                i += 1;
            }
            prev_was_ident = false;
            continue;
        }
        if b == b'/' && i + 1 < n && bytes[i + 1] == b'-' {
            block_comment = 1;
            i += 2;
            prev_was_ident = false;
            continue;
        }
        // Char literal `'x'`, `'"'`, `'\''` (only when not an identifier prime suffix)
        if b == b'\'' && !prev_was_ident {
            i += 1;
            if i < n && bytes[i] == b'\\' {
                i += 1;
                if i < n && bytes[i] != b'\n' {
                    i += source[i..]
                        .chars()
                        .next()
                        .map(|c| c.len_utf8())
                        .unwrap_or(1);
                }
                while i < n && bytes[i] != b'\'' && bytes[i] != b'\n' {
                    i += 1;
                }
            } else if i < n && bytes[i] != b'\n' {
                i += source[i..]
                    .chars()
                    .next()
                    .map(|c| c.len_utf8())
                    .unwrap_or(1);
            }
            if i < n && bytes[i] == b'\'' {
                i += 1;
            }
            prev_was_ident = false;
            continue;
        }
        // Raw string literal `r#"..."#` (cap hash count to prevent O(n^2) scan DoS)
        if b == b'r' && !prev_was_ident && i + 1 < n && bytes[i + 1] == b'#' {
            let mut hashes = 0usize;
            let mut k = i + 1;
            while k < n && bytes[k] == b'#' {
                hashes += 1;
                k += 1;
                if hashes > 64 {
                    return Some("MAX_RAW_STRING_HASHES_EXCEEDED: > 64 '#' delimiters".to_string());
                }
            }
            if k < n && bytes[k] == b'"' {
                i = k + 1;
                while i < n {
                    if bytes[i] == b'"' {
                        let mut c = 0usize;
                        while c < hashes && i + 1 + c < n && bytes[i + 1 + c] == b'#' {
                            c += 1;
                        }
                        if c == hashes {
                            i += 1 + hashes;
                            break;
                        }
                    }
                    i += 1;
                }
                prev_was_ident = false;
                continue;
            }
        }
        if b == b'"' {
            in_string = true;
            i += 1;
            prev_was_ident = false;
            continue;
        }
        // Unicode angle brackets `⟨` (E2 9F A8) and `⟩` (E2 9F A9) or ASCII `(`, `[`, `{`
        let (is_open, is_close, step) =
            if b == 0xE2 && i + 2 < n && bytes[i + 1] == 0x9F && bytes[i + 2] == 0xA8 {
                (true, false, 3usize)
            } else if b == 0xE2 && i + 2 < n && bytes[i + 1] == 0x9F && bytes[i + 2] == 0xA9 {
                (false, true, 3usize)
            } else if matches!(b, b'(' | b'[' | b'{') {
                (true, false, 1usize)
            } else if matches!(b, b')' | b']' | b'}') {
                (false, true, 1usize)
            } else {
                (false, false, 1usize)
            };
        if is_open {
            depth += 1;
            if depth > max_depth {
                max_depth = depth;
                if max_depth > limits.max_ast_depth {
                    return Some(format!(
                        "MAX_AST_DEPTH_EXCEEDED: delimiter nesting depth {} exceeds limit {}",
                        max_depth, limits.max_ast_depth
                    ));
                }
            }
            prev_was_ident = false;
        } else if is_close {
            depth = depth.saturating_sub(1);
            prev_was_ident = false;
        } else {
            prev_was_ident = b.is_ascii_alphanumeric() || b == b'_' || b == b'\'';
        }
        i += step;
    }
    None
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AgentVerifyRequest {
    pub task_id: String,
    pub locked_spec_module: String,
    pub locked_target_prop: String,
    pub candidate_lean: String,
    pub candidate_solution_name: String,
    pub max_heartbeats: u32,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CompactDiagnostic {
    pub line: Option<u32>,
    pub col: Option<u32>,
    pub error_kind: String,
    pub message: String,
    pub repair_hint: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AgentVerifyResponse {
    pub status: String, // VERIFIED | REJECTED_LEXER | COMPILE_ERROR | AUDIT_REJECTED | DAEMON_ERROR
    pub reward: f64,
    pub cached: bool,
    pub latency_ms: u64,
    pub proof_hash: String,
    pub axioms_used: Vec<String>,
    pub diagnostics: Vec<CompactDiagnostic>,
}

#[derive(Deserialize)]
struct DaemonJsonResp {
    ok: bool,
    status: String,
    #[serde(default)]
    axioms: Vec<String>,
    #[serde(default)]
    violations: Vec<String>,
    #[serde(default)]
    errors: Vec<String>,
}

/// Persistent warm `organon-daemon` child process holding `OrganonKernel + LockedSpec` in RAM,
/// supervised with a dedicated reader thread for per-request watchdog timeouts & OOM crash recovery.
pub struct WarmDaemonHandle {
    child: Child,
    stdin: ChildStdin,
    rx: Receiver<Result<String, String>>,
}

#[derive(Debug)]
pub enum DaemonEvalError {
    Timeout(String),
    Crashed(String),
    Io(String),
}

impl WarmDaemonHandle {
    pub fn spawn(
        lean_workspace: &Path,
        daemon_bin: &Path,
        locked_spec_module: &str,
        locked_target_prop: &str,
        max_heartbeats: u32,
    ) -> Result<Self, String> {
        let mut child = Command::new("lake")
            .current_dir(lean_workspace)
            .args([
                "env",
                daemon_bin.to_str().ok_or("Invalid daemon path")?,
                locked_spec_module,
                locked_target_prop,
                &max_heartbeats.to_string(),
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| format!("Failed to spawn organon-daemon: {}", e))?;

        let stdin = child.stdin.take().ok_or("No stdin pipe")?;
        let stdout_raw = child.stdout.take().ok_or("No stdout pipe")?;
        // Drain stderr in a dedicated fixed-buffer thread so verbose Lean diagnostics
        // can NEVER fill the 64 KiB OS pipe buffer or allocate unbounded heap.
        if let Some(mut stderr_raw) = child.stderr.take() {
            thread::spawn(move || {
                let mut sink = [0u8; 4096];
                while let Ok(n) = stderr_raw.read(&mut sink) {
                    if n == 0 {
                        break;
                    }
                }
            });
        }
        let (tx, rx) = mpsc::channel::<Result<String, String>>();
        thread::spawn(move || {
            const MAX_DAEMON_LINE_BYTES: usize = 1024 * 1024;
            let mut reader = BufReader::new(stdout_raw);
            loop {
                let mut buf = Vec::new();
                match (&mut reader)
                    .take((MAX_DAEMON_LINE_BYTES + 1) as u64)
                    .read_until(b'\n', &mut buf)
                {
                    Ok(0) => {
                        let _ = tx.send(Err("DAEMON_EOF_OR_OOM_KILLED".to_string()));
                        break;
                    }
                    Ok(n) if n > MAX_DAEMON_LINE_BYTES => {
                        let _ = tx.send(Err("DAEMON_RESPONSE_TOO_LARGE".to_string()));
                        break;
                    }
                    Ok(_) => match String::from_utf8(buf) {
                        Ok(line) => {
                            if tx.send(Ok(line)).is_err() {
                                break;
                            }
                        }
                        Err(e) => {
                            let _ = tx.send(Err(format!("Daemon non-UTF8 output: {}", e)));
                            break;
                        }
                    },
                    Err(e) => {
                        let _ = tx.send(Err(format!("Daemon read error: {}", e)));
                        break;
                    }
                }
            }
        });

        let ready_line = rx
            .recv_timeout(Duration::from_secs(30))
            .map_err(|e| format!("Daemon readiness timeout/disconnect: {:?}", e))?
            .map_err(|e| format!("Failed reading daemon readiness line: {}", e))?;

        if !ready_line.contains("\"ready\":true") {
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!(
                "Daemon failed to become ready: {}",
                ready_line.trim()
            ));
        }
        Ok(Self { child, stdin, rx })
    }

    pub fn eval_with_timeout(
        &mut self,
        solution_name: &str,
        lean_code: &str,
        timeout: Duration,
    ) -> Result<String, DaemonEvalError> {
        let req = serde_json::json!({
            "solution": solution_name,
            "lean_code": lean_code,
        });
        if let Err(e) = writeln!(self.stdin, "{}", req).and_then(|_| self.stdin.flush()) {
            return Err(DaemonEvalError::Crashed(format!(
                "Daemon stdin broken (worker crashed/OOM): {}",
                e
            )));
        }
        match self.rx.recv_timeout(timeout) {
            Ok(Ok(line)) => Ok(line),
            Ok(Err(e)) => Err(DaemonEvalError::Crashed(e)),
            Err(RecvTimeoutError::Timeout) => {
                let _ = self.child.kill();
                let _ = self.child.wait();
                Err(DaemonEvalError::Timeout(format!(
                    "WATCHDOG_TIMEOUT: worker exceeded {} ms",
                    timeout.as_millis()
                )))
            }
            Err(RecvTimeoutError::Disconnected) => Err(DaemonEvalError::Crashed(
                "DAEMON_DISCONNECTED_OOM_OR_SIGKILL".to_string(),
            )),
        }
    }

    pub fn eval(&mut self, solution_name: &str, lean_code: &str) -> Result<String, String> {
        self.eval_with_timeout(solution_name, lean_code, Duration::from_secs(15))
            .map_err(|e| format!("{:?}", e))
    }

    /// Force-kill the underlying OS process (used by chaos tests & watchdog recovery).
    pub fn force_kill(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl Drop for WarmDaemonHandle {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

const MAX_CACHE_ENTRIES: usize = 10_000;

type DaemonKey = (String, String, u32);
type DaemonPoolMap = Arc<Mutex<HashMap<DaemonKey, Arc<Mutex<WarmDaemonHandle>>>>>;

/// Agent-Native verification runtime with 3-layer security, resource limits, watchdog auto-respawn,
/// warm daemon reuse, and BLAKE3 caching.
pub struct OrganonAgentRuntime {
    pub lean_workspace: PathBuf,
    pub daemon_bin_path: PathBuf,
    pub tcb_hash: String,
    pub limits: RuntimeLimits,
    cache: Arc<Mutex<HashMap<String, AgentVerifyResponse>>>,
    daemons: DaemonPoolMap,
}

impl OrganonAgentRuntime {
    pub fn new(lean_workspace: PathBuf, daemon_bin_path: PathBuf, tcb_hash: String) -> Self {
        Self::with_limits(
            lean_workspace,
            daemon_bin_path,
            tcb_hash,
            RuntimeLimits::default(),
        )
    }

    pub fn with_limits(
        lean_workspace: PathBuf,
        daemon_bin_path: PathBuf,
        tcb_hash: String,
        limits: RuntimeLimits,
    ) -> Self {
        Self {
            lean_workspace,
            daemon_bin_path,
            tcb_hash,
            limits,
            cache: Arc::new(Mutex::new(HashMap::new())),
            daemons: Arc::new(Mutex::new(HashMap::new())),
        }
    }

    /// Simulate unexpected worker SIGKILL/OOM (used by chaos tests to prove transparent respawn).
    pub fn kill_active_daemons_for_chaos_test(&self) {
        let handles: Vec<Arc<Mutex<WarmDaemonHandle>>> = {
            let map = self.daemons.lock().unwrap_or_else(|e| e.into_inner());
            map.values().cloned().collect()
        };
        for h_arc in handles {
            let mut h = h_arc.lock().unwrap_or_else(|e| e.into_inner());
            h.force_kill();
        }
    }

    pub fn compute_cache_key(&self, req: &AgentVerifyRequest) -> String {
        fn update_lp(h: &mut Hasher, bytes: &[u8]) {
            h.update(&(bytes.len() as u64).to_le_bytes());
            h.update(bytes);
        }
        let mut h = Hasher::new();
        h.update(b"organon-eval-v2");
        update_lp(&mut h, self.tcb_hash.as_bytes());
        update_lp(&mut h, req.locked_spec_module.as_bytes());
        update_lp(&mut h, req.locked_target_prop.as_bytes());
        update_lp(&mut h, req.candidate_solution_name.as_bytes());
        h.update(&req.max_heartbeats.to_le_bytes());
        update_lp(&mut h, req.candidate_lean.as_bytes());
        h.finalize().to_hex().to_string()
    }

    /// Evaluate a candidate proof through Layer 0 (resource/DoS limits) -> Layer 1 (lexer_gate)
    /// -> Layer 2 (BLAKE3 cache) -> Layer 3 (warm in-memory `OrganonDaemon` with watchdog + auto-respawn).
    pub fn verify_candidate(&self, req: &AgentVerifyRequest) -> AgentVerifyResponse {
        let start = Instant::now();

        // Layer 0: Fast O(1)/O(n) DoS / memory-bomb / AST-depth guardrail BEFORE hashing or touching Lean
        if req.max_heartbeats == 0 {
            return AgentVerifyResponse {
                status: "RESOURCE_EXCEEDED".to_string(),
                reward: 0.0,
                cached: false,
                latency_ms: start.elapsed().as_millis() as u64,
                proof_hash: "rejected:invalid_heartbeats".to_string(),
                axioms_used: Vec::new(),
                diagnostics: vec![CompactDiagnostic {
                    line: None,
                    col: None,
                    error_kind: "INVALID_HEARTBEATS".to_string(),
                    message: "max_heartbeats must be > 0 (0 disables heartbeat limits)".to_string(),
                    repair_hint: "Set max_heartbeats to a positive value such as 200000."
                        .to_string(),
                }],
            };
        }
        if req.candidate_solution_name.is_empty() || req.candidate_solution_name.len() > 256 {
            return AgentVerifyResponse {
                status: "RESOURCE_EXCEEDED".to_string(),
                reward: 0.0,
                cached: false,
                latency_ms: start.elapsed().as_millis() as u64,
                proof_hash: "rejected:invalid_solution_name".to_string(),
                axioms_used: Vec::new(),
                diagnostics: vec![CompactDiagnostic {
                    line: None,
                    col: None,
                    error_kind: "INVALID_SOLUTION_NAME".to_string(),
                    message: "candidate_solution_name must be 1..=256 bytes".to_string(),
                    repair_hint: "Provide a concise identifier such as `solution`.".to_string(),
                }],
            };
        }
        if let Some(limit_msg) = check_resource_limits(&req.candidate_lean, &self.limits) {
            return AgentVerifyResponse {
                status: "RESOURCE_EXCEEDED".to_string(),
                reward: 0.0,
                cached: false,
                latency_ms: start.elapsed().as_millis() as u64,
                proof_hash: "rejected:resource_limit".to_string(),
                axioms_used: Vec::new(),
                diagnostics: vec![CompactDiagnostic {
                    line: None,
                    col: None,
                    error_kind: "RESOURCE_LIMIT_EXCEEDED".to_string(),
                    message: limit_msg,
                    repair_hint:
                        "Keep candidate proof concise (< 256 KiB, nesting depth <= 128) using OrganonKernel lemmas."
                            .to_string(),
                }],
            };
        }

        let key = self.compute_cache_key(req);

        // Layer 1: Hardened Lexer Gate BEFORE touching Lean or cache
        let lex_viols = scan_lean_strict(&req.candidate_lean);
        if !lex_viols.is_empty() {
            return AgentVerifyResponse {
                status: "REJECTED_LEXER".to_string(),
                reward: 0.0,
                cached: false,
                latency_ms: start.elapsed().as_millis() as u64,
                proof_hash: key,
                axioms_used: Vec::new(),
                diagnostics: lex_viols
                    .into_iter()
                    .take(4)
                    .map(|v| CompactDiagnostic {
                        line: Some(v.line as u32),
                        col: None,
                        error_kind: "SECURITY_LEXER_VIOLATION".to_string(),
                        message: format!("Forbidden token `{}`: {}", v.token, v.reason),
                        repair_hint:
                            "Remove forbidden tactics/axioms/commands; emit pure OrganonKernel proofs."
                                .to_string(),
                    })
                    .collect(),
            };
        }

        // Layer 2: BLAKE3 content-addressed proof cache
        if let Some(mut hit) = self
            .cache
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .get(&key)
            .cloned()
        {
            hit.cached = true;
            hit.latency_ms = start.elapsed().as_millis() as u64;
            return hit;
        }

        // Layer 3: Persistent warm in-memory OrganonDaemon with per-spec handle locking
        // (never holds global map lock across spawn or eval) + watchdog + auto-respawn.
        let daemon_key = (
            req.locked_spec_module.clone(),
            req.locked_target_prop.clone(),
            req.max_heartbeats,
        );
        let timeout = Duration::from_millis(self.limits.eval_timeout_ms);

        let existing_handle = {
            let map = self.daemons.lock().unwrap_or_else(|e| e.into_inner());
            map.get(&daemon_key).cloned()
        };
        let (handle_arc, was_reused) = match existing_handle {
            Some(h) => (h, true),
            None => match WarmDaemonHandle::spawn(
                &self.lean_workspace,
                &self.daemon_bin_path,
                &req.locked_spec_module,
                &req.locked_target_prop,
                req.max_heartbeats,
            ) {
                Ok(fresh) => {
                    let fresh_arc = Arc::new(Mutex::new(fresh));
                    let mut map = self.daemons.lock().unwrap_or_else(|e| e.into_inner());
                    let entry = map
                        .entry(daemon_key.clone())
                        .or_insert_with(|| fresh_arc.clone())
                        .clone();
                    (entry, false)
                }
                Err(e) => {
                    return AgentVerifyResponse {
                        status: "DAEMON_ERROR".to_string(),
                        reward: 0.0,
                        cached: false,
                        latency_ms: start.elapsed().as_millis() as u64,
                        proof_hash: key,
                        axioms_used: Vec::new(),
                        diagnostics: vec![CompactDiagnostic {
                            line: None,
                            col: None,
                            error_kind: "DAEMON_SPAWN_ERROR".to_string(),
                            message: e,
                            repair_hint:
                                "Run `cd lean && lake build OrganonKernel OrganonDaemon` first."
                                    .to_string(),
                        }],
                    };
                }
            },
        };

        let mut raw_resp = {
            let mut h = handle_arc.lock().unwrap_or_else(|e| e.into_inner());
            h.eval_with_timeout(&req.candidate_solution_name, &req.candidate_lean, timeout)
        };

        if matches!(raw_resp, Err(DaemonEvalError::Crashed(_))) {
            // Remove dead handle from pool
            {
                let mut map = self.daemons.lock().unwrap_or_else(|e| e.into_inner());
                if map
                    .get(&daemon_key)
                    .map(|cur| Arc::ptr_eq(cur, &handle_arc))
                    .unwrap_or(false)
                {
                    map.remove(&daemon_key);
                }
            }
            // Only retry once if the crashed handle was a previously reused idle worker
            // (so prior idle SIGKILL/OOM recovers transparently without re-running crash bombs).
            if was_reused {
                if let Ok(fresh) = WarmDaemonHandle::spawn(
                    &self.lean_workspace,
                    &self.daemon_bin_path,
                    &req.locked_spec_module,
                    &req.locked_target_prop,
                    req.max_heartbeats,
                ) {
                    let fresh_arc = Arc::new(Mutex::new(fresh));
                    let entry_arc = {
                        let mut map = self.daemons.lock().unwrap_or_else(|e| e.into_inner());
                        map.entry(daemon_key.clone())
                            .or_insert_with(|| fresh_arc.clone())
                            .clone()
                    };
                    let retry = {
                        let mut h = entry_arc.lock().unwrap_or_else(|e| e.into_inner());
                        h.eval_with_timeout(
                            &req.candidate_solution_name,
                            &req.candidate_lean,
                            timeout,
                        )
                    };
                    if retry.is_err() {
                        let mut map = self.daemons.lock().unwrap_or_else(|e| e.into_inner());
                        if map
                            .get(&daemon_key)
                            .map(|cur| Arc::ptr_eq(cur, &entry_arc))
                            .unwrap_or(false)
                        {
                            map.remove(&daemon_key);
                        }
                    }
                    raw_resp = retry;
                }
            }
        } else if matches!(raw_resp, Err(DaemonEvalError::Timeout(_))) {
            let mut map = self.daemons.lock().unwrap_or_else(|e| e.into_inner());
            if map
                .get(&daemon_key)
                .map(|cur| Arc::ptr_eq(cur, &handle_arc))
                .unwrap_or(false)
            {
                map.remove(&daemon_key);
            }
        }

        let mut should_cache = true;
        let response = match raw_resp {
            Err(DaemonEvalError::Timeout(err)) | Err(DaemonEvalError::Crashed(err)) => {
                should_cache = false;
                AgentVerifyResponse {
                    status: "RESOURCE_EXCEEDED".to_string(),
                    reward: 0.0,
                    cached: false,
                    latency_ms: start.elapsed().as_millis() as u64,
                    proof_hash: key.clone(),
                    axioms_used: Vec::new(),
                    diagnostics: vec![CompactDiagnostic {
                        line: None,
                        col: None,
                        error_kind: "WORKER_RESOURCE_EXCEEDED".to_string(),
                        message: err,
                        repair_hint:
                            "Proof exceeded time/memory limits or crashed the worker; worker has been auto-respawned cleanly."
                                .to_string(),
                    }],
                }
            }
            Err(DaemonEvalError::Io(err)) => {
                should_cache = false;
                AgentVerifyResponse {
                    status: "DAEMON_ERROR".to_string(),
                    reward: 0.0,
                    cached: false,
                    latency_ms: start.elapsed().as_millis() as u64,
                    proof_hash: key.clone(),
                    axioms_used: Vec::new(),
                    diagnostics: vec![CompactDiagnostic {
                        line: None,
                        col: None,
                        error_kind: "DAEMON_SPAWN_ERROR".to_string(),
                        message: err,
                        repair_hint:
                            "Run `cd lean && lake build OrganonKernel OrganonDaemon` first."
                                .to_string(),
                    }],
                }
            }
            Ok(line) => match serde_json::from_str::<DaemonJsonResp>(&line) {
                Ok(parsed) if parsed.ok => AgentVerifyResponse {
                    status: "VERIFIED".to_string(),
                    reward: 1.0,
                    cached: false,
                    latency_ms: start.elapsed().as_millis() as u64,
                    proof_hash: key.clone(),
                    axioms_used: parsed.axioms,
                    diagnostics: Vec::new(),
                },
                Ok(parsed) => {
                    let mut diags = Vec::new();
                    for e in parsed.errors {
                        diags.extend(compress_lean_diagnostics(&e, 2));
                    }
                    for v in parsed.violations {
                        diags.push(CompactDiagnostic {
                            line: None,
                            col: None,
                            error_kind: "KERNEL_AUDIT_VIOLATION".to_string(),
                            message: v,
                            repair_hint:
                                "Match LockedSpec.TargetProp exactly using only standard axioms (propext, Classical.choice, Quot.sound)."
                                    .to_string(),
                        });
                    }
                    AgentVerifyResponse {
                        status: parsed.status,
                        reward: 0.0,
                        cached: false,
                        latency_ms: start.elapsed().as_millis() as u64,
                        proof_hash: key.clone(),
                        axioms_used: parsed.axioms,
                        diagnostics: diags,
                    }
                }
                Err(e) => {
                    should_cache = false;
                    AgentVerifyResponse {
                        status: "DAEMON_ERROR".to_string(),
                        reward: 0.0,
                        cached: false,
                        latency_ms: start.elapsed().as_millis() as u64,
                        proof_hash: key.clone(),
                        axioms_used: Vec::new(),
                        diagnostics: vec![CompactDiagnostic {
                            line: None,
                            col: None,
                            error_kind: "BAD_DAEMON_JSON".to_string(),
                            message: format!("JSON parse error: {}", e),
                            repair_hint: "Verify organon-daemon version matches organon-eval."
                                .to_string(),
                        }],
                    }
                }
            },
        };

        if should_cache {
            let mut cache = self.cache.lock().unwrap_or_else(|e| e.into_inner());
            if cache.len() >= MAX_CACHE_ENTRIES {
                cache.clear();
            }
            cache.insert(key, response.clone());
        }
        response
    }
}

/// Compress verbose Lean diagnostics into token-budgeted agent-actionable feedback.
pub fn compress_lean_diagnostics(raw_output: &str, limit: usize) -> Vec<CompactDiagnostic> {
    let mut out = Vec::new();
    for line in raw_output.lines() {
        if out.len() >= limit {
            break;
        }
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let (kind, hint) = if trimmed.contains("type mismatch") {
            (
                "TYPE_MISMATCH",
                "Ensure theorem type is definitionally equal to LockedSpec.TargetProp.",
            )
        } else if trimmed.contains("deterministic timeout") || trimmed.contains("heartbeats") {
            (
                "HEARTBEAT_EXCEEDED",
                "Avoid dense matrix reduction; use SparseCol + balanced NatBST.",
            )
        } else if trimmed.contains("unknown identifier") {
            (
                "UNKNOWN_IDENT",
                "Check OrganonKernel namespaces or LockedSpec constant names.",
            )
        } else if trimmed.contains("failed to synthesize") {
            (
                "INSTANCE_MISSING",
                "Missing Decidable/ExactRat instance; never use Float inside kernel proofs.",
            )
        } else {
            (
                "LEAN_ERROR",
                "Inspect the reported location and decompose the proof step explicitly.",
            )
        };
        out.push(CompactDiagnostic {
            line: None,
            col: None,
            error_kind: kind.to_string(),
            message: trimmed.chars().take(240).collect(),
            repair_hint: hint.to_string(),
        });
    }
    out
}

/// Semantic Mutation Testing (Barrier 4 against vacuous / semantically drifted AI proofs):
/// Generates physically/biologically corrupted variants of `model`. A semantically faithful
/// formalization MUST fail on every corrupted mutant (`mutation_killed == mutation_total`).
pub fn generate_semantic_mutants(model: &ScientificModel) -> Vec<(String, ScientificModel)> {
    let mut mutants = Vec::new();

    if let Some((r_idx, rxn)) = model
        .reactions
        .iter()
        .enumerate()
        .find(|(_, r)| !r.reactants.is_empty() && !r.products.is_empty())
    {
        // Mutant 1: Drop a reactant (breaks mass conservation)
        let mut m1 = model.clone();
        m1.reactions[r_idx].reactants.pop();
        mutants.push((format!("drop_reactant_in_{}", rxn.id), m1));

        // Mutant 2: Perturb product stoichiometry by +1 (breaks exact stoichiometry)
        let mut m2 = model.clone();
        m2.reactions[r_idx].products[0].stoichiometry += BigRational::from_integer(BigInt::from(1));
        mutants.push((format!("perturb_stoich_in_{}", rxn.id), m2));

        // Mutant 3: Flip reactant to product (inverts stoichiometric sign)
        let mut m3 = model.clone();
        let moved = m3.reactions[r_idx].reactants.remove(0);
        m3.reactions[r_idx].products.push(moved);
        mutants.push((format!("flip_reactant_to_product_{}", rxn.id), m3));

        // Mutant 4: Duplicate net product creation (creates mass out of nothing)
        let mut m4 = model.clone();
        let dup = m4.reactions[r_idx].products[0].clone();
        m4.reactions[r_idx].products.push(dup);
        mutants.push((format!("duplicate_product_in_{}", rxn.id), m4));
    }

    // Mutant 5: Perturb compartment volume asymmetry (breaks multi-compartment molar balance)
    if model.compartments.len() >= 2 {
        let mut m5 = model.clone();
        if let Some((_, comp)) = m5.compartments.iter_mut().next() {
            comp.size *= BigRational::from_integer(BigInt::from(3));
        }
        mutants.push(("perturb_compartment_volume".to_string(), m5));
    }

    mutants
}
