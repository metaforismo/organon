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
use std::io::{BufRead, BufReader, Write};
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
/// (respecting `--` line comments, nested `/- ... -/` block comments, and quoted strings).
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
            continue;
        }
        if b == b'/' && i + 1 < n && bytes[i + 1] == b'-' {
            block_comment = 1;
            i += 2;
            continue;
        }
        if b == b'"' {
            in_string = true;
            i += 1;
            continue;
        }
        match b {
            b'(' | b'[' | b'{' => {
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
            }
            b')' | b']' | b'}' => {
                depth = depth.saturating_sub(1);
            }
            _ => {}
        }
        i += 1;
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
        let (tx, rx) = mpsc::channel::<Result<String, String>>();
        thread::spawn(move || {
            let mut reader = BufReader::new(stdout_raw);
            loop {
                let mut line = String::new();
                match reader.read_line(&mut line) {
                    Ok(0) => {
                        let _ = tx.send(Err("DAEMON_EOF_OR_OOM_KILLED".to_string()));
                        break;
                    }
                    Ok(_) => {
                        if tx.send(Ok(line)).is_err() {
                            break;
                        }
                    }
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

type DaemonKey = (String, String, u32);
type DaemonPoolMap = Arc<Mutex<HashMap<DaemonKey, WarmDaemonHandle>>>;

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
        let mut map = self.daemons.lock().unwrap_or_else(|e| e.into_inner());
        for handle in map.values_mut() {
            handle.force_kill();
        }
    }

    pub fn compute_cache_key(&self, req: &AgentVerifyRequest) -> String {
        let mut h = Hasher::new();
        h.update(self.tcb_hash.as_bytes());
        h.update(b"|");
        h.update(req.locked_spec_module.as_bytes());
        h.update(b"|");
        h.update(req.locked_target_prop.as_bytes());
        h.update(b"|");
        h.update(req.candidate_solution_name.as_bytes());
        h.update(b"|");
        h.update(req.candidate_lean.as_bytes());
        h.finalize().to_hex().to_string()
    }

    /// Evaluate a candidate proof through Layer 0 (resource/DoS limits) -> Layer 1 (lexer_gate)
    /// -> Layer 2 (BLAKE3 cache) -> Layer 3 (warm in-memory `OrganonDaemon` with watchdog + auto-respawn).
    pub fn verify_candidate(&self, req: &AgentVerifyRequest) -> AgentVerifyResponse {
        let start = Instant::now();
        let key = self.compute_cache_key(req);

        // Layer 0: Fast O(n) DoS / memory-bomb / AST-depth guardrail BEFORE touching Lean
        if let Some(limit_msg) = check_resource_limits(&req.candidate_lean, &self.limits) {
            return AgentVerifyResponse {
                status: "RESOURCE_EXCEEDED".to_string(),
                reward: 0.0,
                cached: false,
                latency_ms: start.elapsed().as_millis() as u64,
                proof_hash: key,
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

        // Layer 3: Persistent warm in-memory OrganonDaemon with watchdog & transparent auto-respawn
        let daemon_key = (
            req.locked_spec_module.clone(),
            req.locked_target_prop.clone(),
            req.max_heartbeats,
        );
        let timeout = Duration::from_millis(self.limits.eval_timeout_ms);

        let eval_once = |allow_respawn_retry: bool| -> Result<String, DaemonEvalError> {
            let mut map = self.daemons.lock().unwrap_or_else(|e| e.into_inner());
            if !map.contains_key(&daemon_key) {
                let handle = WarmDaemonHandle::spawn(
                    &self.lean_workspace,
                    &self.daemon_bin_path,
                    &req.locked_spec_module,
                    &req.locked_target_prop,
                    req.max_heartbeats,
                )
                .map_err(DaemonEvalError::Io)?;
                map.insert(daemon_key.clone(), handle);
            }
            let res = match map.get_mut(&daemon_key) {
                Some(handle) => handle.eval_with_timeout(
                    &req.candidate_solution_name,
                    &req.candidate_lean,
                    timeout,
                ),
                None => Err(DaemonEvalError::Io(
                    "daemon handle missing after insert".to_string(),
                )),
            };
            if let Err(DaemonEvalError::Crashed(ref _msg)) = res {
                // Drop dead worker immediately and respawn cleanly once in case of prior idle SIGKILL/OOM
                map.remove(&daemon_key);
                if allow_respawn_retry {
                    if let Ok(fresh) = WarmDaemonHandle::spawn(
                        &self.lean_workspace,
                        &self.daemon_bin_path,
                        &req.locked_spec_module,
                        &req.locked_target_prop,
                        req.max_heartbeats,
                    ) {
                        map.insert(daemon_key.clone(), fresh);
                        if let Some(h) = map.get_mut(&daemon_key) {
                            let retry = h.eval_with_timeout(
                                &req.candidate_solution_name,
                                &req.candidate_lean,
                                timeout,
                            );
                            if retry.is_err() {
                                map.remove(&daemon_key);
                            }
                            return retry;
                        }
                    }
                }
            } else if matches!(res, Err(DaemonEvalError::Timeout(_))) {
                map.remove(&daemon_key);
            }
            res
        };

        let raw_resp = eval_once(true);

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
            self.cache
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .insert(key, response.clone());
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
