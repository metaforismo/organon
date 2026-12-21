# AGENTS.md — Organon Engineering & Scientific Verification Rules

## Repository Invariants (NON-NEGOTIABLE)

1. **Zero-Dependency Trusted Computing Base (`lean/src/OrganonKernel/`)**:
   NEVER add `Mathlib`, `Physlib`, `Float`, `sorry`, `admit`, `native_decide`, `unsafe`, `partial`, `extern`, or `implemented_by` inside `lean/src/OrganonKernel/` (including comments — the CI TCB regex guard checks the full source!). Any continuous-analysis or `Physlib` bridge belongs exclusively in `lean-bridge/`.
2. **Exact Arithmetic Only**:
   NEVER convert decimal strings from SBML/XML/CellML/`.orgn`/CSV through `f64` before exact linear algebra (`BigRational`). Always use `organon_ir::parse_decimal_exact` (`"0.1" -> 1/10`). For multi-step Picard ODE certificates (Order-1, Order-2 Taylor-Picard, and rational/transcendental `ExprQ` in Estrin depth-3 form), coarsen outward via `round_interval_outward` between steps so rational denominators never explode.
3. **Zero False Positives Policy**:
   Always run `model.classify()` before claiming a structural bug. Partition closed internal reactions from boundary-driven exchange reactions before 2nd-Law Farkas or Wegscheider detailed-balance checks. Exclude unequal-volume multi-compartment transport steps from single-compartment Wegscheider cycles. Respect `AssignmentRule` dependencies in `DaeWithRules` boundary positivity audits.
4. **4-Layer Anti-Reward-Hacking & DoS Gate**:
   Every untrusted RLVR proof submission MUST pass:
   - Layer 0: `organon_eval::check_resource_limits` (byte-size cap, comment/string-aware AST nesting depth cap, per-request watchdog timeout + transparent worker auto-respawn on OOM/SIGKILL)
   - Layer 1: `organon_eval::lexer_gate::scan_lean_strict` (36/36 exploits blocked; nested block comment-, string-, char-literal-, raw-string-, interpolated-string-, and UTF-8-aware)
   - Layer 2: `organon-daemon` / `organon-audit-bin` (7/7 raw exploits blocked independently; `trustLevel := 0`, `loadExts := false`, `Kernel.isDefEq` against immutable `TargetProp : Prop`, parsed-AST `set_option` rejection, full transitive axiom closure subset of `{propext, Classical.choice, Quot.sound}`)
   - Layer 3: Semantic Mutation Testing (`generate_semantic_mutants`) for benchmark evaluation.
5. **Break-to-Prove Contract Verification Law (Rattle Discipline)**:
   *A contract or test suite can be too weak and still pass.* Before declaring ANY change to a kernel theorem, certificate micro-checker, SOS synthesizer, CellML parser, symbolic analyzer, or RLVR gate complete:
   - Deliberately introduce plausible bugs into the new or modified implementation, one at a time.
   - Verify the build or test suite refuses every single mutation (`python3 scripts/mutation_audit.py` MUST maintain `100%` kill rate, `0` survivors).
   - If a bug survives, strengthen the contract or add a knife-edge test until it is killed, then restore the clean implementation and report what survived and how it was fixed.

## Fast Verification Commands

- Cross-platform Kernel + Audit + Daemon + Bridge build (< 5s clean, handles macOS 26 + Linux): `./scripts/build_lean.sh`
- Strict Rust formatting & clippy (0 warnings across all 17 crates): `cargo fmt --all -- --check && cargo clippy --workspace --all-targets -- -D warnings`
- Full Rust unit + integration tests: `cargo test --workspace`
- Red-Team RLVR Layer-1 suite (36/36 blocked): `cargo test -p organon-eval --test redteam -- --nocapture`
- Layer-2 OrganonDaemon Defense-in-Depth (7/7 raw exploits blocked): `cargo test -p organon-eval --test daemon_defense_in_depth -- --nocapture`
- RLVR Chaos, OOM/SIGKILL Auto-Respawn, 100-Proof Soak & 5,000-Case Fuzz Suite: `cargo test -p organon-eval --test rlvr_chaos -- --nocapture`
- Deliberate bug-injection mutation audit (30/30 killed): `python3 scripts/mutation_audit.py`
- Continuous-Physics SOS + Order-2 Picard Benchmark (10 nonlinear systems + Lean 4): `python3 scripts/run_physics_benchmark.py`
- Robotics & Control Safety CBF / Auto S-Procedure ROA Benchmark (6 systems + Lean 4): `python3 scripts/run_control_safety_benchmark.py`
- CellML 1.0/1.1 Cardiac & Neural SI Audit + Lean 4 ODE Certification: `./target/release/organon cellml demos/cellml/noble_cardiac_1962.cellml --steps 6 --step-h 1/50 --grid-den 1000 --emit-cert /tmp/noble.orgnc --emit-lean /tmp/noble.lean --run-lean-check`
- Organon-Bench v1.0 (200 Physics + Biology formal tasks): `python3 scripts/eval_organon_bench.py`
- Zero-Human-Label Noisy Time-Series E2E Discovery (3/3): `python3 demos/discovery/run_noisy_timeseries_e2e.py`
- Automatic SOS / Lyapunov / Auto S-Procedure CBF synthesizer (CLI + Lean 4): `./target/release/organon sos spec.json --emit-cert out.orgnc --emit-lean out.lean --run-lean-check`
- Certified Order-2 Taylor-Picard / `ExprQ` ODE (CLI + Lean 4): `./target/release/organon picard spec.json --order 2 --emit-cert out.orgnc --emit-lean out.lean --run-lean-check`
- Standalone parallel SBML + Wegscheider + BiGG genome-scale audit (no Lean required): `./target/release/organon audit-dir demos/biomodels/models --out-json /tmp/audit.json`
- Autonomous CEGIS + OED + Baselines + 2-Edge benchmark: `./target/release/organon cegis-bench /path/to/biomodels --limit 20`
- Agent-Native MCP v2 stdio server (10 tools + 5 resources + 2 prompts): `./target/release/organon-mcp`
- Python SDK E2E suite: `PYTHONPATH=python/organon_gym python3 python/organon_gym/tests/test_organon_gym.py`
- WASM release browser bundle: `./scripts/build_wasm.sh`
- OS-sandboxed production RLVR daemon (`bwrap` + `ulimit -v`): `./scripts/run_sandboxed_daemon.sh <SpecMod> <TargetProp>`

## Pit of Success for Autonomous AI Agents

- Do NOT write dense matrix checks (`Fin n -> Fin r -> Int`) for networks with > 30 species; always emit `SparseCol` + balanced `NatBST` (`emit_balanced_nat_bst`).
- Do NOT read multi-megabyte raw SBML/CellML XML files into context; call MCP tool `organon_inspect` first (< 250 tokens).
- For oscillatory/chaotic polynomial ODEs, always prefer `order: 2` (Order-2 Taylor-Picard) in `organon_certify_ode` (cuts wrapping up to 44x); for `sin`/`cos`/`exp` or rational $P/Q$ fields, pass `expr_rhs`.
- For polynomial boundedness, Lyapunov stability ($-\dot{V} \ge 0$), Regions of Attraction, or Control Barrier Functions ($\dot{h} + \alpha h \ge 0$), call `organon_certify_sos` (with `auto_constraint` for automatic S-procedure multiplier discovery) rather than hand-crafting Gram matrices.
- Follow the scientific breakthrough loop: `organon_inspect` -> `organon_certify` -> `organon_falsify` (QuickXplain) -> `organon_cegis_repair` -> `organon_oed_design` -> `organon_verify_cert`.
- Always report the BLAKE3 hash of `.orgnc` certificates and the exact axioms list from `organon_verify_lean`.
