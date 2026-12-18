# AGENTS.md — Organon Engineering & Scientific Verification Rules

## Repository Invariants (NON-NEGOTIABLE)

1. **Zero-Dependency Trusted Computing Base (`lean/src/OrganonKernel/`)**:
   NEVER add `Mathlib`, `Physlib`, `Float`, `sorry`, `admit`, `native_decide`, `unsafe`, `partial`, `extern`, or `implemented_by` inside `lean/src/OrganonKernel/`. Any continuous-analysis bridge belongs exclusively in `lean-bridge/`.
2. **Exact Arithmetic Only**:
   NEVER convert decimal strings from SBML/XML/`.orgn`/CSV through `f64` before exact linear algebra (`BigRational`). Always use `organon_ir::parse_decimal_exact` (`"0.1" -> 1/10`). For multi-step Picard ODE certificates, coarsen outward via `round_interval_outward` between steps so rational denominators never explode.
3. **Zero False Positives Policy**:
   Always run `model.classify()` before claiming a structural bug. Partition closed internal reactions from boundary-driven exchange reactions before 2nd-Law Farkas or Wegscheider checks. Respect `AssignmentRule` dependencies in `DaeWithRules` boundary positivity audits.
4. **3-Layer Anti-Reward-Hacking Gate**:
   Every untrusted RLVR proof submission MUST pass:
   - Layer 1: `organon_eval::lexer_gate::scan_lean_strict` (nested block comment-, string-, char-literal-, raw-string-, interpolated-string-, and UTF-8-aware)
   - Layer 2: `organon-daemon` / `organon-audit-bin` (`trustLevel := 0`, `loadExts := false`, `Kernel.isDefEq` against immutable `TargetProp : Prop`, full transitive axiom closure subset of `{propext, Classical.choice, Quot.sound}`)
   - Layer 3: Semantic Mutation Testing (`generate_semantic_mutants`) for benchmark evaluation.
5. **Break-to-Prove Contract Verification Law (Rattle Discipline)**:
   *A contract or test suite can be too weak and still pass.* Before declaring ANY change to a kernel theorem, certificate micro-checker, symbolic analyzer, or RLVR gate complete:
   - Deliberately introduce plausible bugs into the new or modified implementation, one at a time.
   - Verify the build or test suite refuses every single mutation (`python3 scripts/mutation_audit.py` MUST maintain `100%` kill rate, `0` survivors).
   - If a bug survives, strengthen the contract or add a knife-edge test until it is killed, then restore the clean implementation and report what survived and how it was fixed.

## Fast Verification Commands

- Kernel + Audit + Daemon build (< 5s clean): `cd lean && lake build OrganonKernel OrganonDemos organon-audit-bin organon-daemon`
- Strict Rust clippy (0 warnings): `cargo clippy --workspace --all-targets -- -D warnings`
- Full Rust unit + integration tests: `cargo test --workspace`
- Red-Team RLVR Layer-1 suite (36/36 blocked): `cargo test -p organon-eval --test redteam -- --nocapture`
- Layer-2 OrganonDaemon Defense-in-Depth (7/7 raw exploits blocked): `cargo test -p organon-eval --test daemon_defense_in_depth -- --nocapture`
- Deliberate bug-injection mutation audit (18/18 killed): `python3 scripts/mutation_audit.py`
- WASM release build check: `cargo build --release -p organon-wasm --target wasm32-unknown-unknown`
- Standalone parallel SBML audit (no Lean required): `cargo run --release -p organon-cli -- audit-dir demos/biomodels/models --out-json /tmp/audit.json`
- Certified nonlinear coupled Picard ODE (CLI + Lean 4): `cargo run --release -p organon-cli -- picard spec.json --emit-cert out.orgnc --emit-lean out.lean --run-lean-check`
- Autonomous CEGIS + OED discovery benchmark: `cargo run --release -p organon-cli -- cegis-bench /path/to/biomodels --limit 20`
- SBML audit + Lean 4 kernel cross-check (auto-chunks >40 rxns): `cargo run --release -p organon-cli -- audit path/to/model.xml --emit-lean out.lean --run-lean-check`
- Unified `.orgn` compile + verify: `cargo run --release -p organon-cli -- compile demos/physics/biophysics_diffusion.orgn --run-lean-check`
- Agent-Native MCP v2 stdio server (9 tools + 5 resources + 2 prompts): `cargo run --release -p organon-mcp`
- Python SDK E2E suite: `PYTHONPATH=python/organon_gym python3 python/organon_gym/tests/test_organon_gym.py`
- Hardware performance & scaling benchmarks: `python3 scripts/run_benchmarks.py`

## Pit of Success for Autonomous AI Agents

- Do NOT write dense matrix checks (`Fin n -> Fin r -> Int`) for networks with > 30 species; always emit `SparseCol` + balanced `NatBST` (`emit_balanced_nat_bst`).
- Do NOT read multi-megabyte raw SBML XML files into context; call MCP tool `organon_inspect` first (< 250 tokens).
- Follow the scientific breakthrough loop: `organon_inspect` -> `organon_certify` -> `organon_falsify` (QuickXplain) -> `organon_cegis_repair` -> `organon_oed_design` -> `organon_verify_cert`.
- Always report the BLAKE3 hash of `.orgnc` certificates and the exact axioms list from `organon_verify_lean`.
