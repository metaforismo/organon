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
   - Layer 1: `organon_eval::lexer_gate::scan_lean_strict` (comment-, string-, char-literal-, and UTF-8-aware)
   - Layer 2: `organon-daemon` / `organon-audit-bin` (`trustLevel := 0`, `loadExts := false`, `Kernel.isDefEq` against immutable `TargetProp : Prop`, full transitive axiom closure subset of `{propext, Classical.choice, Quot.sound}`)
   - Layer 3: Semantic Mutation Testing (`generate_semantic_mutants`) for benchmark evaluation.

## Fast Verification Commands

- Kernel + Audit + Daemon build (< 5s clean): `cd lean && lake build OrganonKernel OrganonDemos organon-audit-bin organon-daemon`
- Strict Rust clippy (0 warnings): `cargo clippy --workspace --all-targets -- -D warnings`
- Full Rust unit + integration tests: `cargo test --workspace`
- Red-Team RLVR exploit suite (27/27 blocked): `cargo test -p organon-eval --test redteam -- --nocapture`
- WASM target check: `cargo check -p organon-wasm --target wasm32-unknown-unknown`
- Standalone SBML audit (no Lean required): `cargo run -p organon-cli -- audit path/to/model.xml --emit-cert out.orgnc`
- SBML audit + Lean 4 kernel cross-check: `cargo run -p organon-cli -- audit path/to/model.xml --emit-lean out.lean --run-lean-check`
- Unified `.orgn` compile + verify: `cargo run -p organon-cli -- compile demos/physics/biophysics_diffusion.orgn --run-lean-check`
- Agent-Native 8-tool MCP stdio server: `cargo run -p organon-mcp`
- Python SDK test suite: `PYTHONPATH=python/organon_gym python3 python/organon_gym/tests/test_organon_gym.py`

## Pit of Success for Autonomous AI Agents

- Do NOT write dense matrix checks (`Fin n -> Fin r -> Int`) for networks with > 30 species; always emit `SparseCol` + balanced `NatBST` (`emit_balanced_nat_bst`).
- Do NOT read multi-megabyte raw SBML XML files into context; call MCP tool `organon_inspect` first (< 250 tokens).
- Follow the scientific breakthrough loop: `organon_inspect` -> `organon_certify` -> `organon_falsify` (QuickXplain) -> `organon_cegis_repair` -> `organon_oed_design` -> `organon_verify_cert`.
- Always report the BLAKE3 hash of `.orgnc` certificates and the exact axioms list from `organon_verify_lean`.
