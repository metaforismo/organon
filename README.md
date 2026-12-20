# ORGANON

**The Formal Compiler of Falsifiable Science**

[![CI](https://github.com/metaforismo/organon/actions/workflows/ci.yml/badge.svg)](https://github.com/metaforismo/organon/actions/workflows/ci.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Release](https://img.shields.io/badge/Release-v1.1.0-0ea5e9.svg)](docs/PHYSICS_BENCHMARK.md)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.16.0%20(0%20deps)-8b5cf6.svg)](lean/lean-toolchain)
[![Rust](https://img.shields.io/badge/Rust-16%20crates-orange.svg)](Cargo.toml)
[![MCP](https://img.shields.io/badge/MCP-10%20Tools%20%2B%20Resources%20%2B%20Prompts-10b981.svg)](crates/organon-mcp)

Organon is an open-source, agent-native formal verification and scientific discovery stack for **systems biology, biophysics, dynamical systems, control theory (Lyapunov / CBF), and physics**. It splits scientific reasoning cleanly into high-speed untrusted search engines (Rust, 16 crates) and a **2,862-LOC, zero-dependency Lean 4 Trusted Computing Base (`OrganonKernel`)** paired with an independent `< 1 ms` `.orgnc` micro-checker (Rust & client-side WebAssembly).

Instead of asking scientists or AI agents to write raw proof scripts from scratch—or trusting floating-point simulations—Organon compiles standard scientific formats (SBML `.xml`, unified `.orgn`, and ODE/SOS specs) into **machine-checkable certificates** for conservation laws, 2nd-Law Farkas thermodynamics, Wegscheider detailed balance, structural impossibility (Thomas's rules), automatic Sum-of-Squares stability & safety barriers (`organon-sos`), **Order-2 Taylor-Picard & rational/transcendental (`sin`/`cos`/`exp`) nonlinear ODE enclosures**, Buckingham $\Pi$ dimensionless groups, and $\delta$-calibrated empirical falsification.

---

## Verified Highlights (`v1.1.0`, Reproducible from This Repository)

- **Zero-Dependency Lean 4 TCB (`OrganonKernel`) + Isolated `OrganonBridge`**:
  - `2,862 LOC`, zero external dependencies (no `Mathlib`, no `Float`, no `sorry`, no `native_decide`, no `unsafe`), compiles clean in `< 5 s`, TCB SHA-256 pinned in CI (`sha256:d4ff1444244bdedf67871e226f5b01006d9d838714ca3981b9b6b882aa1a92e0`).
  - Now includes **Order-2 Taylor-Picard** (`isCoupledTrajectory2Cert`, symbolic Lie derivatives inside the kernel, compositional step-by-step proofs scaling to 100+ steps under default 200k heartbeats), **exact interval division** for rational fields $P(x)/Q(x)$, and **Taylor-Lagrange enclosures** for $\sin, \cos, \exp$ (`isCoupledExprTrajectoryCert`).
  - Optional continuous-analysis & `Physlib` dimensional adapter isolated cleanly in [`lean-bridge/OrganonBridge/ContinuousODE.lean`](lean-bridge/OrganonBridge/ContinuousODE.lean).
- **10 Nonlinear Dynamical Systems Verified End-to-End (Automatic SOS + Order-2 Picard + Lean 4)** — [`docs/PHYSICS_BENCHMARK.md`](docs/PHYSICS_BENCHMARK.md):
  - **10 / 10 systems kernel-verified in Lean 4 (`0 sorry`, default 200k heartbeats)** with **100% RK4 numerical trajectory containment**: Damped Harmonic Oscillator (Lyapunov SOS + 50 steps), Duffing Oscillator (Energy SOS + 30 steps + $\beta=0$ falsified), **Van der Pol (Order-2 cuts wrapping `44.3×` vs Order-1)**, Lotka-Volterra (20-step positivity), Sel'kov Glycolysis (25 steps), **Lorenz-63 (Global Trapping Ellipsoid SOS in `6.5 ms` + Lean 4 in `231 ms`)**, **Rössler (100 coupled steps Lean-verified, `max_denom <= 100,000`, zero blowup)**, FitzHugh-Nagumo Neuron (Dissipativity SOS + 25-step spike), **4D Quartic 2HDM Higgs Potential (automatic SOS in `12.6 ms` + $\lambda_1 < 0$ refuted with negative witness)**, and **Kuramoto $N=3$ (`sinTaylor7` transcendental enclosure proving phase-gap contraction `1.000 -> <= 0.721`)**.
- **300 Curated EMBL-EBI BioModels + Wegscheider Detailed-Balance Audit in `4.16 s`** — [`docs/BIOMODELS_AUDIT_REPORT.md`](docs/BIOMODELS_AUDIT_REPORT.md):
  - `300 / 300` parsed cleanly (`6,142` species, `8,383` reactions, `486` `<functionDefinition>` expressions $\beta$-inlined), discovering **1,044 exact mass-conservation laws** and **1,280 independently cross-verified `.orgnc` certificates**.
  - **Wegscheider Detailed-Balance Audit**: Extracted **1,377 exact mass-action $K_{\text{eq}}$ values** across **610 closed internal reversible cycles**, uncovering **56 cycle mismatches across 14 famous published models** (`BIOMD0000000001`/`0002` Edelstein, `0019` Schoeberl 74× mismatch, `0048` Kholodenko EGFR, `0139`/`0140` Hoffmann NF-κB, `0151` Singh IL-6 301× mismatch, `0255` Chen ErbB 2 of 336 cycles).
  - **20 / 20 boundary positivity violations across 12 published models in `0001–0150` hand-verified as 100% true positives (`0` false positives)**, including species-mismatch typos in the 138-reaction `Haberichter2007` cell-cycle model (`BIOMD0000000109`).
- **Autonomous CEGIS Hard Mode (Baselines + 2-Edge + Zero-Human-Label Noisy Time-Series)** — [`docs/CEGIS_DISCOVERY_BENCHMARK.md`](docs/CEGIS_DISCOVERY_BENCHMARK.md):
  - **Top-1 Exact Recovery `55.0%` (`11/20`)** vs. **Random All-Edges `1.61%` (`34.2×` lift)**, **Random Valid-Pool `11.05%` (`5.0×` lift)**, and **Shortest-Cycle `50.0%`**; Top-20 = **`85%` (`17/20`)**, **`0.53 ms` / model**, **`10 / 10` sound double-lesion (2-edge) recovery**, and **`3 / 3` exact Rank #1 recovery from raw noisy CSV time series** with zero human phenomenon labels.
- **`Organon-Bench v1.0` (200 Formal Scientific Verification & RLVR Tasks)** — [`benchmarks/organon_bench/README.md`](benchmarks/organon_bench/README.md):
  - **100 Physics** (`SOS_POTENTIAL`, `LYAPUNOV_STABILITY`, `CONTROL_BARRIER_CBF`, `PICARD_NONLINEAR_ODE`, `BUCKINGHAM_PI_APPROX`) + **100 Systems Biology** (`SPARSE_CONSERVATION`, `SECOND_LAW_FARKAS`, `WEGSCHEIDER_BALANCE`, `THOMAS_IMPOSSIBILITY`, `CEGIS_OED_DISCOVERY`) with explicit `REFUTABLE` anti-hallucination tasks and semantic mutation checks. Reference solver: **`200 / 200` (`100.0%`) in `0.24 s`**.
- **Production-Hardened 4-Layer RLVR Gate (`119.6 proofs/s`, Chaos/Soak/5,000-Case Fuzz Verified)**:
  - **Layer 0 (DoS/OOM Guard)**: Rejects 10,000-deep nesting & memory bombs (`RESOURCE_EXCEEDED`, `< 5 ms`), enforces per-request watchdog timeouts, and **transparently auto-respawns** SIGKILL/OOM-killed Lean workers (`rlvr_chaos.rs`, 100-proof live soak `p50=32ms`, 5,000 adversarial fuzz cases with 0 panics) + [`scripts/run_sandboxed_daemon.sh`](scripts/run_sandboxed_daemon.sh) (`bwrap --unshare-net` + `ulimit -v`).
  - **Layer 1 (`36 / 36` exploits blocked)** + **Layer 2 (`7 / 7` raw exploits blocked independently without `lexer_gate`)**.
- **Rattle "Break-to-Prove" Mutation Audit (`24 / 24` = `100%` Kill Rate)** — [`docs/MUTATION_AUDIT_REPORT.md`](docs/MUTATION_AUDIT_REPORT.md):
  - Deliberately injecting 24 plausible bugs across Lean 4 and Rust caught and closed **8 real test/contract gaps** (`M06`, `M07`, `M11`, `M12`, `M15`, `M16`, `M19`, `M21`) to maintain **`24 / 24` killed (`0` survivors)**.

---

## Architecture

```
                        +-----------------------------------------------------+
                        |   Scientists / Autonomous AI Agents / RLVR Loops    |
                        |  CLI (organon) · MCP v2 (10 tools + resources +     |
                        |  prompts) · Python SDK · Client-Side WASM Explorer  |
                        +--------------------------+--------------------------+
                                                   |
       +-------------------------------------------+-------------------------------------------+
       |                                                                                       |
       v  UNTRUSTED HIGH-SPEED ORACLES (Rust, 16 crates)                                       v  TRUSTED COMPUTING BASE
+----------------------------------------------------+                     +--------------------------------------------------+
| organon-sbml   : exact decimal IR, β-inlining, SI  |                     | lean/src/OrganonKernel/ (2,862 LOC, 0 external   |
| organon-sym    : diff, DAE positivity, Tarjan/DAG  |    .orgnc / .lean   | deps, Lean 4.16.0, builds < 5s, SHA-256 pinned)  |
| organon-thermo : Farkas Simplex + Wegscheider      | ------------------> |  ExactRat(div) · Dimensions · Regime · Approx ·  |
| organon-sos    : Dykstra PSD + exact rational LDLT |                     |  LinearCert · SparseCRNT · Thomas · SOS ·        |
| organon-certgen: Markowitz RREF, NatBST, chunking  |                     |  PicardNonlinear (Order-1, Order-2, Div, Sin/Exp)|
| organon-falsify: QuickXplain MUS + Reiter HST MCS  |                     +--------------------------------------------------+
| organon-cegis  : Bio (1/2-edge MDL) + SI Physics   |                     | lean/src/OrganonDaemon/ & OrganonAudit/          |
| organon-oed    : interval max-clique optimal exp.  |                     |  trustLevel=0 · loadExts=false · Kernel.isDefEq  |
| organon-dsl    : unified .orgn multi-domain DSL    |                     |  AST set_option guard · OOM auto-respawn · bwrap |
| organon-eval   : DoS + 36-exploit gate + BLAKE3    |                     +--------------------------------------------------+
+----------------------------------------------------+                     | organon-cert (independent < 1ms Rust/WASM        |
                                                                           | micro-checker across 11 payload kinds + AnTT*)   |
                                                                           +--------------------------------------------------+
```

---

## Quickstart (60 Seconds)

```bash
# 1. Build zero-dep Lean 4 TCB + Bridge (< 5s, cross-platform Linux & macOS 26) and Rust binaries
./scripts/build_lean.sh
cargo build --release --bins

# 2. Run the 10-System Continuous-Physics SOS + Order-2 Picard Benchmark (all 10 Lean-verified)
python3 scripts/run_physics_benchmark.py

# 3. Run Organon-Bench v1.0 (200 Physics + Biology formal tasks) & Noisy Time-Series E2E
python3 scripts/eval_organon_bench.py
python3 demos/discovery/run_noisy_timeseries_e2e.py

# 4. Parallel SBML + Wegscheider audit (no Lean needed unless --run-lean-check is passed)
./target/release/organon audit-dir demos/biomodels/models --out-json /tmp/audit.json

# 5. Run 24/24 Rattle mutation audit & RLVR Chaos/Soak/5,000-case fuzz suite
python3 scripts/mutation_audit.py
cargo test -p organon-eval --test rlvr_chaos -- --nocapture
```

---

## Agent-Native MCP v2 Server (`organon-mcp`)

Point Claude Code, Cursor, OpenHands, or any MCP-compatible research agent at `organon-mcp` (JSON-RPC 2.0 over stdio — exposes **10 Tools**, **5 Resources**, and **2 Prompts**):

| MCP Tool | Purpose |
| --- | --- |
| `organon_inspect` | Compact (`< 250` tokens) classification, conservation laws, 2nd-Law Farkas, DAE positivity, SI diagnostics, Thomas summary |
| `organon_certify` | Generate & cross-verify `.orgnc` certificates + sparse chunked Lean 4 theorems (`NatBST`) |
| `organon_verify_cert` | Independent `< 1 ms` `.orgnc` BLAKE3 + exact-arithmetic micro-checker across all 11 payload kinds |
| `organon_certify_ode` | Coupled nonlinear ODE certifier: Order-1, **Order-2 Taylor-Picard**, and rational/transcendental **`ExprQ` (`div`/`sin`/`cos`/`exp`)** |
| `organon_certify_sos` | **Automatic SOS / Lyapunov ($-\dot{V} \ge 0$) / Control Barrier Function ($\dot{h}+\alpha h \ge 0$) synthesizer** (`.orgnc` + Lean 4) |
| `organon_falsify` | $\delta$-calibrated QuickXplain MUS blame isolation & Reiter HST minimal repairs |
| `organon_cegis_repair` | Bio missing-mechanism synthesis (1/2-edge MDL) & SI-constrained Physics operator discovery |
| `organon_oed_design` | Minimax optimal experimental design maximizing guaranteed hypothesis elimination |
| `organon_verify_lean` | Hardened 4-layer RLVR verifier (DoS guard + 36-exploit lexer + Layer-2 `OrganonDaemon` + auto-respawn + BLAKE3 cache) |
| `organon_mutate_eval` | Semantic Mutation Testing generator for anti-memorization benchmark evaluation |

- **MCP Resources (`resources/list`)**: `organon://docs/agents`, `organon://docs/skill`, `organon://docs/threat-model`, `organon://spec/rlvr-v1`, `organon://spec/orgnc-v1`.
- **MCP Prompts (`prompts/list`)**: `scientific_breakthrough_loop`, `break_to_prove_audit`.

---

## Repository Structure

```
organon/
├── .github/workflows/        # Live GitHub Actions CI + GitHub Pages WASM Explorer deployment
├── lean/                     # Zero-dependency Lean 4 TCB (2,862 LOC), Audit, Warm Daemon & Demos
├── lean-bridge/              # Optional continuous-analysis & Physlib bridge (isolated from TCB)
├── crates/                   # 16-crate Rust workspace (IR, numerics, SBML, sym, thermo, sos, certgen,
│                             # cert, falsify, cegis, oed, dsl, eval, mcp, cli, wasm)
├── python/organon_gym/       # Zero-dep async Python RLVR & Discovery SDK + live E2E tests
├── benchmarks/               # Organon-Bench v1.0 (200 tasks) + CEGIS baselines/2-edge/timeseries
├── demos/                    # BioModels fetcher + 300-model manifest/report, .orgn, Discovery E2E
├── docs/                     # PHYSICS_BENCHMARK, BIOMODELS_AUDIT_REPORT, CEGIS_DISCOVERY, MUTATION_AUDIT, BENCHMARKS
├── scripts/                  # build_lean.sh, run_sandboxed_daemon.sh, run_physics_benchmark.py,
│                             # generate/eval_organon_bench.py, mutation_audit.py (24 mutants), build_wasm.sh
├── web/                      # 100% client-side interactive 300-Model Explorer (WASM + Atlas)
├── spec/                     # Versioned JSON Schemas (rlvr-protocol-v1, orgnc-v1)
├── skills/organon-science/   # Agent Skill definition (SKILL.md with Break-to-Prove discipline)
├── AGENTS.md                 # Non-negotiable agent & repository invariants
└── THREAT_MODEL.md           # Explicit trust boundaries (including transparent AnTT emitter status)
```

## Security, Threat Model & License

- Read [`THREAT_MODEL.md`](THREAT_MODEL.md) for explicit trust boundaries across every layer (including production `bwrap` sandboxing and the experimental status of the AnTT emitter).
- Licensed under the **Apache License 2.0** ([`LICENSE`](LICENSE)).
