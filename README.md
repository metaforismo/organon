# ORGANON

**The Formal Compiler of Falsifiable Science**

[![CI](https://github.com/metaforismo/organon/actions/workflows/ci.yml/badge.svg)](https://github.com/metaforismo/organon/actions/workflows/ci.yml)
[![Pages](https://github.com/metaforismo/organon/actions/workflows/pages.yml/badge.svg)](https://metaforismo.github.io/organon/)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Release](https://img.shields.io/badge/Release-v1.2.0-0ea5e9.svg)](https://github.com/metaforismo/organon/releases)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.16.0%20(0%20deps)-8b5cf6.svg)](lean/lean-toolchain)
[![Rust](https://img.shields.io/badge/Rust-17%20crates-orange.svg)](Cargo.toml)
[![MCP](https://img.shields.io/badge/MCP-10%20Tools%20%2B%20Resources%20%2B%20Prompts-10b981.svg)](crates/organon-mcp)

<p align="center">
  <img src="docs/figures/organon_v12_overview.svg" alt="Organon v1.2 Multi-Domain Verification Overview" width="100%" />
</p>

**[Live Client-Side WebAssembly Explorer (889 BioModels + BiGG *E. coli* + Physics + Control Safety) &rarr;](https://metaforismo.github.io/organon/)**

Organon is an open-source, agent-native formal verification and scientific discovery stack for **systems biology, genome-scale metabolism, cardiac/neural electrophysiology (CellML), nonlinear physics, robotics & control safety (CBF / ROA / Lyapunov), and stochastic reaction networks (CME / FWER)**. It splits scientific reasoning cleanly into high-speed untrusted search engines (Rust, 17 crates) and a **3,025-LOC, zero-dependency Lean 4 Trusted Computing Base (`OrganonKernel`)** paired with an independent `< 1 ms` `.orgnc` micro-checker (Rust & client-side WebAssembly).

Instead of asking scientists or AI agents to write raw proof scripts from scratch—or trusting floating-point simulations—Organon compiles standard scientific formats (**SBML `.xml`**, **CellML 1.0/1.1 `.cellml`**, unified **`.orgn`**, and ODE/SOS specs) into **machine-checkable certificates** for mass-conservation laws, 2nd-Law Farkas thermodynamics, Wegscheider detailed balance, structural impossibility (Thomas's rules), automatic Sum-of-Squares stability & Auto S-Procedure Control Barrier Functions (`organon-sos`), **Order-2 Taylor-Picard & Estrin depth-3 rational/transcendental (`sin`/`cos`/`exp`) nonlinear ODE enclosures**, Buckingham $\Pi$ dimensionless groups, exact Markov/Chebyshev/FWER/CME stochastic concentration bounds, and $\delta$-calibrated empirical falsification.

---

## Verified Highlights (`v1.2.0`, Reproducible from This Repository)

- **Zero-Dependency Lean 4 TCB (`OrganonKernel`) + Isolated `OrganonBridge`**:
  - `3,025 LOC`, zero external dependencies (no `Mathlib`, no `Float`, no `sorry`, no `native_decide`, no `unsafe`), compiles clean in `< 5 s`, TCB SHA-256 pinned in CI (`sha256:cd54205f7e1d6a916bfc60a81689eaff83261f2393e1d689a4a9242e9b7bfb65`).
  - Covers sparse conservation (`NatBST`), 2nd-Law Farkas, Thomas's rules, Positivstellensatz SOS, **Order-2 Taylor-Picard** (symbolic Lie derivatives inside the kernel, compositional 100+ step proofs), **Estrin depth-3 rational/transcendental `ExprQ` (`div`/`sin`/`cos`/`exp`)**, Buckingham $\Pi$ & `ApproxLaw`, and **Stochastic Concentration & CME (`OrganonKernel.Prob.Concentration`: exact Markov, Chebyshev, Multi-Experiment FWER Union Bound, and CME sample-path copy-number conservation)**.
  - Optional continuous-analysis & `Physlib` dimensional adapter isolated cleanly in [`lean-bridge/OrganonBridge/ContinuousODE.lean`](lean-bridge/OrganonBridge/ContinuousODE.lean).
- **Full Curated EMBL-EBI BioModels Corpus (889 Models in `3.94 s` = `225.4 models/s`) + BiGG Genome-Scale *E. coli*** — [`docs/BIOMODELS_AUDIT_REPORT.md`](docs/BIOMODELS_AUDIT_REPORT.md) & [`docs/BIOMODELS_ERRATA_DOSSIER.md`](docs/BIOMODELS_ERRATA_DOSSIER.md):
  - **889 / 889 curated EMBL-EBI BioModels** (`104.6 MB` XML, **22,327 species**, **27,878 reactions**, **7,598 `<functionDefinition>` β-inlined**) parsed with **0 errors**, discovering **3,365 exact mass-conservation laws** and **4,081 independently cross-verified `.orgnc` certificates**.
  - **75 Wegscheider detailed-balance violations across 22 published models** (18 major $|\ln \prod K_{\text{eq}}^w| \ge 0.05$ after filtering unequal-volume multi-compartment transport, up to $10^7\times$ in `BIOMD0000000404` `Bray1993_chemotaxis` and $301\times$ in `BIOMD0000000151` `Singh2006`) + **265 boundary positivity violations** (**222** real dynamic species defects across 66 models including `Haberichter2007`, `Padala2017`, `Verma2016`, `Hynne2001`, `Teusink2000`, `Borghans1997`, cleanly separated from **43** `SBO:0000291` `EmptySet`/`null` missing `boundaryCondition="true"`).
  - **BiGG Genome-Scale *E. coli* Reconstructions**: `e_coli_core` (72 sp / 95 rxns, **5** cofactor laws, Lean 4 `0 sorry`, **`0.012 s`**), **`iJO1366`** (1,805 sp / 2,583 rxns, **39** laws, **41** `.orgnc` certs, **`0.789 s`**), and **`iML1515`** (1,877 sp / 2,712 rxns, **32** laws, **34** `.orgnc` certs, **`0.698 s`**).
- **10 Nonlinear Physics Systems + 6 Robotics/Control Safety Systems + 3 CellML Cardiac/Neural Models = `19 / 19` Lean 4 Verified (`0 sorry`)**:
  - **Continuous Physics** ([`docs/PHYSICS_BENCHMARK.md`](docs/PHYSICS_BENCHMARK.md)): Damped Harmonic Oscillator, Duffing Double-Well, **Van der Pol (Order-2 cuts wrapping `44.3×` vs Order-1)**, Lotka-Volterra, Sel'kov Glycolysis, **Lorenz-63 Trapping Ellipsoid SOS (`6.5 ms` Rust, `231 ms` Lean 4)**, **Rössler (100 coupled steps Lean-verified)**, FitzHugh-Nagumo, **4D Quartic 2HDM Higgs Potential (SOS + $\lambda_1 < 0$ negative witness)**, and **Kuramoto $N=3$ (`sinTaylor7`)**.
  - **Robotics & Control Safety** ([`docs/CONTROL_SAFETY_BENCHMARK.md`](docs/CONTROL_SAFETY_BENCHMARK.md)): **6 / 6 Lean-verified** via automatic S-procedure CBF/ROA synthesis (`organon-sos`) + Order-2 Picard: Quadrotor Hover CBF, Inverted Pendulum Basin of Attraction (`|\theta| \le 1` Auto S-Proc ROA), 3D Rigid-Body Spacecraft Euler Attitude Lyapunov, Autonomous Mobile Robot Velocity CBF, Circular Obstacle Avoidance Auto S-Proc CBF, and Exothermic Bioreactor Thermal Runaway CBF.
  - **CellML 1.0/1.1 Electrophysiology (`crates/organon-cellml`)**: **3 / 3 Lean-verified (`0 sorry`, default `maxRecDepth` & `200k` heartbeats)** with 7-axis SI dimensional auditing and algebraic inlining: `hodgkin_huxley_1952.cellml`, `fitzhugh_nagumo_1961.cellml`, and `noble_cardiac_1962.cellml` (dual-`exp` cardiac Purkinje fiber).
- **Autonomous CEGIS Hard Mode (Baselines + 2-Edge + Zero-Human-Label Noisy Time-Series)** — [`docs/CEGIS_DISCOVERY_BENCHMARK.md`](docs/CEGIS_DISCOVERY_BENCHMARK.md):
  - **Top-1 Exact Recovery `55.0%` (`11/20`)** vs. **Random All-Edges `1.61%` (`34.2×` lift)** and **Shortest-Cycle `25.0%`**; Top-20 = **`85%`**, **`0.53 ms`/model**, **`10 / 10` double-lesion (2-edge) recovery**, and **`3 / 3` exact Rank #1 recovery from raw noisy CSV time series**.
- **`Organon-Bench v1.0` (200 Formal Scientific Verification & RLVR Tasks)** — [`benchmarks/organon_bench/README.md`](benchmarks/organon_bench/README.md):
  - **100 Physics + 100 Systems Biology** tasks with `REFUTABLE` anti-hallucination items and semantic mutation checks. Reference solver: **`200 / 200` (`100.0%`) in `0.20 s`**.
- **Production-Hardened 4-Layer RLVR Gate (`119.6 proofs/s`, Chaos/Soak/5,000-Case Fuzz Verified)**:
  - **Layer 0 (DoS/OOM Guard)** + transparent SIGKILL/OOM auto-respawn + [`scripts/run_sandboxed_daemon.sh`](scripts/run_sandboxed_daemon.sh) (`bwrap --unshare-net` + `ulimit -v`) + **Layer 1 (`36 / 36` exploits blocked)** + **Layer 2 (`7 / 7` raw exploits blocked independently)**.
- **Rattle "Break-to-Prove" Mutation Audit (`30 / 30` = `100%` Kill Rate)** — [`docs/MUTATION_AUDIT_REPORT.md`](docs/MUTATION_AUDIT_REPORT.md):
  - Deliberately injecting 30 plausible bugs across Lean 4 and Rust caught and closed **9 real test/contract gaps** (`M06`, `M07`, `M11`, `M12`, `M15`, `M16`, `M19`, `M21`, `M25`) to maintain **`30 / 30` killed (`0` survivors)**.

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
       v  UNTRUSTED HIGH-SPEED ORACLES (Rust, 17 crates)                                       v  TRUSTED COMPUTING BASE
+----------------------------------------------------+                     +--------------------------------------------------+
| organon-sbml   : exact decimal IR, β-inlining, SI  |                     | lean/src/OrganonKernel/ (3,025 LOC, 0 external   |
| organon-cellml : CellML 1.0/1.1 SI + cardiac ODEs  |                     | deps, Lean 4.16.0, builds < 5s, SHA-256 pinned)  |
| organon-sym    : diff, DAE positivity, Tarjan/DAG  |    .orgnc / .lean   |  ExactRat(div) · Dimensions · Regime · Approx ·  |
| organon-thermo : O(nnz) Farkas + Wegscheider       | ------------------> |  LinearCert · SparseCRNT · Thomas · SOS ·        |
| organon-sos    : Dykstra PSD + Auto S-Proc + LDLT  |                     |  PicardNonlinear (O1/O2/Estrin sin/cos/exp) ·    |
| organon-certgen: Markowitz RREF, NatBST, chunking  |                     |  Prob.Concentration (Markov/Chebyshev/FWER/CME)  |
| organon-falsify: QuickXplain MUS + Reiter HST MCS  |                     +--------------------------------------------------+
| organon-cegis  : Bio (1/2-edge MDL) + SI Physics   |                     | lean/src/OrganonDaemon/ & OrganonAudit/          |
| organon-oed    : interval max-clique optimal exp.  |                     |  trustLevel=0 · loadExts=false · Kernel.isDefEq  |
| organon-dsl    : unified .orgn multi-domain DSL    |                     |  AST set_option guard · OOM auto-respawn · bwrap |
| organon-eval   : DoS + 36-exploit gate + BLAKE3    |                     +--------------------------------------------------+
+----------------------------------------------------+                     | organon-cert (independent < 1ms Rust/WASM        |
                                                                           | micro-checker across 12 payload kinds + AnTT*)   |
                                                                           +--------------------------------------------------+
```

---

## Quickstart (60 Seconds)

```bash
# 1. Build zero-dep Lean 4 TCB + Bridge (< 5s, cross-platform Linux & macOS 26) and Rust binaries
./scripts/build_lean.sh
cargo build --release --bins

# 2. Run the 10-System Physics Benchmark & 6-System Robotics/Control Safety Benchmark (all Lean-verified)
python3 scripts/run_physics_benchmark.py
python3 scripts/run_control_safety_benchmark.py

# 3. Certify a CellML cardiac electrophysiology model (Noble 1962 Purkinje fiber) in Lean 4
./target/release/organon cellml demos/cellml/noble_cardiac_1962.cellml \
  --steps 6 --step-h 1/50 --grid-den 1000 \
  --emit-cert /tmp/noble.orgnc --emit-lean /tmp/noble.lean --run-lean-check

# 4. Run Organon-Bench v1.0 (200 tasks) & Noisy Time-Series E2E Discovery
python3 scripts/eval_organon_bench.py
python3 demos/discovery/run_noisy_timeseries_e2e.py

# 5. Run 30/30 Rattle mutation audit & RLVR Chaos/Soak/5,000-case fuzz suite
python3 scripts/mutation_audit.py
cargo test -p organon-eval --test rlvr_chaos -- --nocapture
```

---

## Agent-Native MCP v2 Server (`organon-mcp`)

Point Claude Code, Cursor, OpenHands, or any MCP-compatible research agent at `organon-mcp` (JSON-RPC 2.0 over stdio — exposes **10 Tools**, **5 Resources**, and **2 Prompts**):

| MCP Tool | Purpose |
| --- | --- |
| `organon_inspect` | Compact (`< 250` tokens) classification, conservation laws, 2nd-Law Farkas, DAE positivity, SI diagnostics (SBML & CellML), Thomas summary |
| `organon_certify` | Generate & cross-verify `.orgnc` certificates + sparse chunked Lean 4 theorems (`NatBST`) |
| `organon_verify_cert` | Independent `< 1 ms` `.orgnc` BLAKE3 + exact-arithmetic micro-checker across all 12 payload kinds (incl. `FwerUnionBound`) |
| `organon_certify_ode` | Coupled nonlinear ODE certifier: Order-1, **Order-2 Taylor-Picard**, and rational/transcendental **`ExprQ` (`div`/`sin`/`cos`/`exp`)** |
| `organon_certify_sos` | **Automatic SOS / Lyapunov ($-\dot{V} \ge 0$) / Auto S-Procedure ROA & Control Barrier Function ($\dot{h}+\alpha h \ge 0$) synthesizer** |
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
├── .github/workflows/        # Live GitHub Actions CI, Release Binaries (Linux/macOS/PyPI), & GitHub Pages
├── lean/                     # Zero-dependency Lean 4 TCB (3,025 LOC), Audit, Warm Daemon & Demos
├── lean-bridge/              # Optional continuous-analysis & Physlib bridge (isolated from TCB)
├── crates/                   # 17-crate Rust workspace (IR, numerics, SBML, CellML, sym, thermo, sos,
│                             # certgen, cert, falsify, cegis, oed, dsl, eval, mcp, cli, wasm)
├── python/organon_gym/       # Zero-dep async Python RLVR & Discovery SDK + live E2E tests
├── benchmarks/               # Organon-Bench v1.0 (200 tasks) + CEGIS baselines/2-edge/timeseries
├── demos/                    # BioModels fetcher + 889-model manifest/report, CellML cardiac/neural, .orgn
├── docs/                     # BIOMODELS_AUDIT_REPORT, BIOMODELS_ERRATA_DOSSIER, PHYSICS_BENCHMARK,
│                             # CONTROL_SAFETY_BENCHMARK, CEGIS_DISCOVERY, MUTATION_AUDIT, figures/
├── scripts/                  # build_lean.sh, run_sandboxed_daemon.sh, run_physics_benchmark.py,
│                             # run_control_safety_benchmark.py, mutation_audit.py (30 mutants), build_wasm.sh
├── web/                      # 100% client-side multi-tab Explorer (889 BioModels + BiGG + Physics + Control)
├── spec/                     # Versioned JSON Schemas (rlvr-protocol-v1, orgnc-v1)
├── skills/organon-science/   # Agent Skill definition (SKILL.md with Break-to-Prove discipline)
├── AGENTS.md                 # Non-negotiable agent & repository invariants
└── THREAT_MODEL.md           # Explicit trust boundaries (including transparent AnTT emitter status)
```

## Security, Threat Model & License

- Read [`THREAT_MODEL.md`](THREAT_MODEL.md) for explicit trust boundaries across every layer.
- Licensed under the Apache License 2.0 ([`LICENSE`](LICENSE)).
