# ORGANON

**Formal Verification & Structural Bug Auditor for Systems Biology, with Kernel-Sound Mathematical Extensions**

[![CI](https://github.com/metaforismo/organon/actions/workflows/ci.yml/badge.svg)](https://github.com/metaforismo/organon/actions/workflows/ci.yml)
[![Pages](https://github.com/metaforismo/organon/actions/workflows/pages.yml/badge.svg)](https://metaforismo.github.io/organon/)
[![Release](https://github.com/metaforismo/organon/actions/workflows/release.yml/badge.svg)](https://github.com/metaforismo/organon/releases)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.16.0%20(0%20deps)-8b5cf6.svg)](lean/lean-toolchain)

**[Live Client-Side WebAssembly Explorer (889 BioModels + BiGG *E. coli*) &rarr;](https://metaforismo.github.io/organon/)** · **[Pre-compiled Binaries (Linux / macOS ARM64 / Python Wheel) &rarr;](https://github.com/metaforismo/organon/releases)**

Organon splits scientific verification into **fast untrusted search/parsing engines (Rust)** and a **4,113-LOC, zero-dependency Lean 4 Trusted Computing Base (`OrganonKernel`)** paired with an independent `< 1 ms` `.orgnc` exact-arithmetic micro-checker (Rust & 1.5 MB WebAssembly).

---

## Clear Scope: Core vs. Research Extensions

We deliberately separate what is **battle-tested on real published scientific corpora** from **kernel-sound research modules** and **explicit limitations**:

### 1. Core (Production-Validated on Real Published Corpora) — SBML & Systems Biology Auditing
- **Exact Mass-Conservation Laws (`OrganonKernel.LinearCert`, Lean 4 `0 sorry`)**: Exact `BigRational` Markowitz RREF -> sparse `NatBST` certificates verified in pure Lean 4 Init across real biological models (zero `f64` conversion before exact linear algebra).
- **889 / 889 Curated EMBL-EBI BioModels Audited in `3.94 s`** (`225.4 models/s` on 8 threads, `0` parse errors) — [`docs/BIOMODELS_AUDIT_REPORT.md`](docs/BIOMODELS_AUDIT_REPORT.md):
  - **22,327 species**, **27,878 reactions**, **7,598 `<functionDefinition>` expressions $\beta$-inlined**, **3,365 exact mass-conservation laws**, **4,081 cross-verified `.orgnc` certificates**.
  - **Full 72-Model Boundary Positivity Audit (Zero Guesswork)** — [`demos/biomodels/positivity_72_audit.json`](demos/biomodels/positivity_72_audit.json) & [`docs/BIOMODELS_ERRATA_DOSSIER.md`](docs/BIOMODELS_ERRATA_DOSSIER.md):
    - **54 / 72 (`75.0%`)** confirmed **total-ODE boundary violations** ($d[S]/dt = \sum_j N_{ij} v_j < 0$ witnessed on the positive-orthant boundary face $[S] = 0$; **33 / 54** already negative directly at the SBML's published initial parameters with $[S]=0$), including verifiable copy-paste species typos in `BIOMD0000000109` (`Haberichter2007`, `rxnY106` consumes `pRbY11` using `pRbY10`; `rxnY127` consumes `Cdk2Y012` using `Cdk2Y102` — reproduce in 1 command: `python3 demos/biomodels/reproduce_biomd109_bug.py`) and missing `[SOS]` substrate in `BIOMD0000000648` (`Padala2017`, `v5`).
    - **12 / 72 (`16.7%`)** confirmed **single-reaction non-vanishing rate** ($v_r([S]=0) > 0$), masked in the total ODE at tested boundary points by an independent production reaction.
    - **6 / 72 (`8.3%`)** **CellDesigner/COPASI `EmptySet` (`SBO:0000291` / `null`) curation defects** missing `boundaryCondition="true"` — now explicitly tagged `EMPTYSET_MISSING_BC` (`is_empty_set_placeholder: true`) separately from kinetic bugs.
    - **0 / 222 (`0.0%`)** symbolic sign errors when evaluating the raw SBML MathML of all 222 real-species alerts at $[S] = 0$.
  - **Wegscheider Detailed-Balance Audit**: **75** cycle mismatches across **22** published models (**18** major $|\ln \prod K_{\text{eq}}^w| \ge 0.05$ after filtering unequal-volume multi-compartment transport, e.g., `BIOMD0000000404` `Bray1993`, `BIOMD0000000151` `Singh2006`, `BIOMD0000000667` `Hornberg2005`).
- **BiGG Genome-Scale *E. coli* Metabolic Reconstructions**:
  - `e_coli_core` (72 sp, 95 rxns): **`0.012 s`**, 5 cofactor laws (`NAD`, `NADP`, `Q8`, `ATP/ADP/AMP`, `CoA`), Lean 4 `0 sorry`.
  - `iJO1366` (1,805 sp, 2,583 rxns, 10 MB XML): **`0.789 s`**, 39 exact laws, 41 `.orgnc` certs.
  - `iML1515` (1,877 sp, 2,712 rxns, 11 MB XML): **`0.698 s`**, 32 exact laws, 34 `.orgnc` certs.

### 2. Kernel-Sound Mathematical & Agent Extensions (Research Modules)
Built on the same zero-dependency Lean 4 TCB (`4,113 LOC`, SHA-256 `5d26c0dd96bed393d60a09a4a3d8e9c59d3f9e76f0a8e2cc4f9f309981f78492`):
- **Universal Ordered-Ring SOS / Positivstellensatz (`OrganonKernel.Poly.SOS` + `organon-sos`)**:
  - `positivstellensatz_sound_ring` and `positivstellensatz_sound_scaled_ring` prove non-negativity of the **unscaled** target polynomial over **every `OrderedCommRing R`** — instantiated inside `OrganonKernel` for **`ExactRat` ($\mathbb{Q}^n$)** and `Int` ($\mathbb{Z}^n$), and applicable to $\mathbb{R}^n$ whenever an external `OrderedCommRing ℝ` instance is supplied (NOT limited to integer lattice points).
  - Automatic Dykstra PSD + Gatermann-Parrilo sign-symmetry reduction + exact rational pivoted `LDL^T` + Auto S-Procedure multiplier search (`organon sos`), verified across 10 nonlinear physics systems ([`docs/PHYSICS_BENCHMARK.md`](docs/PHYSICS_BENCHMARK.md)) and 6 robotics/control CBF & ROA benchmarks ([`docs/CONTROL_SAFETY_BENCHMARK.md`](docs/CONTROL_SAFETY_BENCHMARK.md)).
- **Order-2 Taylor-Picard & Estrin Depth-3 Transcendental ODEs (`PicardNonlinear` + `organon-cellml`)**:
  - Exact rational interval enclosures (Order-1, Order-2 Taylor-Picard cutting Van der Pol wrapping `44.3×`, and Estrin depth-3 `sin`/`cos`/`exp`/`div`), verified on 3 CellML 1.0/1.1 cardiac/neural demos (`hodgkin_huxley_1952`, `fitzhugh_nagumo_1961`, `noble_cardiac_1962`, all Lean 4 `0 sorry` under default `maxRecDepth` & `200k` heartbeats).
  - *Exact scope:* `OrganonKernel` proves discrete rational Taylor-Lagrange / box invariance unconditionally for polynomial (`coupledStep_sound`, `coupledStep2_sound`, with `polyVarsBounded`) and rational $P/Q$ (`coupledRatStep_sound`) fields, and proves structural soundness for all 10 `ExprQ` constructors (`evalExprInterval_sound`, `coupledExprStep_sound`) polymorphically over any ordered-field carrier `RealEvalBackend R` (e.g., `R := ℝ` without any rational-codomain obstruction on `sin`/`cos`/`exp`). [`lean-bridge/`](lean-bridge/OrganonBridge/ContinuousODE.lean) is an isolated, uninstantiated order-embedding & `Physlib` dimension skeleton (Mathlib intentionally kept out of CI; continuous real-analysis `HasDerivAt` lifting is not yet instantiated).
- **Stochastic Concentration & CME (`OrganonKernel.Prob.Concentration`)**:
  - Exact rational finite-distribution Markov and Chebyshev inequalities, Bonferroni FWER budget verification (`fwer_union_bound`, conditioned on subadditivity as a hypothesis, with `FwerUnionBound` `.orgnc` payload), and exact sample-path algebraic copy-number conservation for discrete reaction firing vectors (`cme_stochastic_conservation`).
- **Thomas Signed-Graph Preconditions & Buckingham Π (`Bio.Thomas`, `LinearCert`)**:
  - Machine-checked signed-graph topological preconditions (acyclic / balanced signed interaction graphs) and dimensionless-monomial exponent cancellation (`c^T A = 0`).
- **Autonomous Falsification, CEGIS, OED & RLVR Gate (`organon-falsify`, `organon-cegis`, `organon-oed`, `organon-eval`, `organon-mcp`)**:
  - QuickXplain MUS blame isolation, 1/2-edge Bio CEGIS (`55%` Top-1 vs `1.61%` random baseline across 20 lesioned BioModels, `3/3` noisy CSV time-series E2E), Minimax OED, and a 4-layer RLVR verification daemon (`organon-daemon`, pre-elaboration AST gate + proof-aliasing rejection + warm `p50 ≈ 32–38 ms`).

### 3. Explicit Limitations & Honest Status (No Hype)
- **Self-Authored Regression Suites:** The `36 / 36` Layer-1 red-team suite, `13 / 13` Layer-2 daemon suite, and `34 / 34` Rattle mutation audit ([`docs/MUTATION_AUDIT_REPORT.md`](docs/MUTATION_AUDIT_REPORT.md)) are **in-repo regression and hardening suites**, not an independent third-party security audit.
- **`Organon-Bench v1.0` (`200 / 200`):** The reported `200 / 200` score is the **deterministic reference solver sanity check** verifying benchmark solvability and schema integrity — **no frontier LLM evaluation has been published yet**.
- **AnTT Exporter (`organon export-antt`):** Experimental structural emitter validated for syntax and BLAKE3 binding; upstream round-trip type-checking against Anthropic's `antt` binary is not yet in CI.
- **EMBL-EBI Curator Confirmation:** The bugs in [`docs/BIOMODELS_ERRATA_DOSSIER.md`](docs/BIOMODELS_ERRATA_DOSSIER.md) are verified directly against the published SBML XML files, pending upstream curator confirmation.

---

## Quickstart

### Option A — Pre-compiled Binaries (Zero Build)
Download `organon-linux-x86_64.tar.gz` or `organon-macos-arm64.tar.gz` from [GitHub Releases](https://github.com/metaforismo/organon/releases), or run the client-side WebAssembly Explorer directly at https://metaforismo.github.io/organon/.

### Option B — Build From Source
```bash
# 1. Build zero-dep Lean 4 TCB + Bridge (< 5s, cross-platform Linux & macOS 26) and Rust binaries
./scripts/build_lean.sh
cargo build --release --bins

# 2. Reproduce the BIOMD0000000109 (Haberichter2007) SBML species-mismatch bug in 1 second
python3 demos/biomodels/reproduce_biomd109_bug.py

# 3. Audit SBML models (no Lean required unless --run-lean-check is passed)
./target/release/organon audit demos/biomodels/models/BIOMD0000000010.xml --emit-cert /tmp/kholodenko.orgnc
./target/release/organon verify-cert /tmp/kholodenko.orgnc
./target/release/organon audit-dir demos/biomodels/models --out-json /tmp/audit.json

# 4. Run benchmarks & verification suites
python3 scripts/run_physics_benchmark.py          # 10 nonlinear physics systems (Lean 4)
python3 scripts/run_control_safety_benchmark.py   # 6 robotics/control CBF & ROA systems (Lean 4)
python3 scripts/mutation_audit.py                 # 34/34 Rattle break-to-prove mutation suite
```

---

## Agent-Native MCP Server (`organon-mcp`) & Environment Variables

`organon-mcp` speaks JSON-RPC 2.0 over stdio (**10 Tools**, **5 Resources**, **2 Prompts**) and automatically discovers `lean/` and `organon-daemon` by walking up from the working directory or executable location.

Run `./target/release/organon-mcp --help` to inspect all optional environment variables:

| Environment Variable | Required? | Default Behavior |
| --- | --- | --- |
| `ORGANON_LEAN_DIR` | No | Auto-discovered by walking ancestors for `lean/lakefile.lean` (fallback `./lean`) |
| `ORGANON_DAEMON_BIN` | No | `<ORGANON_LEAN_DIR>/.lake/build/bin/organon-daemon` |
| `ORGANON_TCB_HASH` | No | `organon-kernel-<version>` |

| MCP Tool | Purpose |
| --- | --- |
| `organon_inspect` | Compact (`< 250` tokens) classification, conservation laws, Farkas, positivity (separating `EMPTYSET_MISSING_BC`), SI diagnostics (SBML & CellML), Thomas summary |
| `organon_certify` | Generate & cross-verify `.orgnc` certificates + sparse chunked Lean 4 theorems (`NatBST`) |
| `organon_verify_cert` | Independent `< 1 ms` `.orgnc` BLAKE3 + exact-arithmetic micro-checker across all 12 payload kinds |
| `organon_certify_ode` | Coupled nonlinear ODE certifier: Order-1, Order-2 Taylor-Picard, and Estrin `ExprQ` (`div`/`sin`/`cos`/`exp`) |
| `organon_certify_sos` | Automatic SOS / Lyapunov / Auto S-Procedure ROA & CBF synthesizer (proved over `OrderedCommRing` & `ExactRat` $\mathbb{Q}^n$) |
| `organon_falsify` | $\delta$-calibrated QuickXplain MUS blame isolation & Reiter HST minimal repairs |
| `organon_cegis_repair` | Bio missing-mechanism synthesis (1/2-edge MDL) & SI-constrained Physics operator discovery |
| `organon_oed_design` | Minimax optimal experimental design maximizing guaranteed hypothesis elimination |
| `organon_verify_lean` | Hardened 4-layer RLVR verifier (DoS guard + 36-exploit lexer + Layer-2 `OrganonDaemon` + auto-respawn + BLAKE3 cache) |
| `organon_mutate_eval` | Semantic Mutation Testing generator for anti-memorization evaluation |

---

## Security, Threat Model & License

- Read [`THREAT_MODEL.md`](THREAT_MODEL.md) for explicit trust boundaries across every layer and [`AGENTS.md`](AGENTS.md) for engineering invariants.
- Licensed under the Apache License 2.0 ([`LICENSE`](LICENSE)).
