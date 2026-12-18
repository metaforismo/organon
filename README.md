# ORGANON

**The Formal Compiler of Falsifiable Science**

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Release](https://img.shields.io/badge/Release-v1.0.0-0ea5e9.svg)](docs/BENCHMARKS.md)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.16.0%20(0%20deps)-8b5cf6.svg)](lean/lean-toolchain)
[![Rust](https://img.shields.io/badge/Rust-15%20crates-orange.svg)](Cargo.toml)
[![MCP](https://img.shields.io/badge/MCP-9%20Tools%20%2B%20Resources%20%2B%20Prompts-10b981.svg)](crates/organon-mcp)

Organon is an open-source, agent-native formal verification and scientific discovery stack for **systems biology, biophysics, dynamical systems, and physics**. It splits scientific reasoning cleanly into high-speed untrusted search engines (Rust) and a **2,150-LOC, zero-dependency Lean 4 Trusted Computing Base (`OrganonKernel`)** paired with an independent `< 1 ms` `.orgnc` micro-checker (Rust & `1.5 MB` client-side WebAssembly).

Instead of asking scientists or AI agents to write raw proof scripts from scratch—or trusting floating-point simulations—Organon compiles standard scientific formats (SBML `.xml`, unified `.orgn`, and polynomial ODE JSON) into **machine-checkable certificates** for conservation laws, 2nd-Law thermodynamics, structural impossibility (Thomas's rules), polynomial stability (SOS), coupled nonlinear ODE enclosures (Picard-Lindelöf), Buckingham $\Pi$ dimensionless groups, and $\delta$-calibrated empirical falsification.

---

## Verified Highlights (Reproducible from This Repository)

- **Zero-Dependency Lean 4 TCB (`OrganonKernel`)**: `2,150 LOC`, zero external dependencies (no `Mathlib`, no `Float`, no `sorry`, no `native_decide`, no `unsafe`), compiles clean in `< 5 s`, TCB SHA-256 pinned in CI (`sha256:baeb5f4cbf7162b6373c9df4500e7c37267b8ed5abf4e5d4f5c4fbcd896b102f`). Uses kernel-native `Nat.beq`/`Nat.blt` `NatBST`, `colDotTree` zero-weight short-circuiting, decoupled bounds (`conservation_of_bounded_and_zeroDot`), and compositional 40-reaction chunking (`isZeroDotCert_append`) plus non-vacuity contracts (`nontrivial_conservation_for_all_kinetics`, `buckingham_pi_nontrivial`).
- **125 Curated EMBL-EBI BioModels Audited in `0.167 s` (`749.5 models/s` on 8 threads)** — [`docs/BIOMODELS_AUDIT_REPORT.md`](docs/BIOMODELS_AUDIT_REPORT.md):
  - `125 / 125` parsed cleanly (`1,991` species, `3,000` reactions, `235` `<functionDefinition>` expressions $\beta$-inlined), discovering **346 exact mass-conservation laws** and **449 independently cross-verified `.orgnc` certificates**.
  - **25 / 25 largest published models kernel-verified end-to-end in Lean 4 (`0 sorry`, default 200k heartbeats)** — up to **98 species / 300 reactions / 28 conservation laws** (`BIOMD0000000014`, `0049`, `0087`, `0088`).
  - **20 / 20 boundary positivity violations across 12 published models verified as 100% genuine against raw SBML XML (`0` false positives)**, including missing `boundaryCondition="true"` on extracellular `EC` (`Borghans1997` `BIOMD0000000043`–`0045`), missing `[ATP]` substrate dependence in `vPFK` (`Hynne2001`) and `Vpol` (`Galazzo1990`), constant drains (`Teusink2000`, `Chassagnole2001`/`2002`), and **species-mismatch typos in the 138-reaction `Haberichter2007` cell-cycle model (`BIOMD0000000109`)**.
- **Autonomous CEGIS + OED Discovery Across 20 Corrupted Real BioModels** — [`docs/CEGIS_DISCOVERY_BENCHMARK.md`](docs/CEGIS_DISCOVERY_BENCHMARK.md):
  - `20 / 20` (`100%`) corrupted real models pre-certified impossible via `.orgnc` Thomas certificates; `20 / 20` (`100%`) synthesized repairs soundly break impossibility.
  - Blind exact `(src, dst, sign)` recovery: **Top-1 = `55%` (`11/20`)**, **Top-5 = `65%` (`13/20`)**, **Top-10 = `80%` (`16/20`)**, **Top-20 = `85%` (`17/20`)** at **`0.325 ms` / model**, with autonomous OED eliminating **`4 / 5`** competing Top-5 hypotheses per targeted perturbation assay.
- **Hardened 3-Layer RLVR Anti-Reward-Hacking Gate (Defense-in-Depth Verified)**:
  - **Layer 1 (`lexer_gate`)**: **`36 / 36` exploits blocked (`0` false positives)**, including raw-string quote smuggling (`r#"""#`), interpolated strings (`s!"{by sorry}"`), char-literal quote smuggling (`'"'`), nested block comments, and metaprogramming RCE.
  - **Layer 2 (`OrganonDaemon` direct test, `lexer_gate` bypassed)**: **`7 / 7` raw exploits independently rejected** (`sorry`, `native_decide`, custom `axiom`, `opaque`, wrong target type, missing solution, and scoped `set_option ... in ...` via parsed-AST inspection).
  - **Sustained Throughput ([`docs/BENCHMARKS.md`](docs/BENCHMARKS.md))**: Warm uncached **p50 = `34.83 ms`**, **p95 = `36.95 ms`**, **p99 = `40.18 ms`**; BLAKE3 cache **p50 = `0.48 ms`**; 4 warm workers sustain **`119.6 verified Lean 4 proofs/sec`** on CPU.
- **Rattle "Break-to-Prove" Mutation Audit (`18 / 18` = `100%` Kill Rate)** — [`docs/MUTATION_AUDIT_REPORT.md`](docs/MUTATION_AUDIT_REPORT.md):
  - Deliberate bug injection across `OrganonKernel`, `OrganonDaemon`, and all core Rust crates exposed **6 genuine contract/test gaps** (`M06`, `M07`, `M11`, `M12`, `M15`, `M16`) that were closed to achieve **`18 / 18` killed (`0` survivors)**.
- **Genome-Scale Sparse CRNT Scaling ([`docs/BENCHMARKS.md`](docs/BENCHMARKS.md))**:
  - **500 species × 450 reactions (50 exact conservation laws)**: Rust RREF + Farkas + Thomas + 52 `.orgnc` certs in **`1.47 s`**, independent `.orgnc` micro-check in **`39.0 ms` (`0.75 ms/cert`)**, and full Lean 4 kernel verification of all 50 laws across 450 reactions in **`50.09 s`** (`1.00 s/theorem`, `0 sorry`, default heartbeats).

---

## Architecture

```
                        +-----------------------------------------------------+
                        |   Scientists / Autonomous AI Agents / RLVR Loops    |
                        |  CLI (organon) · MCP v2 (9 tools + resources +      |
                        |  prompts) · Python SDK · 1.5 MB Client-Side WASM    |
                        +--------------------------+--------------------------+
                                                   |
       +-------------------------------------------+-------------------------------------------+
       |                                                                                       |
       v  UNTRUSTED HIGH-SPEED ORACLES (Rust, 15 crates)                                       v  TRUSTED COMPUTING BASE
+----------------------------------------------------+                     +--------------------------------------------------+
| organon-sbml   : exact decimal IR, β-inlining, SI  |                     | lean/src/OrganonKernel/ (2,150 LOC, 0 external   |
| organon-sym    : diff, DAE positivity, Tarjan/DAG  |    .orgnc / .lean   | deps, Lean 4.16.0, builds < 5s, SHA-256 pinned)  |
| organon-thermo : exact Bland Simplex Farkas        | ------------------> |  ExactRat · Dimensions · Regime · Approx ·       |
| organon-certgen: Markowitz RREF, NatBST, chunking  |                     |  LinearCert · SparseCRNT · Thomas · SOS · Picard |
| organon-falsify: QuickXplain MUS + Reiter HST MCS  |                     +--------------------------------------------------+
| organon-cegis  : Bio (1/2-edge MDL) + SI Physics   |                     | lean/src/OrganonDaemon/ & OrganonAudit/          |
| organon-oed    : interval max-clique optimal exp.  |                     |  trustLevel=0 · loadExts=false · Kernel.isDefEq  |
| organon-dsl    : unified .orgn multi-domain DSL    |                     |  AST set_option guard · 119.6 proofs/s (4x CPU)  |
| organon-eval   : 36-exploit gate + BLAKE3 + RLVR   |                     +--------------------------------------------------+
+----------------------------------------------------+                     | organon-cert (independent < 1ms Rust/WASM        |
                                                                           | micro-checker + AnTT cubical exporter)           |
                                                                           +--------------------------------------------------+
```

---

## Quickstart (60 Seconds)

```bash
# 1. Build zero-dep Lean 4 TCB + warm daemon (< 5s) and release Rust binaries
(cd lean && lake build OrganonKernel OrganonDemos organon-audit-bin organon-daemon)
cargo build --release --bins

# 2. Parallel SBML audit (no Lean needed unless --run-lean-check is passed)
./target/release/organon audit-dir demos/biomodels/models --out-json /tmp/audit.json

# 3. Compile & Lean-4-verify .orgn biophysics + export to AnTT
./target/release/organon compile demos/physics/biophysics_diffusion.orgn \
  --emit-cert /tmp/biophys.orgnc --emit-lean-dir /tmp/biophys_lean --run-lean-check --lean-dir lean
./target/release/organon export-antt /tmp/biophys.orgnc

# 4. Run 20-corrupted-BioModels autonomous CEGIS + OED discovery benchmark
python3 demos/biomodels/fetch_biomodels.py --count 60 --max-id 80 --out-dir /tmp/biomodels_cegis
./target/release/organon cegis-bench /tmp/biomodels_cegis --limit 20 --out-json /tmp/cegis.json

# 5. Run 18/18 Rattle mutation audit & hardware scaling benchmarks
python3 scripts/mutation_audit.py
python3 scripts/run_benchmarks.py
```

---

## Agent-Native MCP v2 Server (`organon-mcp`)

Point Claude Code, Cursor, OpenHands, or any MCP-compatible research agent at `organon-mcp` (JSON-RPC 2.0 over stdio — exposes **9 Tools**, **5 Resources**, and **2 Prompts**):

| MCP Tool | Purpose |
| --- | --- |
| `organon_inspect` | Compact (`< 250` tokens) classification, conservation laws, 2nd-Law Farkas, DAE positivity, SI diagnostics, Thomas summary |
| `organon_certify` | Generate & cross-verify `.orgnc` certificates + sparse chunked Lean 4 theorems (`NatBST`) |
| `organon_verify_cert` | Independent `< 1 ms` `.orgnc` BLAKE3 + exact-arithmetic micro-checker (zero Lean dependency) |
| `organon_certify_ode` | Coupled nonlinear polynomial ODE Picard-Lindelöf interval trajectory certifier (`.orgnc` + optional Lean 4) |
| `organon_falsify` | $\delta$-calibrated QuickXplain MUS blame isolation & Reiter HST minimal repairs |
| `organon_cegis_repair` | Bio missing-mechanism synthesis (1/2-edge MDL) & SI-constrained Physics operator discovery |
| `organon_oed_design` | Minimax optimal experimental design maximizing guaranteed hypothesis elimination |
| `organon_verify_lean` | Hardened 3-layer RLVR verifier (36-exploit lexer gate + Layer-2 `OrganonDaemon` + BLAKE3 cache) |
| `organon_mutate_eval` | Semantic Mutation Testing generator for anti-memorization benchmark evaluation |

- **MCP Resources (`resources/list`)**: `organon://docs/agents`, `organon://docs/skill`, `organon://docs/threat-model`, `organon://spec/rlvr-v1`, `organon://spec/orgnc-v1`.
- **MCP Prompts (`prompts/list`)**: `scientific_breakthrough_loop`, `break_to_prove_audit`.

---

## Repository Structure

```
organon/
├── lean/                     # Zero-dependency Lean 4 TCB (2,150 LOC), Audit, Warm Daemon & Demos
├── lean-bridge/              # Optional external bridge (isolated from OrganonKernel TCB)
├── crates/                   # 15-crate Rust workspace (IR, numerics, SBML, sym, thermo, certgen,
│                             # cert, falsify, cegis, oed, dsl, eval, mcp, cli, wasm)
├── python/organon_gym/       # Zero-dep async Python RLVR & Discovery SDK + live E2E tests
├── benchmarks/               # 20-corrupted-BioModels autonomous CEGIS + OED benchmark output
├── demos/                    # BioModels fetcher + 20 bundled SBML + 125-model report, .orgn, Discovery
├── docs/                     # BIOMODELS_AUDIT_REPORT, CEGIS_DISCOVERY_BENCHMARK, MUTATION_AUDIT, BENCHMARKS
├── scripts/                  # mutation_audit.py (18 mutants), run_benchmarks.py, build_wasm.sh
├── web/                      # 100% client-side interactive 125-Model Explorer (WASM + Atlas)
├── spec/                     # Versioned JSON Schemas (rlvr-protocol-v1, orgnc-v1)
├── skills/organon-science/   # Agent Skill definition (SKILL.md with Break-to-Prove discipline)
├── AGENTS.md                 # Non-negotiable agent & repository invariants
├── THREAT_MODEL.md           # Explicit trust boundaries & security assumptions
└── ci/github-actions-ci.yml  # Reproducible Lean + Rust + 36/36 + 7/7 L2 + 18/18 Mutation + E2E CI
```

## Security, Threat Model & License

- Read [`THREAT_MODEL.md`](THREAT_MODEL.md) for explicit trust boundaries across every layer.
- Licensed under the **Apache License 2.0** ([`LICENSE`](LICENSE)).
