# ORGANON

**The Formal Compiler of Falsifiable Science**

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Version](https://img.shields.io/badge/Release-v0.9.0-0ea5e9.svg)](docs/BENCHMARKS.md)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.16.0%20(0%20deps)-8b5cf6.svg)](lean/lean-toolchain)
[![Rust](https://img.shields.io/badge/Rust-15%20crates-orange.svg)](Cargo.toml)
[![MCP](https://img.shields.io/badge/MCP-8%20Agent%20Tools-10b981.svg)](crates/organon-mcp)

Organon is an open-source, agent-native formal verification and scientific discovery stack for **systems biology, biophysics, dynamical systems, and physics**. It splits scientific reasoning cleanly into high-speed untrusted search engines (Rust) and a **2,047-LOC, zero-dependency Lean 4 Trusted Computing Base (`OrganonKernel`)** paired with an independent `< 1 ms` `.orgnc` micro-checker (Rust & `1.5 MB` client-side WebAssembly).

Instead of asking scientists or AI agents to write raw proof scripts from scratch—or trusting floating-point simulations—Organon compiles standard scientific formats (SBML `.xml` and unified `.orgn`) into **machine-checkable certificates** for conservation laws, 2nd-Law thermodynamics, structural impossibility (Thomas's rules), polynomial stability (SOS), coupled nonlinear ODE enclosures (Picard-Lindelöf), Buckingham $\Pi$ dimensionless groups, and $\delta$-calibrated empirical falsification.

---

## Verified Highlights (Reproducible from This Repository)

- **Zero-Dependency Lean 4 TCB (`OrganonKernel`)**: `2,047 LOC`, zero external dependencies (no `Mathlib`, no `Float`, no `sorry`, no `native_decide`, no `unsafe`), compiles clean in `< 5 s`, TCB SHA-256 pinned in CI (`sha256:50395b9e36f6bb3f10d026a6e0f02603b93d52260cca358c0b800ff91dbb3dfb`). Includes compositional chunked verification (`isSparseConservationCert_append`) and non-vacuity contracts (`nontrivial_conservation_for_all_kinetics`, `buckingham_pi_nontrivial`).
- **125 Curated EMBL-EBI BioModels Audited in `0.167 s` (`749.5 models/s` on 8 threads)** — see [`docs/BIOMODELS_AUDIT_REPORT.md`](docs/BIOMODELS_AUDIT_REPORT.md):
  - `125 / 125` parsed cleanly (`1,991` species, `3,000` reactions, `235` `<functionDefinition>` expressions $\beta$-inlined), discovering **346 exact mass-conservation laws** and **449 independently cross-verified `.orgnc` certificates**.
  - **25 / 25 of the largest published models kernel-verified end-to-end in Lean 4 (`0 sorry`, default 200k heartbeats)** — up to **98 species / 300 reactions / 28 conservation laws** (`BIOMD0000000014`, `0049`, `0087`, `0088`).
  - **20 / 20 boundary positivity violations across 12 classic published models verified as 100% genuine against raw SBML XML (`0` false positives)**: including missing `boundaryCondition="true"` on extracellular `EC` (`Borghans1997` `BIOMD0000000043`–`0045`), missing `[ATP]` substrate dependence in `vPFK` (`Hynne2001`) and `Vpol` (`Galazzo1990`), constant drains (`Teusink2000`, `Chassagnole2001`/`2002`), and **species-mismatch bugs in the 138-reaction `Haberichter2007` cell-cycle model (`BIOMD0000000109`: `rxnY106` consumes `pRbY11` using `pRbY10`, `rxnY127` consumes `Cdk2Y012` using `Cdk2Y102`)**.
- **Hardened RLVR Anti-Reward-Hacking Gate (`36 / 36` Exploits Blocked, `0` False Positives)**:
  - 3-layer defense (`lexer_gate` + warm `organon-daemon` with `trustLevel := 0`, `loadExts := false`, `Kernel.isDefEq` against locked `TargetProp : Prop`, full transitive axiom closure + Semantic Mutation Testing).
  - Blocks `sorry`, `sorryAx`, `admit`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, custom axioms, `unsafe`, `partial`, `opaque`, `@[csimp]`, `@[implemented_by]`, `@[extern]`, `@[init]`, `macro_rules`, `declare_syntax_cat`, `builtin_initialize`, `#eval`, `#guard_msgs`, `set_option`, `import` injection, French quotes, char-literal quote smuggling (`'"'`), raw-string quote smuggling (`r#"""#`), and interpolated-string injection (`s!"{by sorry}"`).
  - **Measured Latency ([`docs/BENCHMARKS.md`](docs/BENCHMARKS.md))**: Warm uncached `OrganonDaemon` **p50 = `37.66 ms`**, **p95 = `41.97 ms`**, **p99 = `51.10 ms`**; BLAKE3 proof-cache **p50 = `0.50 ms`**.
- **Rattle "Break-to-Prove" Mutation Audit (`14 / 14` = `100%` Kill Rate)** — see [`docs/MUTATION_AUDIT_REPORT.md`](docs/MUTATION_AUDIT_REPORT.md):
  - Deliberately injecting 14 plausible compiling bugs across the Lean TCB and core Rust crates exposed 3 real test gaps on Round 1 (`M06` open-system Farkas partition, `M07` balanced `NatBST` right-subtree recursion, `M12` knife-edge OED sensor half-width overlap), all strengthened to **`14 / 14` killed (`0` survivors)**.
- **Genome-Scale Sparse CRNT Scaling ([`docs/BENCHMARKS.md`](docs/BENCHMARKS.md))**:
  - **500 species × 450 reactions (50 exact conservation laws)**: Rust RREF + Farkas + Thomas + 52 `.orgnc` certs in **`1.52 s`**, independent `.orgnc` micro-check in **`44.6 ms` (`0.86 ms/cert`)**, and full Lean 4 kernel verification of all 50 laws across 450 reactions in **`109.3 s`** (`0 sorry`, default heartbeats).

---

## Architecture

```
                        +--------------------------------------------------+
                        |  Scientists / Autonomous AI Agents / RLVR Loops  |
                        |   CLI (organon) · MCP (8 tools) · Python SDK ·   |
                        |       100% Client-Side 1.5 MB WASM Explorer      |
                        +------------------------+-------------------------+
                                                 |
       +-----------------------------------------+-----------------------------------------+
       |                                                                                   |
       v  UNTRUSTED HIGH-SPEED ORACLES (Rust, 15 crates)                                   v  TRUSTED COMPUTING BASE
+----------------------------------------------------+                 +--------------------------------------------------+
| organon-sbml   : exact decimal IR, β-inlining, SI  |                 | lean/src/OrganonKernel/ (2,047 LOC, 0 external   |
| organon-sym    : diff, DAE positivity, Tarjan/DAG  |  .orgnc / .lean | deps, Lean 4.16.0, builds < 5s, SHA-256 pinned)  |
| organon-thermo : exact Bland Simplex Farkas        | --------------> |  ExactRat · Dimensions · Regime · Approx ·       |
| organon-certgen: Markowitz RREF, NatBST, chunking  |                 |  LinearCert · SparseCRNT · Thomas · SOS · Picard |
| organon-falsify: QuickXplain MUS + Reiter HST MCS  |                 +--------------------------------------------------+
| organon-cegis  : Bio + SI-constrained Physics      |                 | lean/src/OrganonDaemon/ & OrganonAudit/          |
| organon-oed    : interval max-clique optimal exp.  |                 |  trustLevel=0 · loadExts=false · Kernel.isDefEq  |
| organon-dsl    : unified .orgn multi-domain DSL    |                 |  full transitive axiom audit · warm p50 37.7ms   |
| organon-eval   : lexer_gate + BLAKE3 cache + RLVR  |                 +--------------------------------------------------+
+----------------------------------------------------+                 | organon-cert (independent < 1ms Rust/WASM        |
                                                                       | micro-checker + AnTT cubical exporter)           |
                                                                       +--------------------------------------------------+
```

---

## Quickstart (60 Seconds)

### 1. Parallel SBML Audit (no Lean installation required)

```bash
cargo build --release --bins
./target/release/organon audit-dir demos/biomodels/models --out-json /tmp/audit.json
./target/release/organon audit demos/biomodels/models/BIOMD0000000010.xml --emit-cert /tmp/kholodenko.orgnc
./target/release/organon verify-cert /tmp/kholodenko.orgnc
```

### 2. Compile & formally verify a `.orgn` biophysics model in Lean 4 + export to AnTT

```bash
(cd lean && lake build OrganonKernel OrganonDemos organon-audit-bin organon-daemon)
./target/release/organon compile demos/physics/biophysics_diffusion.orgn \
  --emit-cert /tmp/biophys.orgnc \
  --emit-lean-dir /tmp/biophys_lean \
  --run-lean-check \
  --lean-dir lean
./target/release/organon export-antt /tmp/biophys.orgnc
```

### 3. Reproduce the 125-BioModels Audit, Mutation Audit & Hardware Benchmarks

```bash
# Fetch 125 curated EMBL-EBI BioModels & run parallel audit (0.17s on 8 threads)
python3 demos/biomodels/fetch_biomodels.py --count 125 --out-dir /tmp/biomodels_125
./target/release/organon audit-dir /tmp/biomodels_125 --out-json /tmp/audit_125.json

# Run 14-mutant Rattle deliberate bug-injection audit (14/14 killed)
python3 scripts/mutation_audit.py

# Run hardware latency & 500-species scaling benchmarks
python3 scripts/run_benchmarks.py

# Run Demo 3 (Autonomous Discovery + Live RLVR)
python3 demos/discovery/run_discovery_demo.py
```

### 4. Use the Python RLVR & Discovery SDK (`organon_gym`)

```python
import asyncio
from organon_gym import OrganonWorkerPool

async def main():
    async with OrganonWorkerPool(binary="./target/release/organon-mcp", workers=4) as pool:
        results = await pool.verify_batch([
            {
                "task_id": "mm_conservation",
                "locked_spec_module": "OrganonDemos.LockedSpecs",
                "locked_target_prop": "OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation",
                "candidate_lean": (
                    "open OrganonKernel.LinearCert OrganonDemos.LockedSpecs in\n"
                    "theorem solution : Target_MM_EnzymeConservation :=\n"
                    "  conservation_for_all_kinetics 4 mmRxns enzymeTree (by decide)\n"
                ),
            }
        ])
        print(results[0])  # RlvrResult(status='VERIFIED', reward=1.0, latency_ms=38, ...)

asyncio.run(main())
```

---

## Agent-Native MCP Server (`organon-mcp`)

Point Claude Code, Cursor, OpenHands, or any MCP-compatible research agent at `organon-mcp` (JSON-RPC 2.0 over stdio):

| MCP Tool | Purpose |
| --- | --- |
| `organon_inspect` | Compact (`< 250` tokens) classification, conservation laws, 2nd-Law Farkas, DAE positivity, SI diagnostics, Thomas summary |
| `organon_certify` | Generate & cross-verify `.orgnc` certificates + sparse chunked Lean 4 theorems (`NatBST`) |
| `organon_verify_cert` | Independent `< 1 ms` `.orgnc` BLAKE3 + exact-arithmetic micro-checker (no Lean needed) |
| `organon_falsify` | $\delta$-calibrated QuickXplain MUS blame isolation & Reiter HST minimal repairs |
| `organon_cegis_repair` | Bio missing-mechanism synthesis & SI-constrained Physics operator discovery |
| `organon_oed_design` | Minimax optimal experimental design maximizing guaranteed hypothesis elimination |
| `organon_verify_lean` | Hardened 3-layer RLVR verifier (36-exploit lexer gate + warm `organon-daemon` + BLAKE3 cache) |
| `organon_mutate_eval` | Semantic Mutation Testing generator for anti-memorization benchmark evaluation |

See [`AGENTS.md`](AGENTS.md) and [`skills/organon-science/SKILL.md`](skills/organon-science/SKILL.md) for agent integration and the mandatory *Break-to-Prove* verification rule, and [`spec/rlvr-protocol-v1.json`](spec/rlvr-protocol-v1.json) + [`spec/orgnc-v1.schema.json`](spec/orgnc-v1.schema.json) for versioned schemas.

---

## Repository Structure

```
organon/
├── lean/                     # Zero-dependency Lean 4 TCB (2,047 LOC), Audit, Warm Daemon & Demos
├── lean-bridge/              # Optional external bridge (isolated from OrganonKernel TCB)
├── crates/                   # 15-crate Rust workspace (IR, numerics, SBML, sym, thermo, certgen,
│                             # cert, falsify, cegis, oed, dsl, eval, mcp, cli, wasm)
├── python/organon_gym/       # Zero-dep async Python RLVR & Discovery SDK + live E2E tests
├── demos/                    # BioModels fetcher + 20 bundled SBML + 125-model report, .orgn, Discovery
├── docs/                     # BIOMODELS_AUDIT_REPORT.md, MUTATION_AUDIT_REPORT.md, BENCHMARKS.md
├── scripts/                  # mutation_audit.py (14 mutants), run_benchmarks.py, build_wasm.sh
├── web/                      # 100% client-side interactive 125-Model Explorer (WASM + Atlas)
├── spec/                     # Versioned JSON Schemas (rlvr-protocol-v1, orgnc-v1)
├── skills/organon-science/   # Agent Skill definition (SKILL.md with Break-to-Prove discipline)
├── AGENTS.md                 # Non-negotiable agent & repository invariants
├── THREAT_MODEL.md           # Explicit trust boundaries & security assumptions
└── ci/github-actions-ci.yml  # Reproducible Lean + Rust + 36/36 Red-Team + 14/14 Mutation + E2E CI
```

## Security, Threat Model & License

- Read [`THREAT_MODEL.md`](THREAT_MODEL.md) for explicit trust boundaries across every layer.
- Licensed under the **Apache License 2.0** ([`LICENSE`](LICENSE)).
