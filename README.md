# ORGANON

**The Formal Compiler of Falsifiable Science**

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.16.0%20(0%20deps)-8b5cf6.svg)](lean/lean-toolchain)
[![Rust](https://img.shields.io/badge/Rust-15%20crates-orange.svg)](Cargo.toml)
[![MCP](https://img.shields.io/badge/MCP-8%20Agent%20Tools-10b981.svg)](crates/organon-mcp)

Organon is an open-source, agent-native formal verification and scientific discovery stack for **systems biology, biophysics, dynamical systems, and physics**. It splits scientific reasoning cleanly into untrusted high-speed search engines (Rust) and a **1,990-LOC, zero-dependency Lean 4 Trusted Computing Base (`OrganonKernel`)** paired with an independent `< 1 ms` `.orgnc` micro-checker (Rust/WASM).

Instead of asking scientists or LLMs to write raw proof scripts by hand—or trusting floating-point approximations—Organon compiles standard scientific formats (SBML `.xml` and unified `.orgn`) into **machine-checkable certificates** for conservation laws, 2nd-Law thermodynamics, structural impossibility (Thomas's rules), polynomial stability (SOS), coupled nonlinear ODE enclosures (Picard-Lindelöf), Buckingham $\Pi$ dimensionless groups, and $\delta$-calibrated empirical falsification.

---

## Verified Highlights (Reproducible from This Repository)

- **Zero-Dependency Lean 4 TCB (`OrganonKernel`)**: `1,990 LOC`, zero external dependencies (no `Mathlib`, no `Float`, no `sorry`, no `native_decide`, no `unsafe`), compiles clean in `< 5 s`, TCB digest pinned in CI (`sha256:d7ac1a8f666282b2af7039e6c0dea4bf4f2914ffd10ffee16b49b2efb0a36d17`).
- **20 Real Published EMBL-EBI BioModels Audited in `0.45 s`**:
  - Discovered and cross-verified **49 exact mass-conservation laws** and **66 `.orgnc` certificates**, $\beta$-inlining 4 SBML `<functionDefinition>` expressions automatically.
  - **5 published models kernel-verified end-to-end in Lean 4** (`BIOMD0000000001`, `BIOMD0000000002`, `BIOMD0000000005`, `BIOMD0000000009` with 11 conservation laws, `BIOMD0000000010` Kholodenko MAPK) with `0 sorry`.
  - **Genuine boundary positivity violations detected in classic published models**:
    - `Hynne2001_Glycolysis` (`BIOMD0000000061`): `vPFK` consumes `ATP` with strictly positive flux even at `[ATP] = 0`.
    - `Teusink2000_Glycolysis` (`BIOMD0000000064`): constant-flux branches (`vGLYCO`, `vTreha`, `vSUC`) drive `[G6P]`/`[P]` negative at zero concentration (while DAE-coupled `AssignmentRule` fluxes such as `vATP` are respected with zero false positives).
  - **2nd-Law Farkas thermodynamic partition**: separates closed internal reactions from boundary-driven exchange fluxes so open systems are never falsely flagged, while proving non-equilibrium futile cycles (e.g. unmodeled ATP hydrolysis in reduced MAPK cascades) carry an explicit Farkas flux certificate.
- **Hardened RLVR Anti-Reward-Hacking Gate (27/27 Exploits Blocked, `0` False Positives)**:
  - 3-layer defense (`lexer_gate` + warm `organon-daemon` with `trustLevel := 0`, `loadExts := false`, `Kernel.isDefEq` against locked `TargetProp : Prop`, full transitive axiom closure + Semantic Mutation Testing).
  - Warm daemon verifies proofs in **~30–60 ms** (`<= 5 ms` on BLAKE3 proof-cache hit).
  - Blocks `sorry`, `sorryAx`, `admit`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, custom axioms, `unsafe`, `partial`, `opaque`, `@[csimp]`, `@[implemented_by]`, `@[extern]`, `@[init]`, `macro`/`elab`, `#eval`, `set_option`, `import` injection, French quotes, and char-literal quote smuggling (`'"'`).
- **Kernel-Agnostic `.orgnc` Certificates + Multi-Prover Export**:
  - 9 exact certificate payloads sealed with BLAKE3 (binding schema version, model ID, `tcb_hash`, and payload), independently checkable in `< 1 ms` without Lean installed, and exportable to **AnTT** (Cartesian Cubical Type Theory) as well as Lean 4.
- **Autonomous Scientific Discovery Loop**:
  - `organon_inspect` $\to$ `organon_falsify` (QuickXplain + Reiter HST at explicit sensor risk $\delta$) $\to$ `organon_cegis_repair` (Bio regulatory synthesis + SI-constrained Physics CEGIS recovering the relativistic correction $\frac{3}{8} m v^4 / c^2$) $\to$ `organon_oed_design` (worst-case hypothesis elimination) $\to$ `organon_certify` / `organon_verify_cert`.

---

## Architecture

```
                        +--------------------------------------------------+
                        |  Scientists / Autonomous AI Agents / RLVR Loops  |
                        |   CLI (organon) · MCP (8 tools) · Python SDK ·   |
                        |         100% Client-Side WASM Explorer           |
                        +------------------------+-------------------------+
                                                 |
       +-----------------------------------------+-----------------------------------------+
       |                                                                                   |
       v  UNTRUSTED HIGH-SPEED ORACLES (Rust, 15 crates)                                   v  TRUSTED COMPUTING BASE
+----------------------------------------------------+                 +--------------------------------------------------+
| organon-sbml   : exact decimal IR, β-inlining, SI  |                 | lean/src/OrganonKernel/ (1,990 LOC, 0 external   |
| organon-sym    : diff, DAE positivity, Tarjan/DAG  |  .orgnc / .lean | deps, Lean 4.16.0, builds < 5s, SHA-256 pinned)  |
| organon-thermo : exact Bland Simplex Farkas        | --------------> |  ExactRat · Dimensions · Regime · Approx ·       |
| organon-certgen: sparse Markowitz RREF, NatBST     |                 |  LinearCert · SparseCRNT · Thomas · SOS · Picard |
| organon-falsify: QuickXplain MUS + Reiter HST MCS  |                 +--------------------------------------------------+
| organon-cegis  : Bio + SI-constrained Physics      |                 | lean/src/OrganonDaemon/ & OrganonAudit/          |
| organon-oed    : interval max-clique optimal exp.  |                 |  trustLevel=0 · loadExts=false · Kernel.isDefEq  |
| organon-dsl    : unified .orgn multi-domain DSL    |                 |  full transitive axiom audit · warm ~35ms JSONL  |
| organon-eval   : lexer_gate + BLAKE3 cache + RLVR  |                 +--------------------------------------------------+
+----------------------------------------------------+                 | organon-cert (independent < 1ms Rust/WASM        |
                                                                       | micro-checker + AnTT cubical exporter)           |
                                                                       +--------------------------------------------------+
```

---

## Quickstart (60 Seconds)

### 1. Audit an SBML model (no Lean installation required)

```bash
cargo build --bins
./target/debug/organon audit demos/biomodels/models/BIOMD0000000010.xml \
  --emit-cert /tmp/kholodenko.orgnc
./target/debug/organon verify-cert /tmp/kholodenko.orgnc
```

### 2. Compile & formally verify a `.orgn` biophysics model in Lean 4 + export to AnTT

```bash
(cd lean && lake build OrganonKernel OrganonDemos organon-audit-bin organon-daemon)
./target/debug/organon compile demos/physics/biophysics_diffusion.orgn \
  --emit-cert /tmp/biophys.orgnc \
  --emit-lean-dir /tmp/biophys_lean \
  --run-lean-check \
  --lean-dir lean
./target/debug/organon export-antt /tmp/biophys.orgnc
```

### 3. Run all 3 Launch Demos

```bash
# Demo 1: Audit 20 real curated EMBL-EBI BioModels + Lean 4 kernel cross-check
python3 demos/biomodels/audit_biomodels.py

# Demo 2: Verify all 3 Lean 4 Physics Demos (Higgs SOS, Regime/Buckingham Pi, Coupled Nonlinear Picard ODE)
(cd lean && lake build OrganonDemos)

# Demo 3: Autonomous Discovery Loop (Inspect -> Falsify -> Bio/Physics CEGIS -> OED -> Live RLVR)
python3 demos/discovery/run_discovery_demo.py
```

### 4. Use the Python RLVR & Discovery SDK (`organon_gym`)

```python
import asyncio
from organon_gym import OrganonWorkerPool

async def main():
    async with OrganonWorkerPool(binary="./target/debug/organon-mcp", workers=4) as pool:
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
        print(results[0])  # RlvrResult(status='VERIFIED', reward=1.0, ...)

asyncio.run(main())
```

---

## Agent-Native MCP Server (`organon-mcp`)

Point Claude Code, Cursor, OpenHands, or any MCP-compatible research agent at `organon-mcp` (JSON-RPC 2.0 over stdio):

| MCP Tool | Purpose |
| --- | --- |
| `organon_inspect` | Compact (< 250 tokens) classification, conservation laws, 2nd-Law Farkas, DAE positivity, SI diagnostics, Thomas summary |
| `organon_certify` | Generate & cross-verify `.orgnc` certificates + sparse Lean 4 theorems (`NatBST`) |
| `organon_verify_cert` | Independent `< 1 ms` `.orgnc` BLAKE3 + exact-arithmetic micro-checker (no Lean needed) |
| `organon_falsify` | $\delta$-calibrated QuickXplain MUS blame isolation & Reiter HST minimal repairs |
| `organon_cegis_repair` | Bio missing-mechanism synthesis & SI-constrained Physics operator discovery |
| `organon_oed_design` | Minimax optimal experimental design maximizing guaranteed hypothesis elimination |
| `organon_verify_lean` | Hardened 3-layer RLVR verifier (lexer gate + warm `organon-daemon` + BLAKE3 cache) |
| `organon_mutate_eval` | Semantic Mutation Testing generator for anti-memorization benchmark evaluation |

See [`AGENTS.md`](AGENTS.md) and [`skills/organon-science/SKILL.md`](skills/organon-science/SKILL.md) for agent integration instructions, and [`spec/rlvr-protocol-v1.json`](spec/rlvr-protocol-v1.json) + [`spec/orgnc-v1.schema.json`](spec/orgnc-v1.schema.json) for formal protocol schemas.

---

## Repository Structure

```
organon/
├── lean/                     # Zero-dependency Lean 4 TCB (1,990 LOC), Audit, Warm Daemon & Demos
│   └── src/
│       ├── OrganonKernel/    # ExactRat, Dimensions, Regime, Approx, LinearCert, Bio/, Poly/, Dynamics/
│       ├── OrganonAudit/     # Offline hardened checker (trustLevel=0, loadExts=false)
│       ├── OrganonDaemon/    # Warm JSONL daemon (~35ms verification, full transitive axiom walk)
│       └── OrganonDemos/     # LockedSpecs, PhysicsHiggsSOS, PhysicsRegimePi, PhysicsPicardODE
├── lean-bridge/              # Optional external bridge (isolated from OrganonKernel TCB)
├── crates/                   # 15-crate Rust workspace (IR, numerics, SBML, sym, thermo, certgen,
│                             # cert, falsify, cegis, oed, dsl, eval, mcp, cli, wasm)
├── python/organon_gym/       # Zero-dep async Python RLVR & Discovery SDK + live E2E tests
├── demos/                    # 20 real EMBL-EBI BioModels, .orgn Biophysics, Discovery Loop
├── web/                      # 100% client-side interactive Scientific Explorer (WASM + Atlas)
├── spec/                     # Versioned JSON Schemas (rlvr-protocol-v1, orgnc-v1)
├── skills/organon-science/   # Agent Skill definition (SKILL.md)
├── AGENTS.md                 # Non-negotiable agent & repository invariants
├── THREAT_MODEL.md           # Explicit trust boundaries & security assumptions
└── ci/github-actions-ci.yml  # Reproducible Lean + Rust + 27/27 Red-Team + E2E CI template (copy to .github/workflows/ci.yml)
```

## Security, Threat Model & License

- Read [`THREAT_MODEL.md`](THREAT_MODEL.md) for explicit trust boundaries across every layer.
- Licensed under the **Apache License 2.0** ([`LICENSE`](LICENSE)).
