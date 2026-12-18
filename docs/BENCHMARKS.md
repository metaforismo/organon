# Organon Performance & Scaling Benchmarks (`v0.9.0`)

All numbers below were measured on an 8-vCPU Linux machine (`15 GB RAM`, CPU-only, zero GPU) using release binaries (`cargo build --release --bins`) and Lean `v4.16.0`. Raw machine-readable outputs live in [`docs/benchmark_results.json`](benchmark_results.json).

## 1. Warm `OrganonDaemon` RLVR Latency & BLAKE3 Proof Cache

Evaluated across `40` distinct uncached Lean 4 proof submissions (full Layer 1 `lexer_gate` + Layer 2 `trustLevel := 0`, `loadExts := false`, `Kernel.isDefEq` against locked `TargetProp : Prop`, full transitive axiom closure) followed by `40` identical cache-hit lookups over JSON-RPC stdio (`organon-mcp` -> `organon-daemon`):

| Path | Metric | Measured Latency |
| --- | --- | ---: |
| First call (cold daemon start + load `OrganonKernel` + `LockedSpecs`) | Wall time | `623 ms` |
| Warm uncached verification (`n = 40` distinct proofs, 1 worker) | **p50** | **`37.66 ms`** |
| Warm uncached verification (`n = 40` distinct proofs, 1 worker) | **p95** | **`41.97 ms`** |
| Warm uncached verification (`n = 40` distinct proofs, 1 worker) | **p99** | **`51.10 ms`** |
| Warm uncached verification (`n = 40` distinct proofs, 1 worker) | Mean | `38.44 ms` (~26 proofs/s per worker) |
| BLAKE3 content-addressed proof-cache hit (`n = 40`) | **p50 / p95** | **`0.50 ms` / `0.90 ms`** |

## 2. Parallel Scaling Across 125 Real Curated EMBL-EBI BioModels

Full SBML parse, `<functionDefinition>` $\beta$-inlining, exact-rational Markowitz RREF conservation discovery, exact Bland Simplex 2nd-Law Farkas, symbolic Jacobian + Thomas Tarjan/Harary, DAE-aware positivity audit, SI dimension audit, and independent `.orgnc` micro-check of all `449` emitted certificates:

| Threads | Models Audited | Wall Time | Throughput | Speedup |
| ---: | ---: | ---: | ---: | ---: |
| `1` | 125 | `0.609 s` | `205.2 models/s` | `1.00×` |
| `4` | 125 | `0.196 s` | `636.4 models/s` | `3.11×` |
| `8` | 125 | **`0.167 s`** | **`749.5 models/s`** | **`3.65×`** |

## 3. Large-Scale Sparse CRNT Scaling (500 Species, 450 Reactions, 50 Conservation Laws)

Synthetic 500-species, 450-reaction coupled metabolic network (`50` exact moiety conservation laws) audited end-to-end — proving sparse `SparseCol` + balanced `NatBST` + 40-reaction compositional chunking (`isSparseConservationCert_append`) scales without raising Lean's default 200,000-heartbeat budget:

| Stage | Scope | Measured Time |
| --- | --- | ---: |
| Rust exact Markowitz RREF + Farkas + Thomas + `.orgnc` + Lean emission | 500 species × 450 rxns (50 laws, 52 certs) | **`1.52 s`** |
| Independent `.orgnc` micro-checker (`organon verify-cert`) | All 52 BLAKE3-sealed certificates | **`44.62 ms`** (`0.86 ms / cert`) |
| Full Lean 4 kernel verification (`lake env lean`, `0 sorry`, default heartbeats) | All 50 conservation theorems across 450 rxns | **`109.33 s`** (`2.19 s / theorem`) |

## 4. Client-Side WebAssembly Artifact

- `cargo build --release -p organon-wasm --target wasm32-unknown-unknown` compiles cleanly to a single **`1.5 MB`** `.wasm` binary (`organon_wasm.wasm`) containing the full SBML parser, `.orgn` compiler, and `.orgnc` micro-checker with zero server dependency.

## Reproducing All Benchmarks

```bash
cargo build --release --bins
python3 demos/biomodels/fetch_biomodels.py --count 125 --out-dir /tmp/biomodels_125
python3 scripts/run_benchmarks.py
```
