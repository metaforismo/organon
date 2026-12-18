# Organon Performance & Scaling Benchmarks (`v1.0.0`)

All numbers below were measured on an 8-vCPU Linux machine (`15 GB RAM`, CPU-only, zero GPU) using release binaries (`cargo build --release --bins`) and Lean `v4.16.0`. Raw machine-readable outputs live in [`docs/benchmark_results.json`](benchmark_results.json).

## 1. Warm `OrganonDaemon` RLVR Latency & BLAKE3 Proof Cache

Evaluated across `40` distinct uncached Lean 4 proof submissions (full Layer 1 `lexer_gate` + Layer 2 `trustLevel := 0`, `loadExts := false`, `Kernel.isDefEq` against locked `TargetProp : Prop`, parsed-AST `set_option` guard, full transitive axiom closure) followed by `40` identical cache-hit lookups over JSON-RPC stdio (`organon-mcp` -> `organon-daemon`):

| Path | Metric | Measured Latency |
| --- | --- | ---: |
| First call (cold daemon start + load `OrganonKernel` + `LockedSpecs`) | Wall time | `313 ms` |
| Warm uncached verification (`n = 40` distinct proofs, 1 worker) | **p50** | **`34.83 ms`** |
| Warm uncached verification (`n = 40` distinct proofs, 1 worker) | **p95** | **`36.95 ms`** |
| Warm uncached verification (`n = 40` distinct proofs, 1 worker) | **p99** | **`40.18 ms`** |
| Warm uncached verification (`n = 40` distinct proofs, 1 worker) | Mean | `35.10 ms` |
| BLAKE3 content-addressed proof-cache hit (`n = 40`) | **p50 / p95** | **`0.48 ms` / `0.89 ms`** |

## 2. Multi-Worker Sustained RLVR Throughput (`OrganonWorkerPool`)

80 distinct uncached Lean 4 proofs evaluated concurrently across warm worker pools (zero cache hits, full Layer-1 + Layer-2 verification on every proof):

| Warm Workers | Distinct Uncached Proofs | Wall Time | Sustained Throughput | Scaling |
| ---: | ---: | ---: | ---: | ---: |
| `1` | 80 | `2.897 s` | `27.6 proofs/s` | `1.00×` |
| `2` | 80 | `1.448 s` | `55.3 proofs/s` | `2.00×` |
| `4` | 80 | **`0.669 s`** | **`119.6 proofs/s`** | **`4.33×`** |

## 3. Large-Scale Sparse CRNT Scaling (500 Species, 450 Reactions, 50 Conservation Laws)

Synthetic 500-species, 450-reaction coupled metabolic network (`50` exact moiety conservation laws) audited end-to-end — proving kernel-native `Nat.beq`/`Nat.blt` `NatBST` + `colDotTree` zero-weight short-circuiting + decoupled bounds (`conservation_of_bounded_and_zeroDot`) + 40-reaction compositional chunking (`isZeroDotCert_append`) cut Lean 4 verification time by **`2.18×`** (`109.33 s -> 50.09 s`) under default 200,000 heartbeats:

| Stage | Scope | Measured Time |
| --- | --- | ---: |
| Rust exact Markowitz RREF + Farkas + Thomas + `.orgnc` + Lean emission | 500 species × 450 rxns (50 laws, 52 certs) | **`1.47 s`** |
| Independent `.orgnc` micro-checker (`organon verify-cert`) | All 52 BLAKE3-sealed certificates | **`39.01 ms`** (`0.75 ms / cert`) |
| Full Lean 4 kernel verification (`lake env lean`, `0 sorry`, default heartbeats) | All 50 conservation theorems across 450 rxns | **`50.09 s`** (`1.00 s / theorem`, `2.18×` vs v0.9) |

## 4. Parallel Scaling Across 125 Real Curated EMBL-EBI BioModels

Full SBML parse, `<functionDefinition>` $\beta$-inlining, exact Markowitz RREF conservation discovery, exact Bland Simplex 2nd-Law Farkas, symbolic Jacobian + Thomas Tarjan/Harary, DAE-aware positivity audit, SI dimension audit, and independent `.orgnc` micro-check of all `449` emitted certificates:

| Threads | Models Audited | Wall Time | Throughput | Speedup |
| ---: | ---: | ---: | ---: | ---: |
| `1` | 125 | `0.609 s` | `205.2 models/s` | `1.00×` |
| `4` | 125 | `0.196 s` | `636.4 models/s` | `3.11×` |
| `8` | 125 | **`0.167 s`** | **`749.5 models/s`** | **`3.65×`** |

## 5. Client-Side WebAssembly Artifact

- `cargo build --release -p organon-wasm --target wasm32-unknown-unknown` compiles cleanly to a single **`1.5 MB`** `.wasm` binary (`organon_wasm.wasm`) containing the full SBML parser, `.orgn` compiler, and `.orgnc` micro-checker with zero server dependency.

## Reproducing All Benchmarks

```bash
cargo build --release --bins
python3 scripts/run_benchmarks.py
```
