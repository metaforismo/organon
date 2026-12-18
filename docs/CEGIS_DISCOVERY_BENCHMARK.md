# Organon Autonomous CEGIS + OED Discovery Benchmark (20 Corrupted Curated BioModels)

A reproducible, zero-circularity benchmark evaluating Organon's blind structural mechanism synthesis (`organon-cegis`) coupled with minimax Optimal Experimental Design (`organon-oed`) across **20 real peer-reviewed EMBL-EBI BioModels** (`BIOMD0000000001`–`BIOMD0000000027`, machine-readable output in [`benchmarks/cegis_discovery/cegis_benchmark_20.json`](../benchmarks/cegis_discovery/cegis_benchmark_20.json)).

## Experimental Protocol (Zero Cheating)

For each real curated SBML model (`3` to `26` dynamic species):
1. **Extract Ground-Truth Jacobian Graph**: Symbolically differentiate the real published SBML kinetic laws (`extract_conservative_interaction_graph`) to obtain the true conservative signed regulatory network.
2. **Surgical Phenotype Lesion**: Identify a critical ground-truth feedback edge `e_true = (src, dst, sign)` whose deletion transitions the model from phenotype-capable (oscillations via negative feedback, or bistability via positive feedback) to **formally certified impossible** under Thomas's Rules (`ThomasNoNegativeCycle` / `ThomasDag`).
3. **Pre-Repair Impossibility Certificate**: Seal and independently cross-verify (`< 1 ms`) the `.orgnc` BLAKE3 impossibility certificate on the corrupted model BEFORE synthesis.
4. **Blind Bio CEGIS Synthesis**: Run `synthesize_minimal_mechanism_repairs` with zero knowledge of `e_true`, ranking candidates strictly by first-principles graph-theoretic MDL (source-to-sink cascade closure bonus + minimal feedback cycle length).
5. **Autonomous OED Follow-Up**: Pass the Top-5 CEGIS hypotheses to `design_optimal_falsification_experiment` to compute the worst-case number of hypotheses eliminated by a single discriminating perturbation assay (`σ = 0.1`).

## Headline Results

| Metric | Measured Result |
| --- | --- |
| Real published EMBL-EBI BioModels evaluated | **20** (`19` negative-feedback oscillation lesions, `1` positive-feedback bistability lesion) |
| Corrupted models pre-certified impossible (`.orgnc` BLAKE3 verified) | **20 / 20 (`100%`)** |
| Synthesized repairs verified to break impossibility (100% soundness) | **20 / 20 (`100%`)** |
| **Top-1 Exact Ground-Truth Recovery** `(src, dst, sign)` | **11 / 20 (`55%`)** |
| **Top-5 Exact Ground-Truth Recovery** | **13 / 20 (`65%`)** |
| **Top-10 Exact Ground-Truth Recovery** | **16 / 20 (`80%`)** |
| **Top-20 Exact Ground-Truth Recovery** | **17 / 20 (`85%`)** |
| Mean CEGIS synthesis latency per model | **`0.325 ms`** (`> 3,000 models/s`) |
| Single-assay OED worst-case elimination on Top-5 shortlist | **`4 / 5`** eliminated on `18/20` models (all remaining rivals eliminated on the other `2`) |

## Per-Model Discovery Ledger

| BioModel ID | Species | Lesion Type | Ground-Truth Deleted Mechanism | Exact CEGIS Rank | Latency | OED Eliminated |
| --- | ---: | --- | --- | ---: | ---: | ---: |
| `BIOMD0000000001` | 12 | Bistability (+) | `AL (+)-> IL` | `9` | `0.067 ms` | 4 / 5 |
| `BIOMD0000000002` | 13 | Oscillation (−) | `L (+)-> BLL` | `> 20` (tie) | `0.926 ms` | 4 / 5 |
| `BIOMD0000000004` | 5 | Oscillation (−) | `MI (-)-> M` (Goldbeter mitotic osc.) | **`2`** | `0.019 ms` | 4 / 5 |
| `BIOMD0000000005` | 6 | Oscillation (−) | `pM (+)-> M` (Tyson 1991 cell cycle) | **`1`** | `0.055 ms` | 4 / 5 |
| `BIOMD0000000007` | 17 | Oscillation (−) | `PG2 (-)-> G2K` | `6` | `0.316 ms` | 4 / 5 |
| `BIOMD0000000008` | 5 | Oscillation (−) | `Z (+)-> C` | `9` | `0.020 ms` | 4 / 5 |
| `BIOMD0000000009` | 26 | Oscillation (−) | `E1_KKK (+)-> E1` (Huang-Ferrell MAPK) | `> 20` (tie) | `3.266 ms` | 4 / 5 |
| `BIOMD0000000010` | 8 | Oscillation (−) | `MKKK_P (-)-> MKKK` (Kholodenko MAPK) | **`1`** | `0.016 ms` | 1 / 2 |
| `BIOMD0000000011` | 22 | Oscillation (−) | `MAPKPH (+)-> MAPKpMAPKPH` | `19` | `0.504 ms` | 4 / 5 |
| `BIOMD0000000012` | 6 | Oscillation (−) | `X (-)-> PX` (Elowitz Repressilator) | **`1`** | `0.047 ms` | 4 / 5 |
| `BIOMD0000000013` | 18 | Oscillation (−) | `PGA_ch (-)-> RuBP_ch` (Calvin cycle) | **`1`** | `0.165 ms` | 4 / 5 |
| `BIOMD0000000015` | 16 | Oscillation (−) | `IMP (-)-> PRPP` (Purine metabolism) | **`1`** | `0.212 ms` | 4 / 5 |
| `BIOMD0000000016` | 6 | Oscillation (−) | `M (+)-> P0` (Goldbeter circadian) | **`2`** | `0.018 ms` | 4 / 5 |
| `BIOMD0000000017` | 11 | Oscillation (−) | `NAD (-)-> ADP` (Pyruvate branches) | **`1`** | `0.126 ms` | 4 / 5 |
| `BIOMD0000000018` | 20 | Oscillation (−) | `CH2FH4 (-)-> FH2f` (Folate cycle) | **`1`** | `0.305 ms` | 4 / 5 |
| `BIOMD0000000021` | 10 | Oscillation (−) | `P1 (-)-> P0` (Leloup circadian clock) | **`1`** | `0.068 ms` | 4 / 5 |
| `BIOMD0000000022` | 10 | Oscillation (−) | `CCn (-)-> CCc` (Ueda circadian) | **`1`** | `0.055 ms` | 4 / 5 |
| `BIOMD0000000023` | 5 | Oscillation (−) | `Glc (-)-> Fru` (Sucrose metabolism) | **`1`** | `0.015 ms` | 4 / 5 |
| `BIOMD0000000026` | 11 | Oscillation (−) | `MAPKK (+)-> M_MAPKK` (Markevich MAPK) | `> 20` (tie) | `0.299 ms` | 4 / 5 |
| `BIOMD0000000027` | 3 | Oscillation (−) | `Mp (-)-> M` (Markevich MAPK core) | **`1`** | `0.006 ms` | 3 / 4 |

## Scientific Interpretation of the 3 Top-20 Misses

On `BIOMD0000000002`, `BIOMD0000000009` (26 species), and `BIOMD0000000026`, more than 20 structurally distinct 2-node feedback closures share the exact same minimal topological MDL cost (`12`), so topology alone cannot uniquely rank the enzyme-dissociation edge above equivalent 2-node closures. This empirically demonstrates why Organon couples structural CEGIS directly with **Active Optimal Experimental Design (OED)** (eliminating 4 of 5 tied candidates per targeted perturbation assay) and mass-conservation/stoichiometric priors.

## Reproducing This Benchmark

```bash
python3 demos/biomodels/fetch_biomodels.py --count 60 --max-id 80 --out-dir /tmp/biomodels_cegis
./target/release/organon cegis-bench /tmp/biomodels_cegis --limit 20 \
  --out-json benchmarks/cegis_discovery/cegis_benchmark_20.json
```
