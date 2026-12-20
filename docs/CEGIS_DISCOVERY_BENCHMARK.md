# Organon Autonomous CEGIS + OED Discovery Benchmark (`v1.1.0` — Baselines, 2-Edge & Noisy Time-Series E2E)

A reproducible, zero-circularity benchmark evaluating Organon's blind structural mechanism synthesis (`organon-cegis`) coupled with minimax Optimal Experimental Design (`organon-oed`) across:
1. **20 real corrupted EMBL-EBI BioModels** with quantitative **Random** and **Shortest-Cycle** baselines (`benchmarks/cegis_discovery/cegis_benchmark_20.json`),
2. **10 Double-Lesion (2-Edge) models** where no single inter-species edge can restore the phenomenon, and
3. **3 End-to-End Noisy Time-Series Discovery scenarios** starting strictly from noisy CSV trajectories with **zero human phenomenon labels** (`benchmarks/cegis_discovery/noisy_timeseries_e2e.json`).

## Headline Comparison vs. Baselines (`20` Real Corrupted BioModels)

| Method / Metric | Top-1 Exact `(src, dst, sign)` | Top-5 Exact | Top-10 Exact | Top-20 Exact | Soundness (Breaks Impossibility) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Random Baseline (all non-existing signed edges) | `1.61%` | — | — | — | N/A |
| Random Baseline (valid impossibility-breaking pool) | `11.05%` | `46.49%` | — | — | `100%` |
| Shortest-Cycle Baseline (no cascade-closure MDL) | `50.0%` (`10/20`) | `65.0%` (`13/20`) | `80.0%` (`16/20`) | `85.0%` (`17/20`) | `100%` |
| **Organon MDL (`organon-cegis`)** | **`55.0%` (`11/20`)** (**`34.2×`** vs random all, **`5.0×`** vs random valid) | **`65.0%` (`13/20`)** | **`80.0%` (`16/20`)** | **`85.0%` (`17/20`)** | **`100%` (`20/20`)** |

- **Pre-lesion impossibility certified (`.orgnc` BLAKE3 verified):** **`20 / 20` (`100%`)**
- **Mean CEGIS synthesis latency:** **`0.53 ms` / model** (`> 1,800 models/s`)
- **Single-assay OED worst-case elimination on Top-5 shortlist:** **`4 / 5`** rivals eliminated per targeted perturbation assay on `18 / 20` models.
- **Double-Lesion (2-Edge) Fallback Synthesis:** **`10 / 10` (`100%`)** sound minimal 2-edge feedback loops synthesized and verified when 1-edge repairs are structurally impossible.

## Zero-Human-Label Noisy Time-Series End-to-End Discovery (`3 / 3` Rank #1)

Executed by [`demos/discovery/run_noisy_timeseries_e2e.py`](../demos/discovery/run_noisy_timeseries_e2e.py) with Gaussian sensor noise ($\sigma = 0.05$, $\delta = 0.01$): Organon ingests ONLY raw noisy CSV trajectories + a broken SBML model, infers oscillations/bistability statistically, certifies the Thomas DAG impossibility, isolates the culprit via QuickXplain, synthesizes the exact missing mechanism at **Rank #1**, and plans the next wet-lab assay via OED:

| Scenario | Auto-Inferred from Noisy CSV | QuickXplain MUS ($\delta=0.01$) | CEGIS Rank #1 Recovery | OED Follow-Up |
| --- | --- | --- | --- | --- |
| `repressilator_noisy` | `oscillations` | `["no_missing_feedback_dag"]` | **`cI (-) -> LacI`** (exact ground truth) | `targeted_regulator_pulse` (2/3 eliminated) |
| `toggle_switch_noisy` | `bistability` | `["no_missing_feedback_dag"]` | **`TetR (-) -> LacI`** (exact ground truth) | Unique CEGIS solution (0 OED needed) |
| `mapk_cascade_noisy` | `oscillations` | `["no_missing_feedback_dag"]` | **`MAPK (-) -> MKKK`** (exact ground truth) | `targeted_regulator_pulse` (2/3 eliminated) |

## Reproducing All Benchmarks

```bash
./target/release/organon cegis-bench /tmp/biomodels_300 --limit 20 \
  --out-json benchmarks/cegis_discovery/cegis_benchmark_20.json
python3 demos/discovery/run_noisy_timeseries_e2e.py
```
