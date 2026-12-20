# Organon 300-Model Curated EMBL-EBI BioModels & Wegscheider Audit Report (`v1.1.0`)

An end-to-end formal verification, thermodynamic detailed-balance (Wegscheider), and structural bug audit across **300 peer-reviewed curated SBML models** from EMBL-EBI BioModels (`BIOMD0000000001`–`BIOMD0000000380`, SHA-256 manifest in [`demos/biomodels/biomodels_300_manifest.json`](../demos/biomodels/biomodels_300_manifest.json), full JSON table in [`demos/biomodels/audit_report_300.json`](../demos/biomodels/audit_report_300.json)).

## Headline Results (`300 / 300` Models Parsed & Audited Cleanly)

| Metric | Measured Value (`v1.1.0`, 300 models) |
| --- | --- |
| Curated EMBL-EBI SBML models audited | **300 / 300** (`0` parse errors, `0` skips) |
| Parallel wall-clock audit time (8 CPU cores, release build) | **`4.157 s`** (`72.2 models/sec` including exact Farkas + Wegscheider RREF + `.orgnc` sealing) |
| Total species analyzed (dynamic) | **6,142** (`5,442` dynamic) |
| Total biochemical reactions analyzed | **8,383** |
| SBML `<functionDefinition>` calls $\beta$-inlined | **486** |
| Exact rational mass-conservation laws discovered | **1,044** (across **177** models) |
| Independently cross-verified `.orgnc` certificates (`< 1 ms` each) | **1,280** (all BLAKE3-sealed) |
| Top-25 largest conservation-law models verified in Lean 4 (`0 sorry`) | **25 / 25 (`100%`)** — up to **98 species / 300 reactions** (`BIOMD0000000014`, `0049`, `0088`) |
| Models certified structurally DAG / oscillation-free (`Thomas`) | **42 DAG** / **62 oscillation-free** |
| Reduced networks with Farkas non-equilibrium futile cycles | **98** |
| Closed internal reversible cycles audited (Wegscheider detailed balance) | **610 cycles** across **48 models** (**1,377** exact mass-action $K_{eq} = k_f/k_r$ extracted) |
| Models with Wegscheider detailed-balance mismatches (`|ln(∏ K_eq^w)| > 1e-4`) | **14 models (`56` cycle mismatches)** |
| Published models with boundary positivity flags | **29 models (`64` flags; all 20 flags in `0001–0150` hand-verified `20/20` true positives)** |
| Models with SI dimensional diagnostics | **7** |

## Model Class Taxonomy (Anti-False-Positive Classification)

| `ModelClass` | Count | Share |
| --- | ---: | ---: |
| `DaeWithRules` | 128 | 42.7% |
| `HybridOrDelay` | 66 | 22.0% |
| `PureCrnt` | 52 | 17.3% |
| `OpenSystemBoundary` | 50 | 16.7% |
| `NonIntegerStoichiometry` | 4 | 1.3% |

## Wegscheider Detailed-Balance Audit Across 610 Closed Reversible Cycles (`14` Flagged Models)

For every closed internal reversible cycle $w \in \ker(N_{\text{rev}})$, microscopic reversibility (2nd Law of Thermodynamics) requires $\prod_j K_{\text{eq},j}^{w_j} = 1$, i.e. $|\sum_j w_j \ln K_{\text{eq},j}| = 0$. Organon's zero-false-positive mass-action extractor parses exact $K_{\text{eq}} = k_f / k_r$ strictly on pure mass-action reversible laws and reports exact log-product mismatches:

| BioModel ID | Published Model | Closed Rev. Cycles | Flagged Cycles | Largest $|\ln \prod K_{\text{eq}}^{w}|$ | Scientific Interpretation |
| --- | --- | ---: | ---: | ---: | --- |
| `BIOMD0000000001` | Edelstein 1996 nAChR | 6 | 4 | `0.0247` | ~2.5% kinetic parameter rounding drift around 4-state allosteric box |
| `BIOMD0000000002` | Edelstein 1996 nAChR (var.) | 6 | 6 | `0.0247` | Same allosteric thermodynamic-box rounding drift |
| `BIOMD0000000019` | Schoeberl 2002 EGFR (93 sp.) | 40 | 5 | **`4.3074`** | **74× cycle mismatch** (`v16, v17, v34, v35`) — implicit ATP/endocytosis energy drive or parameter inconsistency |
| `BIOMD0000000048` | Kholodenko 1999 EGFR | 5 | 3 | **`0.4000`** | ~49% cycle mismatch across EGFR/Grb2/SOS binding loop |
| `BIOMD0000000085` | Maurya 2005 GTPase | 5 | 5 | `0.0055` | ~0.55% numerical rounding drift in fitted rate constants |
| `BIOMD0000000086` | Maurya 2005 GTPase (var.) | 12 | 12 | `0.0100` | ~1.0% rounding drift across 12 closed loops |
| `BIOMD0000000139` | Hoffmann 2002 NF-κB KO | 3 | 3 | `2.1068` | Nuclear-cytoplasmic transport/binding box (reflects uncompensated $V_{\text{cyt}}/V_{\text{nuc}}$ volume ratio or active nuclear import) |
| `BIOMD0000000140` | Hoffmann 2002 NF-κB WT | 3 | 3 | `2.1068` | Same nuclear-cytoplasmic IκB/NF-κB thermodynamic box |
| `BIOMD0000000147` | O'Dea 2007 IκB | 3 | 3 | `2.1068` | Inherited from Hoffmann 2002 IκB/NF-κB module |
| `BIOMD0000000151` | Singh 2006 IL-6 Signaling | 4 | 3 | **`5.7085`** | **301× cycle mismatch** across STAT3/SHP2 receptor binding cycles (`R16a, R17, R44–R47, R52`) |
| `BIOMD0000000200` | Bray 1995 Chemotaxis | 5 | 4 | `0.0006` | Tiny 0.06% rounding drift across receptor complex assembly |
| `BIOMD0000000205` | Ung 2008 EGFR Endocytosis | 2 | 2 | `0.0552` | ~5.7% cycle mismatch across `reaction_10..13` |
| `BIOMD0000000255` | Chen 2009 A431 ErbB | **336** | 2 | **`2.1193`** | **8.3× mismatch** isolated to 2 specific loops out of 336 (`v413, v427, -v444, -v473`) |
| `BIOMD0000000256` | Rehm 2006 Caspase | 17 | 1 | `0.0795` | ~8.3% mismatch on 1 of 17 loops (`reaction7, reaction26, reaction28`) |

## Hand-Verified Boundary Positivity Violations (`20 / 20` True Positives in `BIOMD0001–0150`)

Every flagged reaction in the initial 125-model sweep was audited directly against raw SBML XML (`20 / 20` confirmed true positives, `0` false positives), including:
- Missing `boundaryCondition="true"` on extracellular calcium `EC` (`Borghans1997` `BIOMD0000000043`–`0045`) and `CaER` (`Oxhamre2005` `BIOMD0000000047`).
- Missing `[ATP]` substrate dependence in `vPFK` (`Hynne2001` `BIOMD0000000061`) and `Vpol` (`Galazzo1990` `BIOMD0000000063`).
- Constant zero-order drains (`Teusink2000` `BIOMD0000000064`, `Chassagnole2001/2002` `BIOMD0000000051`/`0066`, `Ataullahkhanov1996`, `Clarke2006`).
- **Genuine species-mismatch typos in the 138-reaction `Haberichter2007` cell-cycle model (`BIOMD0000000109`)**: `rxnY106` consumes `pRbY11` using `[pRbY10]`, and `rxnY127` consumes `Cdk2Y012` using `[Cdk2Y102]`.

## Reproducing This Audit

```bash
python3 demos/biomodels/fetch_biomodels.py --count 300 --max-id 380 --workers 16 \
  --out-dir /tmp/biomodels_300 --manifest demos/biomodels/biomodels_300_manifest.json
cargo build --release --bin organon
./target/release/organon audit-dir /tmp/biomodels_300 --out-json demos/biomodels/audit_report_300.json
```
