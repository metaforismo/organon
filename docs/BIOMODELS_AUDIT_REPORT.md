# Organon 125-Model Curated EMBL-EBI BioModels Audit Report (`v0.9.0`)

An end-to-end formal verification and structural bug audit across **125 peer-reviewed curated SBML models** from EMBL-EBI BioModels (`BIOMD0000000001`–`BIOMD0000000150`, SHA-256 manifest in [`demos/biomodels/biomodels_125_manifest.json`](../demos/biomodels/biomodels_125_manifest.json), full JSON table in [`demos/biomodels/audit_report_125.json`](../demos/biomodels/audit_report_125.json)).

## Headline Results

| Metric | Measured Value |
| --- | --- |
| Curated EMBL-EBI SBML models audited | **125 / 125** (`0` parse errors, `0` skips) |
| Parallel wall-clock audit time (8 CPU cores, release build) | **`0.289 s`** (`432 models/sec`) |
| Total species analyzed (dynamic) | **1,991** (`1,810` dynamic) |
| Total biochemical reactions analyzed | **3,000** |
| SBML `<functionDefinition>` calls $\beta$-inlined | **235** |
| Exact rational mass-conservation laws discovered | **346** (across **75** models; up to **28 laws** in a single model) |
| Independently cross-verified `.orgnc` certificates (`< 1 ms` each) | **449** (all BLAKE3-sealed) |
| Top-25 largest conservation-law models verified in Lean 4 (`0 sorry`) | **25 / 25 (`100%`)** — up to **98 species / 300 reactions** (`BIOMD0000000014`, `0049`, `0088`) |
| Models certified structurally DAG (`thomas_is_dag`) | **10** |
| Models certified oscillation-free (`thomas_no_negative_cycles`) | **20** |
| Reduced networks with Farkas non-equilibrium futile cycles | **51** |
| Published models with verified boundary positivity violations | **12 models (`20` flags — `20/20` confirmed true positives against raw MathML, `0` false positives)** |
| Models with SI dimensional diagnostics | **3** (`BIOMD0000000060`, `0075`, `0096`) |

## Model Class Taxonomy (Anti-False-Positive Classification)

Organon classifies every SBML model before auditing so that open systems, algebraic DAE couplings, and hybrid event models never trigger spurious structural warnings:

| `ModelClass` | Count | Share |
| --- | ---: | ---: |
| `DaeWithRules` | 40 | 32.0% |
| `PureCrnt` | 33 | 26.4% |
| `OpenSystemBoundary` | 27 | 21.6% |
| `HybridOrDelay` | 23 | 18.4% |
| `NonIntegerStoichiometry` | 2 | 1.6% |

## Verified Boundary Positivity Violations in Published Models (`20 / 20` True Positives)

Every flagged reaction below was audited directly against the raw SBML XML. Each consumes a dynamic species (`boundaryCondition="false"`, `constant="false"`) at strictly positive rate even when that species concentration equals zero, driving state trajectories into unphysical negative concentrations:

| BioModel ID | Published Model | Flagged Reaction(s) & Species | Root Cause Verified in Raw SBML MathML |
| --- | --- | --- | --- |
| `BIOMD0000000043` | Borghans 1997 Calcium Osc. (Model 1) | `vin` consumes `EC` (`init=0`) | Constant influx `cytosol * (v0 + v1 * beta)` with `EC` accidentally marked `boundaryCondition="false"`; `[EC]` goes negative at $t = 0^+$. |
| `BIOMD0000000044` | Borghans 1997 Calcium Osc. (Model 2) | `vin` consumes `EC` | Same missing `boundaryCondition="true"` on extracellular calcium reservoir `EC`. |
| `BIOMD0000000045` | Borghans 1997 Calcium Osc. (Model 3) | `vin` consumes `EC` (`init=0`) | Same missing `boundaryCondition="true"` on `EC`; `[EC] < 0` from $t = 0^+$. |
| `BIOMD0000000047` | Oxhamre 2005 Ca Oscillation | `Jleak` consumes `CaER` (`init=0`) | Constant flux `Fleak` with `CaER` dynamic (`boundaryCondition="false"`). |
| `BIOMD0000000051` | Chassagnole 2002 *E. coli* Carbon Metabolism | `vMURSyNTH` consumes `cf6p` | Zero-order constant sink `cytosol * rmaxMurSynth` independent of `[cf6p]`. |
| `BIOMD0000000054` | Ataullahkhanov 1996 Adenylate | `U6_plus_3U7` consumes `E` | Constant drain `cell * 2 * U` independent of `[E]`. |
| `BIOMD0000000061` | Hynne 2001 Yeast Glycolysis | `vPFK` consumes `ATP` | $v = \text{cytosol} \cdot \frac{V_{5m}[\text{F6P}]^2}{K_5(1 + \kappa_5([\text{ATP}]/[\text{AMP}])^2) + [\text{F6P}]^2}$ stays strictly positive at `[ATP] = 0`. |
| `BIOMD0000000063` | Galazzo 1990 Fermentation | `Vpol` consumes `ATP` | Rate law depends solely on `[G6P]`; missing `[ATP]` substrate factor. |
| `BIOMD0000000064` | Teusink 2000 Yeast Glycolysis | `vGLYCO` (`G6P`, `P`), `vTreha` (`G6P`, `P`), `vSUC` (`NAD`, `P`) | Constant glycogen/trehalose drains (`cytosol * 6`, `cytosol * 2.4`) and `[ACE]`-only succinate rate; DAE-coupled `vATP` & `vPFK` are cleanly excluded via `AssignmentRule` awareness. |
| `BIOMD0000000066` | Chassagnole 2001 Threonine Synthesis | `vatpase` consumes `atp` | Constant drain `compartment * prot * katpase` independent of `[atp]`. |
| `BIOMD0000000109` | Haberichter 2007 Cell Cycle | `rxnY106` (`pRbY11`), `rxnY127` (`Cdk2Y012`), `rxnY134`/`rxnY137` (`APCC`) | **Genuine species-mismatch bugs in a 138-reaction cell-cycle model**: `rxnY106` consumes `pRbY11` using rate `... * pRbY10 * Cdk1Y11`; `rxnY127` consumes `Cdk2Y012` using rate `... * Cdk2Y102 * APCC`; `rxnY134`/`rxnY137` consume `APCC` using only complex concentrations. |
| `BIOMD0000000112` | Clarke 2006 Smad Signaling | `reaction_0` consumes `receptor` | Constant literal rate `100 / 90` independent of `[receptor]`. |

## Lean 4 Kernel Cross-Verification of Top 25 Largest Models (`25 / 25` Verified, `0 sorry`)

Using compositional 40-reaction chunking (`OrganonKernel.Bio.isSparseConservationCert_append`) and balanced `NatBST` lookup trees, Lean 4 kernel-verified all 25 models with the highest conservation-law counts under the default 200,000-heartbeat budget (zero `set_option` overrides):

| BioModel ID | Dynamic Species | Reactions | Exact Conservation Laws | Lean 4 Verification Time |
| --- | ---: | ---: | ---: | ---: |
| `BIOMD0000000087` | 54 | 43 | **28** | `5.48 s` |
| `BIOMD0000000088` | **98** | 110 | **23** | `15.29 s` |
| `BIOMD0000000049` | **94** | **150** | **18** | `16.52 s` |
| `BIOMD0000000033` | 28 | 26 | **15** | `1.76 s` |
| `BIOMD0000000056` | 50 | 94 | **14** | `4.00 s` |
| `BIOMD0000000019` | **93** | 125 | **12** | `11.87 s` |
| `BIOMD0000000109` | 57 | 138 | **12** | `9.30 s` |
| `BIOMD0000000009` | 26 | 20 | **11** | `1.56 s` |
| `BIOMD0000000032` | 36 | 47 | **11** | `3.15 s` |
| `BIOMD0000000071` | 23 | 14 | **11** | `1.00 s` |
| `BIOMD0000000014` | **86** | **300** | **8** | `15.97 s` |
| *+ 14 more top models (`0011`, `0070`, `0048`, `0081`, `0093`, `0094`, `0105`, `0106`, `0007`, `0085`, `0086`, `0038`, `0064`, `0066`)* | 11–40 | 7–94 | 4–7 | `0.65–4.65 s` |

## Reproducing This Audit

```bash
python3 demos/biomodels/fetch_biomodels.py --count 125 --out-dir /tmp/biomodels_125
cargo build --release --bin organon
./target/release/organon audit-dir /tmp/biomodels_125 --out-json demos/biomodels/audit_report_125.json
```
