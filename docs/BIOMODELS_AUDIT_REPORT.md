# Full EMBL-EBI BioModels (889 Curated Models) & BiGG Genome-Scale *E. coli* Audit Report

This report documents the reproducible, end-to-end formal verification of **889 curated EMBL-EBI BioModels** (`104.6 MB` raw SBML XML) plus **3 BiGG genome-scale *E. coli* metabolic reconstructions** (`e_coli_core`, `iJO1366`, `iML1515`) using **Organon v1.2**.

---

## 1. Executive Summary — 889 Curated EMBL-EBI BioModels

| Metric | Verified Result |
| --- | --- |
| **Curated SBML Models Audited** | **889 / 889** (`100%` parsed cleanly, `0` panics, `0` parse failures) |
| **Total Species / Dynamic Species** | **22,327** total / **18,127** dynamic |
| **Total Reactions Audited** | **27,878** |
| **`<functionDefinition>` β-Inlined** | **7,598** |
| **Exact Mass-Conservation Laws Discovered** | **3,365** (exact `BigRational` Markowitz RREF) |
| **Independent `.orgnc` Certificates Cross-Verified** | **4,081** (BLAKE3 + exact-arithmetic micro-checker) |
| **2nd-Law Farkas Consistent / Futile Cycles** | **609** consistent / **280** closed internal futile cycles |
| **Wegscheider Detailed-Balance Violations** | **75** violations across **22** models (**18** major $|\ln \prod K_{\text{eq}}^w| \ge 0.05$, **4** minor rounding) |
| **Boundary Positivity Violations (Full 72-Model Audit)** | **72** flagged models (**265** reaction-species pairs): **54** confirmed total-ODE boundary violations ($d[S]/dt < 0$ on $[S]=0$ face; **33** directly at SBML initial values with $[S]=0$), **12** single-reaction non-vanishing rates masked by production in total ODE, **6** `EmptySet`/`null` (`SBO:0000291`) missing `boundaryCondition="true"` (`0/222` symbolic sign errors on raw SBML MathML). See [`demos/biomodels/positivity_72_audit.json`](../demos/biomodels/positivity_72_audit.json). |
| **Structural Impossibility (Thomas's Rules)** | **135** provable DAGs (no oscillations or multistationarity), **204** no negative cycles (oscillations impossible) |
| **Total Wall-Clock Audit Time (8 threads)** | **3.944 s** (**225.4 models / second**) |

### Model Classification Breakdown (`model.classify()`)
- `DaeWithRules`: **430** models
- `PureCrnt`: **205** models
- `HybridOrDelay`: **138** models
- `OpenSystemBoundary`: **101** models
- `NonIntegerStoichiometry`: **10** models
- `VariableVolumeCompartment`: **5** models

### Largest Curated BioModels Audited

| BioModel ID | Model Name | Species | Reactions | Exact Conservation Laws | `.orgnc` Certs Verified |
| --- | --- | ---: | ---: | ---: | ---: |
| `BIOMD0000000595` | MODEL1505190000 | 218 | **1,490** | 10 | 10 |
| `BIOMD0000000255` | A431_ErbB | 504 | **827** | 17 | 17 |
| `BIOMD0000000235` | Kuhn2009_EndoMesodermNetwork | 622 | **778** | 47 | 48 |
| `BIOMD0000000628` | MODEL1703070000 | 135 | **587** | 10 | 11 |
| `BIOMD0000000574` | MODEL1405060000 | 195 | **576** | 3 | 3 |
| `BIOMD0000000469` | MODEL1302140001 | **786** | 399 | 10 | 11 |
| `BIOMD0000000470` | MODEL1302140002 | **786** | 399 | 10 | 11 |
| `BIOMD0000000474` | MODEL1212210000 | 133 | 367 | 24 | 25 |

See [BIOMODELS_ERRATA_DOSSIER.md](BIOMODELS_ERRATA_DOSSIER.md) for the complete line-by-line SBML XML errata dossier covering top positivity bugs and Wegscheider violations (including `Haberichter2007`, `Padala2017`, `Verma2016`, `Bray1993`, `Singh2006`, `Hornberg2005`, `Hynne2001`, `Teusink2000`, `Borghans1997`).

---

## 2. BiGG Genome-Scale *E. coli* Metabolic Reconstructions

Using Organon v1.2's sparse Markowitz `BigRational` RREF and `O(nnz)` antiparallel futile-cycle + iterative dead-end topological peeling pre-processor in `organon-thermo`:

| BiGG Model | Organism | XML Size | Species | Reactions | Exact Conservation Laws | 2nd-Law Farkas Result | `.orgnc` Certs | Wall-Clock Time |
| --- | --- | ---: | ---: | ---: | ---: | --- | ---: | ---: |
| `e_coli_core` | *E. coli* K-12 core | 0.4 MB | 72 | 95 | **5** (`NAD`, `NADP`, `Q8`, `ATP/ADP/AMP`, `CoA`) | `FUTILE_CYCLE(["R_SUCDi", "R_FRD7"])` | **7** (Lean 4 `0 sorry`) | **0.012 s** |
| `iJO1366` | *E. coli* K-12 MG1655 | 10.0 MB | 1,805 | 2,583 | **39** | `FUTILE_CYCLE(["R_GLBRAN2", "R_GLDBRAN2"])` | **41** | **0.789 s** |
| `iML1515` | *E. coli* K-12 MG1655 | 11.0 MB | 1,877 | 2,712 | **32** | `FUTILE_CYCLE(["R_GLBRAN2", "R_GLDBRAN2"])` | **34** | **0.698 s** |

> **Biochemical Interpretation:**
> - On `e_coli_core`, Organon automatically recovers the exact 5 canonical cofactor moieties (`NAD/NADH`, `NADP/NADPH`, `Q8/Q8H2`, `ATP/ADP/AMP`, `CoA`) and flags the succinate dehydrogenase / fumarate reductase futile pair (`R_SUCDi` / `R_FRD7`, aerobic vs anaerobic isoenzymes).
> - On genome-scale `iJO1366` (2,583 reactions) and `iML1515` (2,712 reactions), Organon completes exact rational conservation discovery, Farkas thermodynamic auditing, and `.orgnc` certificate micro-checking in **< 0.8 seconds** per model, identifying the glycogen branching/debranching futile pair (`R_GLBRAN2` / `R_GLDBRAN2`).

---

## 3. Reproducibility

```bash
# 1. Fetch curated EMBL-EBI BioModels corpus (resumable, SHA-256 manifest)
python3 demos/biomodels/fetch_biomodels.py --count 1050 --resume --out-dir /tmp/biomodels_all

# 2. Run parallel 8-thread formal audit
./target/release/organon audit-dir /tmp/biomodels_all --out-json demos/biomodels/audit_report_full.json

# 3. Audit BiGG genome-scale E. coli models
curl -sL http://bigg.ucsd.edu/static/models/iML1515.xml -o /tmp/iML1515.xml
./target/release/organon audit /tmp/iML1515.xml --emit-cert /tmp/iML1515.orgnc
./target/release/organon verify-cert /tmp/iML1515.orgnc
```
