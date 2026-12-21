# EMBL-EBI BioModels Curated Archive — Formal Errata & Thermodynamic Audit Dossier

This dossier documents reproducible, machine-verified structural defects and thermodynamic detailed-balance violations automatically discovered by **Organon v1.2** across the **889 curated EMBL-EBI BioModels** (`BIOMD0000000001`–`BIOMD0000001050`), ready for upstream submission to EMBL-EBI BioModels curators.

Every finding below was cross-checked directly against the raw SBML XML `<listOfSpecies>`, `<listOfReactants>`, and `<kineticLaw>` MathML with exact symbolic substitution (`[S_i] = 0` after β-inlining `<functionDefinition>` and respecting `AssignmentRule` dependencies).

---

## Class A — High-Severity Species-Mismatch & Missing-Substrate Positivity Violations

When a reaction consumes a dynamic species (`boundaryCondition="false"`, `constant="false"`) with strictly positive net stoichiometry, yet its kinetic rate law remains strictly positive at `[S] = 0`, the ODE violates the positive orthant $\mathbb{R}_{\ge 0}^n$ (driving physical concentrations negative).

| Priority | BioModel ID | Published Model | Reaction (XML Line) | Consumed Species | Confirmed Defect in Raw SBML XML |
| --- | --- | --- | --- | --- | --- |
| **P0** | `BIOMD0000000109` | Haberichter2007 Cell Cycle | `rxnY106` (L4499), `rxnY127` (L5165) | `pRbY11`, `Cdk2Y012` | **Copy-paste species typo in kineticLaw:** `rxnY106` consumes `pRbY11` using rate proportional to `pRbY10`; `rxnY127` consumes `Cdk2Y012` using rate proportional to `Cdk2Y102`. |
| **P0** | `BIOMD0000000648` | Padala2017 ERK/PI3K/Akt/Wnt | `v5` (L6659) | `SOS` (`init=100`) | **Missing substrate argument:** `v5` consumes `SOS`, but its `kineticLaw` invokes `Function_for_SOS_phosphorylation(PKCD, bEGFR, pERK)` without passing `SOS` as an argument. |
| **P1** | `BIOMD0000000061` | Hynne2001 Yeast Glycolysis | `vPFK` (L1034) | `ATP` | Phosphofructokinase reaction consumes `ATP` but its rate formula omits `[ATP]` substrate vanishing at `[ATP]=0`. |
| **P1** | `BIOMD0000000043`–`0045` | Borghans1997 Calcium Oscillation | `vin` (L256) | `EC` | Extracellular calcium pool `EC` is consumed by constant influx `vin` while missing `boundaryCondition="true"`. |
| **P1** | `BIOMD0000000064` | Teusink2000 Yeast Glycolysis | `vGLYCO` (L1381) | `G6P`, `P` | Constant-rate glycogen drain (`vGLYCO`) consumes dynamic `G6P` and `P` without substrate dependence (`v > 0` at zero concentration). |
| **P1** | `BIOMD0000000834` | Verma2016 Hepatocyte Ca²⁺ | `r7` (L6316) + 14 others | `g_1` (`total IP3R_g_1`) | `r7` consumes dynamic `g_1` (`bc="false"`) via `cytosol1 * Constant_flux__reversible(F)` — zero dependence on `g_1`. |
| **P2** | `BIOMD0000000579` | MODEL1507210000 Metabolism | `re89` + 86 cofactor rxns | `s301` (`2NAD+`) | 87 metabolic reactions consume cofactor `2NAD+` (`s301`, `init=48`) while using single-substrate `Irreversible_Simple_Michaelis-Menten` kinetics depending only on primary substrate `s302`. |

### Separate Curation Class — CellDesigner / COPASI `EmptySet` (`SBO:0000291`) Missing `boundaryCondition="true"`
Across **14 curated models** (43 reactions total, e.g., `BIOMD0000000412` `s5`, `BIOMD0000000468` `s11`, `BIOMD0000000648` `null`), dummy source/sink nodes annotated with `sboTerm="SBO:0000291"` (`EmptySet`) or named `null` were exported without `boundaryCondition="true"`, causing numerical simulators to drive the placeholder species to arbitrarily large negative concentrations.

---

## Class B — Wegscheider Detailed-Balance Violations on Reversible Cycles

For closed reversible mass-action cycles ($S_{\text{rev}} w = 0$), thermodynamic detailed balance requires $\prod_j K_{\text{eq},j}^{w_j} = 1$, i.e. $\left|\ln \prod_j K_{\text{eq},j}^{w_j}\right| = 0$. Organon automatically filters unequal-volume multi-compartment transport cycles before reporting violations.

Across **889 curated BioModels**, Organon extracted exact forward/reverse equilibrium constants across reversible cycles and detected **18 models with major violations** ($|\ln \prod K_{\text{eq}}^w| \ge 0.05$) and **4 models with minor numerical rounding drift** ($|\ln \prod K_{\text{eq}}^w| < 0.05$):

| BioModel ID | Model Name | Violated Cycles | Max $\left|\ln \prod K_{\text{eq}}^w\right|$ | Implied Ratio Factor $e^{|\Delta|}$ | Representative Cycle Reactions (XML Lines) |
| --- | --- | ---: | ---: | ---: | --- |
| `BIOMD0000000404` | Bray1993 Chemotaxis | 4 | **16.1181** | $1.00 \times 10^7\times$ | `regulatory_r5` (L2105), `regulatory_r15`, `regulatory_r17` (L2813), `regulatory_r18` |
| `BIOMD0000000365` | BIOMD0000000365 | 1 | **11.4272** | $9.18 \times 10^4\times$ | `r2` (L295), `r7` (L450), `r25` (L891), `r28` (L984), `r29` (L1015), `r32` (L1108) |
| `BIOMD0000000151` | Singh2006 IL-6 Signaling | 3 | **5.7085** | $301.4\times$ | `R44` (L2774), `R45` (L2817), `R46` (L2860), `R52` (L3118) |
| `BIOMD0000000667` | Hornberg2005 MAPK | 3 | **5.5171** | $248.9\times$ | `v16` (L5961), `v17` (L6025), `v34` (L7091), `v35` (L7155) |
| `BIOMD0000000543` / `544` | MODEL1408190003 / 0002 | 4 | **5.5091** | $246.9\times$ | `reaction_29`, `reaction_30`, `reaction_40`, `reaction_46` |
| `BIOMD0000000085` | Maurya2005 | 5 | **5.1517** | $172.7\times$ | `reaction_3`, `reaction_6`, `reaction_9`, `reaction_10` |
| `BIOMD0000000019` / `255` | Schoeberl2002 / A431 ErbB | 1 / 2 | **2.1193** | $8.33\times$ | `v413`, `v427`, `v444`, `v473` (ErbB receptor dimerization loop) |
| `BIOMD0000000139` / `140` / `147` | Hoffmann2002 / ODea2007 NF-κB | 3 | **2.1068** | $8.22\times$ | `v1`, `v4`, `v24`, `v36` (equal-volume XML; active RanGTP nuclear transport) |
| `BIOMD0000000048` | Kholodenko1999 EGFR | 3 | **0.4045** | $1.50\times$ | `v9`, `v10`, `v11`, `v17`, `v19`, `v24` |

> **Scientific Note:** Active transport cycles (such as RanGTP-coupled nuclear-cytoplasmic shuttling in `Hoffmann2002` where the SBML XML assigns unit volume to both compartments) or ATP-coupled phosphorylation loops intentionally break closed detailed balance; flagging their exact cycle affinity $|\Delta \mu / RT| = |\ln \prod K_{\text{eq}}^w|$ distinguishes energy-consuming open biochemical switches from unintended parameterization typos in passive binding loops (e.g., `Bray1993` receptor complexation).

---

## Reproducing Every Finding Locally

### Minimal Zero-Dependency Reproducer for `BIOMD0000000109` (`Haberichter2007`)
```bash
python3 demos/biomodels/reproduce_biomd109_bug.py
```

### Full 72-Model Positivity Audit Table
Every single one of the **72 flagged models** (across 889 curated BioModels) was audited programmatically against the raw SBML MathML (`demos/biomodels/positivity_72_audit.json`):
- **54 / 72 (`75.0%`)**: Confirmed **total-ODE orthant violation** ($d[S]/dt = \sum_j N_{ij} v_j < 0$ explicitly witnessed on the boundary face $[S] = 0$ in $\mathbb{R}_{\ge 0}^n$; **33 / 54** already negative at the SBML's own published initial values with $[S] = 0$).
- **12 / 72 (`16.7%`)**: Confirmed **single-reaction boundary-vanishing violation** ($v_r([S]=0) > 0$), masked in the total ODE at tested points by an independent positive source term.
- **6 / 72 (`8.3%`)**: **CellDesigner/COPASI `EmptySet` (`SBO:0000291` / `null`) curation defects** missing `boundaryCondition="true"` (tagged `EMPTYSET_MISSING_BC` separately from kinetic bugs in `organon-sym` v1.2.1).
- **0 / 222 (`0.0%`)**: Symbolic sign errors when evaluating the raw SBML MathML of all 222 real-species alerts at $[S] = 0$.

### Full Corpus Reproduction
```bash
python3 demos/biomodels/fetch_biomodels.py --count 1050 --resume --out-dir /tmp/biomodels_all
./target/release/organon audit-dir /tmp/biomodels_all --out-json demos/biomodels/audit_report_full.json
```
