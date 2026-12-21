---
name: organon-science
description: Audit, formally certify, empirically falsify, repair (CEGIS), and design discriminating experiments (OED) for physics, robotics/control safety, biophysics, electrophysiology, and systems-biology models (SBML, CellML, .orgn, .orgnc, Lean 4).
---

# Organon Scientific Workflow Skill

Use this skill whenever asked to verify, audit, falsify, or repair a biological reaction network, gene regulatory circuit, dynamical system (ODE), physical regime chain, or RLVR proof submission.

## Standard 4-Step Breakthrough Loop

1. **Inspect & Classify (never guess from raw XML):**
   Call `organon_inspect` on the `.xml` (SBML), `.cellml` (CellML 1.0/1.1 cardiac/neural), or `.orgn` file. Read `model_class`, `conservation_laws_count`, `second_law_farkas`, `positivity_bugs`, `dimensional_diagnostics`, and `thomas_summary` in < 250 tokens.
2. **Certify Structure, Stability & Trajectories:**
   - Call `organon_certify` to emit kernel-agnostic `.orgnc` certificates (Conservation, 2nd Law Farkas, Thomas/Harary, Buckingham Pi).
   - Call `organon_certify_sos` for automatic Sum-of-Squares boundedness, Lyapunov stability (`-V̇ >= 0`), Regions of Attraction (ROA via `auto_constraint` S-procedure), or Control Barrier Function (`ḣ + αh >= 0`) certificates.
   - Call `organon_certify_ode` with `order: 2` (Order-2 Taylor-Picard, cutting wrapping 10x–44x) or `expr_rhs` (`div`/`sin`/`cos`/`exp`) for coupled nonlinear ODE reachability tubes.
   - Cross-verify with `organon_verify_cert` (< 1 ms independent micro-checker) and optionally Lean 4 (`organon_verify_lean`).
3. **Falsify Against Empirical Data:**
   Call `organon_falsify` with explicit sensor calibration risk `delta` (e.g. `0.01`). Report ALL Minimal Unsatisfiable Subsets (`minimal_culprits_mus`) and minimal repairs (`minimal_repairs_mcs`).
4. **Synthesize & Design Next Experiment:**
   If falsified, call `organon_cegis_repair` (`mode="bio"` for missing regulatory feedback or `mode="physics"` for SI-dimensionally-constrained corrective operators), then call `organon_oed_design` to pick the next lab experiment maximizing guaranteed worst-case falsification.

## Non-Negotiable Rules

- Never emit `Float`, `sorry`, `admit`, `native_decide`, `unsafe`, `partial`, `opaque`, `axiom`, `r#"..."#`, `s!"..."`, or `set_option` inside Lean proofs.
- Never declare a model oscillation-free if `ambiguous_jacobian_edges > 0` without respecting the conservative dual-edge interaction graph.
- Always report the BLAKE3 digest of every `.orgnc` certificate and the exact axiom set (`propext`, `Classical.choice`, `Quot.sound`).
- **Break-to-Prove Verification Rule:** A specification, contract, or test suite can be too weak and still pass. Before declaring any code, theorem contract, or scientific repair complete, deliberately introduce plausible bugs (e.g., flip a sign, pass a vacuous zero vector, omit sensor uncertainty, drop a reaction partition) one at a time and verify that the Lean kernel or test suite refuses every single mutant. If any mutant survives, strengthen the contract/test, restore the clean implementation, and report what was caught.
