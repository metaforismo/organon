# Organon Mutation & Contract-Strength Audit (`v1.2.0`)

Following the *"Break-to-Prove"* contract verification discipline ("a contract can be too weak and still prove; deliberately break the implementation one bug at a time and verify the build and tests refuse every mutation"), we execute an automated **30-mutant bug-injection campaign** (`scripts/mutation_audit.py`) spanning the Lean 4 `OrganonKernel` TCB (`LinearCert`, `NatBST`, `PicardNonlinear`, `Prob.Concentration`), Layer-2 `OrganonDaemon`, automatic SOS & Auto S-Procedure synthesizer, Order-2 Taylor-Picard / Estrin transcendental ODE engine, CellML SI dimensional auditor, Wegscheider multi-compartment guard, and all core Rust verification crates.

## Real Contract & Test Gaps Discovered and Closed (9 Total)

Across four deliberate mutation campaigns, **9 real gaps** initially survived and were immediately closed with targeted contracts/tests before reaching a **`30 / 30` (`100.0%`) kill rate (`0` survivors)**:

1. **`M06` (`organon-thermo`)**: Removing the open-system exchange reaction partition (`∅ -> X`, `X -> ∅`) survived because existing tests only covered closed networks. **Fix:** added `open_system_exchange_reactions_do_not_trigger_false_perpetual_motion`.
2. **`M07` (`organon-certgen`)**: Dropping right-subtree recursion in `emit_balanced_nat_bst` survived because no test verified every emitted key/value pair. **Fix:** added `balanced_nat_bst_preserves_every_left_and_right_subtree_entry` across 15 nodes.
3. **`M11` (`organon-cegis`)**: Inverting cycle parity in `shortest_cycle_len_via` survived because the Repressilator test only asserted the inhibition repair (`cI -| LacI`) and not the activation-sign negative-feedback repair (`TetR (+)-> LacI`). **Fix:** added explicit coverage for both sign polarities.
4. **`M12` (`organon-oed`)**: Dropping sensor half-width inflation (`±σ`) in the OED interval clique sweep survived because fixture intervals were far apart. **Fix:** added knife-edge boundary test (`gap = 0.2 < 2σ = 0.3`).
5. **`M15` (`OrganonKernel.Data.NatBST`)**: Swapping the left and right branches in `NatBST.get?` survived `lake build OrganonKernel OrganonDemos` because no in-kernel `rfl` self-check tested multi-level BST lookup. **Fix:** added `NatBST.get?_contract_check` verifying left, root, right, and absent lookups at kernel build time.
6. **`M16` (`organon-cert`)**: Disabling the `PICARD_JUNCTION_DISCONTINUITY` check in `CoupledPicardODE` survived because no unit test attempted a teleporting multi-step Picard trajectory. **Fix:** added valid-vs-broken 2-step Picard junction tests.
7. **`M19` (`organon-numerics`, `v1.1.0`)**: Zeroing out the Order-2 Taylor-Picard `(h^2/2) * L_f(F)` term survived because the Van der Pol test only checked width ratio `w2 * 10 < w1` (unsoundly shrinking `w2` made the ratio look even better!). **Fix:** added an independent exact Order-2 Taylor-Picard enclosure verification loop (`hull2 ⊆ apriori` and `end2 ⊆ y_end`) across every step.
8. **`M21` (`organon-sos`, `v1.1.0`)**: Accepting a negative diagonal pivot in `exact_pivoted_ldlt` survived because `organon-cert::verify_bundle_independent` downstream still rejected negative weights, leaving `exact_pivoted_ldlt` itself without a direct indefiniteness test. **Fix:** added `exact_pivoted_ldlt_rejects_indefinite_matrix_directly`.
9. **`M25` (`organon-cellml`, `v1.2.0`)**: Disabling the incompatible-SI addition check (`!c.same_physical_dim(&d)`) in `infer_expr_dim` survived because the initial CellML dimensional unit test only tested non-dimensionless `exp(V)` arguments and not `volt + second` addition. **Fix:** added explicit incompatible-SI addition test in `cellml_dimensional_auditor_catches_unit_mismatch_and_transcendental_non_dimensionless`.

## Complete 30-Mutant Ledger (`30 / 30` Killed = `100.0%`)

| ID | Crate / Layer | Deliberately Injected Bug | First Run | Final |
| --- | --- | --- | --- | --- |
| `M01` | `organon-ir` | Corrupt `parse_decimal_exact` negative exponent scaling | KILLED | KILLED |
| `M02` | `organon-numerics` | Round Picard interval inward instead of outward | KILLED | KILLED |
| `M03` | `organon-sbml` | Skip `<functionDefinition>` $\beta$-inlining substitution | KILLED | KILLED |
| `M04` | `organon-sym` | Drop DAE `AssignmentRule` awareness in boundary positivity | KILLED | KILLED |
| `M05` | `organon-sym` | Invert negative-edge parity in Thomas Harary 2-coloring | KILLED | KILLED |
| `M06` | `organon-thermo` | Drop internal-vs-exchange partition in 2nd-Law Farkas | **SURVIVED** | **KILLED** |
| `M07` | `organon-certgen` | Drop right-subtree recursion in `emit_balanced_nat_bst` | **SURVIVED** | **KILLED** |
| `M08` | `organon-cert` | Omit `tcb_hash` from `.orgnc` BLAKE3 seal | KILLED | KILLED |
| `M09` | `organon-cert` | Accept vacuous all-zero conservation vector in micro-checker | KILLED | KILLED |
| `M10` | `organon-falsify` | Return full assumption set instead of minimal QuickXplain MUS | KILLED | KILLED |
| `M11` | `organon-cegis` | Invert cycle parity requirement in `shortest_cycle_len_via` | **SURVIVED** | **KILLED** |
| `M12` | `organon-oed` | Ignore sensor half-width `±σ` in OED interval clique sweep | **SURVIVED** | **KILLED** |
| `M13` | `organon-eval` | Disable raw-string quote-smuggling guard (`r#"""#`) in `lexer_gate` | KILLED | KILLED |
| `M14` | `OrganonKernel` (Lean 4) | Weaken `isConservationCert` `colDotTree` check to tautology | KILLED | KILLED |
| `M15` | `OrganonKernel.Data.NatBST` | Swap left/right subtree branch in `NatBST.get?` | **SURVIVED** | **KILLED** |
| `M16` | `organon-cert` | Disable Picard ODE multi-step junction continuity check | **SURVIVED** | **KILLED** |
| `M17` | `organon-cegis` | Drop source-to-sink cascade closure bonus in Bio CEGIS MDL | KILLED | KILLED |
| `M18` | `OrganonDaemon` (Layer 2) | Disable parsed-AST `set_option` heartbeat bypass guard | KILLED | KILLED |
| `M19` | `organon-numerics` | Zero out Order-2 Taylor-Picard `(h^2/2)*L_f(F)` term | **SURVIVED** | **KILLED** |
| `M20` | `organon-numerics` | Allow interval reciprocal `inv()` when denominator contains 0 | KILLED | KILLED |
| `M21` | `organon-sos` | Accept negative diagonal pivot in exact rational `LDL^T` | **SURVIVED** | **KILLED** |
| `M22` | `organon-eval` | Disable `MAX_AST_DEPTH_EXCEEDED` DoS guard in `check_resource_limits` | KILLED | KILLED |
| `M23` | `organon-thermo` | Skip Wegscheider detailed-balance tolerance threshold check | KILLED | KILLED |
| `M24` | `OrganonKernel` (Lean 4) | Drop Order-2 endpoint inclusion check in `isCoupledStep2Cert` | KILLED | KILLED |
| `M25` | `organon-cellml` | Disable incompatible-SI addition check in CellML dimensional auditor | **SURVIVED** | **KILLED** |
| `M26` | `organon-sos` | Invert Auto S-Procedure multiplier sign (`-p_bi`) | KILLED | KILLED |
| `M27` | `organon-thermo` | Drop multi-compartment unequal-volume Wegscheider zero-FP guard | KILLED | KILLED |
| `M28` | `organon-cert` | Allow FWER union-bound budget overflow (`sum > alpha`) in `.orgnc` | KILLED | KILLED |
| `M29` | `OrganonKernel.Prob` (Lean 4) | Drop `sumList deltas <= alpha` check in `isFwerBudgetCert` | KILLED | KILLED |
| `M30` | `organon-numerics` | Drop Lagrange remainder in Estrin `exp_taylor6` enclosure | KILLED | KILLED |

Reproduce locally anytime:
```bash
python3 scripts/mutation_audit.py
```
