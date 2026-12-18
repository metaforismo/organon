# Organon Mutation & Contract-Strength Audit (`v0.9.0`)

Following the *"Break-to-Prove"* contract verification discipline ("a contract can be too weak and still prove; deliberately break the implementation one bug at a time and verify the build and tests refuse every mutation"), we ran an automated 14-mutant bug-injection campaign (`scripts/mutation_audit.py`) across the Lean 4 TCB and core Rust crates.

## Round 1 -> Round 2 Results

- **Round 1**: `11 / 14` mutants killed, **`3` survived** — exposing three genuine test gaps:
  1. **`M06` (`organon-thermo`)**: Removing the open-system exchange reaction partition (`∅ -> X`, `X -> ∅`) survived because existing unit tests only covered closed networks. **Fix:** added `open_system_exchange_reactions_do_not_trigger_false_perpetual_motion` asserting `internal_irrev_count == 0` and `exchange_irrev_skipped == 2`.
  2. **`M07` (`organon-certgen`)**: Dropping right-subtree recursion in `emit_balanced_nat_bst` survived because no test inspected every emitted key/value pair in the generated Lean BST. **Fix:** added `balanced_nat_bst_preserves_every_left_and_right_subtree_entry` across 15 nodes.
  3. **`M12` (`organon-oed`)**: Dropping sensor half-width inflation (`±σ`) from the OED interval-clique sweep survived because existing test intervals were wide apart. **Fix:** added `oed_accounts_for_sensor_half_width_overlap_on_knife_edge_intervals` with raw gap `0.2` vs `2σ = 0.3`.
- **Round 2 (after test strengthening)**: **`14 / 14` killed (`100.0%` kill rate, `0` survivors)**.

## Full Mutant Ledger

| ID | Crate / Layer | Deliberately Injected Bug | Round 1 | Round 2 |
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
| `M11` | `organon-cegis` | Accept candidate Bio CEGIS edge without checking Thomas break | KILLED | KILLED |
| `M12` | `organon-oed` | Ignore sensor half-width `±σ` in OED interval clique sweep | **SURVIVED** | **KILLED** |
| `M13` | `organon-eval` | Disable raw-string quote-smuggling guard (`r#"""#`) in `lexer_gate` | KILLED | KILLED |
| `M14` | `OrganonKernel` (Lean 4) | Weaken `isConservationCert` dot-product check to tautology | KILLED | KILLED |

## Additional Contract Hardening Completed Alongside Mutation Audit

- **Lean 4 TCB (`OrganonKernel.LinearCert`)**: Strengthened `isBuckinghamPiCert` to verify axis indices `< 7` and at least one nonzero exponent (`buckingham_pi_nontrivial`), and added `nontrivial_conservation_for_all_kinetics` ruling out the vacuous zero vector `c = 0`.
- **Independent `.orgnc` Micro-Checker (`organon-cert`)**: Rejects vacuous all-zero `SparseConservation` and zero-exponent `BuckinghamPi` bundles.
- **Layer-1 RLVR Gate (`lexer_gate.rs`)**: Closed two newly identified Lean 4 lexer-desync vectors — raw strings (`r#"""#`) and interpolated strings (`s!"{by sorry}"`, `m!"{by native_decide}"`) — expanding `tests/redteam.rs` to **36/36 exploits blocked (`0` false positives)**.

Reproduce locally anytime:
```bash
python3 scripts/mutation_audit.py
```
