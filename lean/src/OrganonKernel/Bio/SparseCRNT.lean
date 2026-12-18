/-
  OrganonKernel.Bio.SparseCRNT
  Ergonomic Chemical Reaction Network Theory wrapper over `OrganonKernel.LinearCert`.
  Verifies mass/moiety conservation for 10,000+ sparse reactions in O(E log |c|).
  Zero external dependencies (Lean 4 Init only).
-/

import OrganonKernel.LinearCert

namespace OrganonKernel.Bio

open OrganonKernel.Data
open OrganonKernel.LinearCert

abbrev SparseRxn := SparseCol

abbrev isSparseConservationCert (n : Nat) (rxns : List SparseRxn) (cTree : NatBST Int) : Bool :=
  isConservationCert n rxns cTree

/-- Universal sparse CRNT conservation theorem: holds for EVERY kinetic law `v : Nat → Int`. -/
theorem sparse_conservation_for_all_kinetics
    (n : Nat) (rxns : List SparseRxn) (cTree : NatBST Int)
    (hCert : isSparseConservationCert n rxns cTree = true)
    (v : Nat → Int) :
    sumFin n (fun i => cTree.getD i.val 0 * sparseMatVec (applyWeights rxns v 0) i.val) = 0 :=
  conservation_for_all_kinetics n rxns cTree hCert v

end OrganonKernel.Bio
