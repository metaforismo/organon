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

theorem isSparseConservationCert_append (n : Nat) (c1 c2 : List SparseRxn) (cTree : NatBST Int)
    (h1 : isSparseConservationCert n c1 cTree = true)
    (h2 : isSparseConservationCert n c2 cTree = true) :
    isSparseConservationCert n (c1 ++ c2) cTree = true :=
  isConservationCert_append n c1 c2 cTree h1 h2

/-- Universal sparse CRNT conservation theorem: holds for EVERY kinetic law `v : Nat → Int`. -/
theorem sparse_conservation_for_all_kinetics
    (n : Nat) (rxns : List SparseRxn) (cTree : NatBST Int)
    (hCert : isSparseConservationCert n rxns cTree = true)
    (v : Nat → Int) :
    sumFin n (fun i => cTree.getD i.val 0 * sparseMatVec (applyWeights rxns v 0) i.val) = 0 :=
  conservation_for_all_kinetics n rxns cTree hCert v

theorem sparse_conservation_of_bounded_and_zeroDot
    (n : Nat) (rxns : List SparseRxn) (cTree : NatBST Int)
    (hBounded : isSparseColsBounded n rxns = true)
    (hZeroDot : isZeroDotCert rxns cTree = true)
    (v : Nat → Int) :
    sumFin n (fun i => cTree.getD i.val 0 * sparseMatVec (applyWeights rxns v 0) i.val) = 0 :=
  conservation_of_bounded_and_zeroDot n rxns cTree hBounded hZeroDot v

end OrganonKernel.Bio
