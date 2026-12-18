/-
  OrganonDemos.LockedSpecs
  Immutable target propositions for RLVR evaluation and live red-team verification.
-/

import OrganonKernel

namespace OrganonDemos.LockedSpecs

open OrganonKernel
open OrganonKernel.Data
open OrganonKernel.LinearCert
open OrganonKernel.Poly

/-- Target 1: Mass conservation on Michaelis-Menten enzymatic network (E + S ⇌ ES -> E + P).
    Species: 0=E, 1=S, 2=ES, 3=P. Conservation: E + ES = const. -/
def mmRxns : List SparseCol :=
  [ [(0, -1), (1, -1), (2, 1)]   -- E + S -> ES
  , [(0, 1),  (1, 1),  (2, -1)]  -- ES -> E + S
  , [(0, 1),  (2, -1), (3, 1)]   -- ES -> E + P
  ]

def enzymeTree : NatBST Int :=
  NatBST.node 2 1 (NatBST.node 0 1 NatBST.empty NatBST.empty) NatBST.empty

def Target_MM_EnzymeConservation : Prop :=
  ∀ v : Nat → Int,
    sumFin 4 (fun i => enzymeTree.getD i.val 0 * sparseMatVec (applyWeights mmRxns v 0) i.val) = 0

/-- Target 2: Buckingham Π dimensionless Damköhler number Da = k * L^2 / D.
    SI dims: L=[L:1], D=[L:2, T:-1], k=[T:-1]. -/
def damkohlerGroup : List (SparseCol × Int) :=
  [ ([(2, -1)], 1)             -- k^1
  , ([(0, 1)], 2)              -- L^2
  , ([(0, 2), (2, -1)], -1)    -- D^(-1)
  ]

def Target_Buckingham_Damkohler : Prop :=
  ∀ d : Fin 7, sparseMatVec damkohlerGroup d.val = 0

/-- Target 3: 2HDM-style quartic Higgs potential boundedness from below:
    V(x, y) = 2 x^4 - 4 x^2 y^2 + 3 y^4 ≥ 0 for all integer/real field amplitudes. -/
def higgsQuarticPoly : Poly :=
  [ ([(0, 4)], 2), ([(0, 2), (1, 2)], -4), ([(1, 4)], 3) ]

def Target_HiggsQuartic_NonNeg : Prop :=
  ∀ env : Nat → Int, 0 ≤ evalPoly env higgsQuarticPoly

end OrganonDemos.LockedSpecs
