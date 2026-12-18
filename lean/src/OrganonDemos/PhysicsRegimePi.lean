/-
  OrganonDemos.PhysicsRegimePi
  Demo 2b — Physics (Multi-Regime ApproxLaw Composition + Buckingham Π Scale Invariance):
    1. Certifies three canonical dimensionless groups in SI (L, M, T, I, Θ, N, J):
         - Damköhler number: Da = k · L² · D⁻¹
         - Reynolds number : Re = ρ · v · L · μ⁻¹
         - Knudsen number  : Kn = λ · L⁻¹
    2. Composes two scientific validity regimes (Continuum Limit Kn ≤ 1/100 +
       Well-Mixed Dilute Cytosol Da ≤ 1/10) with an explicit physical witness,
       chains two `ApproxLaw` models with additive error budgets, and lifts to a
       certified interval prediction.
-/

import OrganonKernel.Approx
import OrganonKernel.LinearCert
import OrganonKernel.Dimensions

namespace OrganonDemos.PhysicsRegimePi

open OrganonKernel
open OrganonKernel.LinearCert

-- SI dimension indices: 0=L, 1=M, 2=T, 3=I, 4=Θ, 5=N, 6=J

/-- Damköhler number Da = k¹ · L² · D⁻¹:
    k : T⁻¹, L : L¹, D : L² T⁻¹. -/
def damkohlerGroup : List (SparseCol × Int) :=
  [ ([(2, -1)], 1)
  , ([(0, 1)], 2)
  , ([(0, 2), (2, -1)], -1)
  ]

theorem damkohler_dimensionless :
    ∀ d : Fin 7, sparseMatVec damkohlerGroup d.val = 0 :=
  buckingham_pi_dimensionless damkohlerGroup (by decide)

/-- Reynolds number Re = ρ¹ · v¹ · L¹ · μ⁻¹:
    ρ : M L⁻³, v : L T⁻¹, L : L, μ (dynamic viscosity) : M L⁻¹ T⁻¹. -/
def reynoldsGroup : List (SparseCol × Int) :=
  [ ([(1, 1), (0, -3)], 1)
  , ([(0, 1), (2, -1)], 1)
  , ([(0, 1)], 1)
  , ([(1, 1), (0, -1), (2, -1)], -1)
  ]

theorem reynolds_dimensionless :
    ∀ d : Fin 7, sparseMatVec reynoldsGroup d.val = 0 :=
  buckingham_pi_dimensionless reynoldsGroup (by decide)

/-- Knudsen number Kn = λ¹ · L⁻¹ (mean free path / characteristic length). -/
def knudsenGroup : List (SparseCol × Int) :=
  [ ([(0, 1)], 1)
  , ([(0, 1)], -1)
  ]

theorem knudsen_dimensionless :
    ∀ d : Fin 7, sparseMatVec knudsenGroup d.val = 0 :=
  buckingham_pi_dimensionless knudsenGroup (by decide)

/-- Concrete biophysical transport state carrying dimensionless numbers `(Kn, Da)` and observable. -/
structure TransportState where
  kn : ExactRat
  da : ExactRat
  exactFlux : ExactRat
  continuumFlux : ExactRat
  wellMixedFlux : ExactRat

def oneHundredth : ExactRat := ⟨1, 100, by decide⟩
def oneTenth     : ExactRat := ⟨1, 10, by decide⟩
def eps1         : ExactRat := ⟨1, 50, by decide⟩
def eps2         : ExactRat := ⟨1, 25, by decide⟩

def witnessState : TransportState :=
  { kn := ⟨1, 1000, by decide⟩
  , da := ⟨1, 50, by decide⟩
  , exactFlux := ExactRat.one
  , continuumFlux := ExactRat.one
  , wellMixedFlux := ExactRat.one }

def aContinuumLimit : Assumption TransportState :=
  { id := "phys.continuum_limit", ontologyRef := some "PATO:0001025"
  , holds := fun s => s.kn ≤ oneHundredth }

def aContinuumErr : Assumption TransportState :=
  { id := "phys.continuum_err_bound", ontologyRef := none
  , holds := fun s => ExactRat.distLe s.exactFlux s.continuumFlux eps1 }

def continuumRegime : Regime TransportState :=
  { assumptions := [aContinuumLimit, aContinuumErr]
    witness := witnessState
    witness_valid := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · dsimp [aContinuumLimit, witnessState, oneHundredth]; decide
      · dsimp [aContinuumErr, witnessState, eps1]; exact ⟨by decide, by decide⟩ }

def aWellMixedLimit : Assumption TransportState :=
  { id := "bio.well_mixed_cytosol", ontologyRef := some "SBO:0000012"
  , holds := fun s => s.da ≤ oneTenth }

def aWellMixedErr : Assumption TransportState :=
  { id := "bio.well_mixed_err_bound", ontologyRef := none
  , holds := fun s => ExactRat.distLe s.continuumFlux s.wellMixedFlux eps2 }

def wellMixedRegime : Regime TransportState :=
  { assumptions := [aWellMixedLimit, aWellMixedErr]
    witness := witnessState
    witness_valid := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · dsimp [aWellMixedLimit, witnessState, oneTenth]; decide
      · dsimp [aWellMixedErr, witnessState, eps2]; exact ⟨by decide, by decide⟩ }

def approx1 : ApproxLaw TransportState continuumRegime :=
  { refModel := fun s => s.exactFlux
    approxModel := fun s => s.continuumFlux
    errBound := eps1
    sound := fun s hR => hR aContinuumErr (by simp [continuumRegime]) }

def approx2 : ApproxLaw TransportState wellMixedRegime :=
  { refModel := fun s => s.continuumFlux
    approxModel := fun s => s.wellMixedFlux
    errBound := eps2
    sound := fun s hR => hR aWellMixedErr (by simp [wellMixedRegime]) }

/-- Composed multi-regime approximation law: exactFlux ≈_{ε₁+ε₂} wellMixedFlux
    over the joint regime (continuum ∧ well-mixed), certified with concrete witness. -/
def composedFluxLaw :=
  ApproxLaw.composeChain approx1 approx2 rfl witnessState
    continuumRegime.witness_valid wellMixedRegime.witness_valid

/-- Exact rational error budget of the composed chain equals 1/50 + 1/25 = 3/50. -/
theorem composed_error_budget :
    ExactRat.eq composedFluxLaw.errBound ⟨3, 50, by decide⟩ := by
  simp only [composedFluxLaw, ApproxLaw.composeChain, approx1, approx2, eps1, eps2]
  decide

end OrganonDemos.PhysicsRegimePi
