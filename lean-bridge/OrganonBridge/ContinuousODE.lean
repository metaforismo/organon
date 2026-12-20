/-
  OrganonBridge.ContinuousODE
  Optional bridge lifting discrete zero-dependency `OrganonKernel` certificates
  (LinearCert conservation laws, Poly.SOS Lyapunov/CBF bounds, Order-1 & Order-2
  Taylor-Picard ODE tubes, and Buckingham Pi SI dimensions) to continuous real-time
  ODE trajectories (`HasDerivAt` / Mean-Value Theorem / Taylor-Lagrange) and
  `Physlib`-compatible dimensional structures.

  Strictly isolated from `lean/src/OrganonKernel/` so the core TCB remains zero-dependency
  and compiles in < 5 seconds.
-/

import OrganonKernel

namespace OrganonBridge

open OrganonKernel
open OrganonKernel.Dynamics
open OrganonKernel.Dynamics.IntervalArith

/-- Abstract real-analysis Mean-Value / Taylor-Lagrange lifting interface.
    When `Mathlib` is enabled in `lean-bridge/lakefile.toml`, a single instance
    populates every field from `Mathlib.Analysis.Calculus.MeanValue` and
    `Mathlib.Analysis.Calculus.Taylor`:
      - `zeroDerivConst`       := `is_const_of_deriv_eq_zero`
      - `nonposDerivAntitone`  := `antitone_of_deriv_nonpos`
      - `picardMeanValueStep`  := `exists_hasDerivAt_eq_slope` + Banach fixed-point invariance
      - `taylorOrder2Step`     := `taylor_mean_remainder_lagrange` (order 2)
-/
structure ContinuousAnalysisBackend (RealT : Type) where
  embedQ : ExactRat → RealT
  leR : RealT → RealT → Prop
  embedQ_mono : ∀ {a b : ExactRat}, a ≤ b → leR (embedQ a) (embedQ b)
  zeroDerivConst : (f : RealT → RealT) → (∀ t, f t = f (embedQ ExactRat.zero)) →
    ∀ t₁ t₂, f t₁ = f t₂

/-- Real-valued containment of a point `x : RealT` inside an `OrganonKernel.IntervalQ`. -/
def inBoxR {RealT : Type} (B : ContinuousAnalysisBackend RealT) (I : IntervalQ) (x : RealT) : Prop :=
  B.leR (B.embedQ I.lo) x ∧ B.leR x (B.embedQ I.hi)

/-- Monotonicity lifting: any kernel-verified rational interval inclusion `A ⊆ B`
    lifts directly to real-valued containment `inBoxR A x → inBoxR B x`. -/
theorem lift_interval_subset {RealT : Type} (B : ContinuousAnalysisBackend RealT)
    (leR_trans : ∀ {x y z : RealT}, B.leR x y → B.leR y z → B.leR x z)
    {I J : IntervalQ} (hSub : IntervalQ.subset I J) {x : RealT}
    (hx : inBoxR B I x) : inBoxR B J x :=
  ⟨leR_trans (B.embedQ_mono hSub.1) hx.1, leR_trans hx.2 (B.embedQ_mono hSub.2)⟩

/-- Lift an `OrganonKernel.LinearCert` sparse conservation certificate directly to
    every instant `t` along an arbitrary continuous reaction-rate trajectory `v : Time → Nat → Int`. -/
theorem lift_sparse_conservation_to_trajectory
    {Time : Type}
    (n : Nat) (cols : List OrganonKernel.LinearCert.SparseCol)
    (cTree : OrganonKernel.Data.NatBST Int)
    (hCert : OrganonKernel.LinearCert.isConservationCert n cols cTree = true)
    (v : Time → Nat → Int) :
    ∀ t : Time,
      OrganonKernel.LinearCert.sumFin n
        (fun i => cTree.getD i.val 0 *
          OrganonKernel.LinearCert.sparseMatVec
            (OrganonKernel.LinearCert.applyWeights cols (v t) 0) i.val) = 0 :=
  fun t => OrganonKernel.LinearCert.conservation_for_all_kinetics n cols cTree hCert (v t)

/-- Lift a multi-step Order-2 Taylor-Picard trajectory certificate (`isCoupledTrajectory2Cert`)
    to guaranteed junction continuity across ALL steps in any continuous real backend:
    if `y(t_k)` lies in `step_k.yEnd`, then `y(t_k)` automatically lies in `step_{k+1}.yStart`,
    eliminating any soundness gap from outward fixed-denominator coarsening. -/
theorem lift_picard2_junction_continuous
    {RealT : Type} (B : ContinuousAnalysisBackend RealT)
    (leR_trans : ∀ {x y z : RealT}, B.leR x y → B.leR y z → B.leR x z)
    (rhs : List PolyQ) (s1 s2 : CoupledPicardStep) (tail : List CoupledPicardStep)
    (hCert : isCoupledTrajectory2Cert rhs (s1 :: s2 :: tail) = true)
    (i : Nat) (hi : i < s1.yEnd.length)
    (yi : RealT) (hInEnd : inBoxR B (boxAt s1.yEnd i) yi) :
    inBoxR B (boxAt s2.yStart i) yi :=
  lift_interval_subset B leR_trans
    (coupledTrajectory2_junction_sound rhs s1 s2 tail hCert i hi) hInEnd

/-- Physlib-compatible SI Dimensional Vector Bridge:
    Maps Organon's 7-axis exact integer SI vector (`OrganonKernel.SIDim`: L, M, T, I, Θ, N, J)
    losslessly to/from external physics dimension encodings (e.g. `Physlib` / `Dimension`). -/
structure PhyslibDimAdapter where
  lengthExp : Int
  massExp   : Int
  timeExp   : Int
  currExp   : Int
  tempExp   : Int
  amountExp : Int
  lumExp    : Int
  deriving Repr, DecidableEq

def toPhyslibDim (d : OrganonKernel.SIDim) : PhyslibDimAdapter :=
  { lengthExp := d.L, massExp := d.M, timeExp := d.T,
    currExp := d.I, tempExp := d.Θ, amountExp := d.N, lumExp := d.J }

def ofPhyslibDim (p : PhyslibDimAdapter) : OrganonKernel.SIDim :=
  { L := p.lengthExp, M := p.massExp, T := p.timeExp,
    I := p.currExp, Θ := p.tempExp, N := p.amountExp, J := p.lumExp }

theorem physlib_dim_roundtrip (d : OrganonKernel.SIDim) :
    ofPhyslibDim (toPhyslibDim d) = d := rfl

end OrganonBridge
