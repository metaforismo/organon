/-
  OrganonKernel.Dynamics.PicardNonlinear
  Zero-oracle multivariate polynomial interval arithmetic + coupled multi-step
  nonlinear ODE Picard-Lindelöf trajectory certification WITH full soundness theorems.
  Zero external dependencies, exact rational arithmetic only.
-/

import OrganonKernel.ExactRat
import OrganonKernel.Dynamics.Picard

namespace OrganonKernel.Dynamics

open OrganonKernel

namespace IntervalArith

def min4 (a b c d : ExactRat) : ExactRat := ExactRat.min (ExactRat.min a b) (ExactRat.min c d)
def max4 (a b c d : ExactRat) : ExactRat := ExactRat.max (ExactRat.max a b) (ExactRat.max c d)

theorem min4_le_1 (a b c d : ExactRat) : min4 a b c d ≤ a :=
  ExactRat.le_trans (ExactRat.min_le_left _ _) (ExactRat.min_le_left _ _)
theorem min4_le_2 (a b c d : ExactRat) : min4 a b c d ≤ b :=
  ExactRat.le_trans (ExactRat.min_le_left _ _) (ExactRat.min_le_right _ _)
theorem min4_le_3 (a b c d : ExactRat) : min4 a b c d ≤ c :=
  ExactRat.le_trans (ExactRat.min_le_right _ _) (ExactRat.min_le_left _ _)
theorem min4_le_4 (a b c d : ExactRat) : min4 a b c d ≤ d :=
  ExactRat.le_trans (ExactRat.min_le_right _ _) (ExactRat.min_le_right _ _)

theorem le_max4_1 (a b c d : ExactRat) : a ≤ max4 a b c d :=
  ExactRat.le_trans (ExactRat.left_le_max _ _) (ExactRat.left_le_max _ _)
theorem le_max4_2 (a b c d : ExactRat) : b ≤ max4 a b c d :=
  ExactRat.le_trans (ExactRat.right_le_max _ _) (ExactRat.left_le_max _ _)
theorem le_max4_3 (a b c d : ExactRat) : c ≤ max4 a b c d :=
  ExactRat.le_trans (ExactRat.left_le_max _ _) (ExactRat.right_le_max _ _)
theorem le_max4_4 (a b c d : ExactRat) : d ≤ max4 a b c d :=
  ExactRat.le_trans (ExactRat.right_le_max _ _) (ExactRat.right_le_max _ _)

def pointInterval (x : ExactRat) : IntervalQ :=
  ⟨x, x, ExactRat.le_refl x⟩

theorem pointInterval_contains (x : ExactRat) : (pointInterval x).contains x :=
  ⟨ExactRat.le_refl x, ExactRat.le_refl x⟩

/-- Exact arbitrary-sign closed interval multiplication. -/
def mulInterval (A B : IntervalQ) : IntervalQ :=
  let p1 := ExactRat.mul A.lo B.lo
  let p2 := ExactRat.mul A.lo B.hi
  let p3 := ExactRat.mul A.hi B.lo
  let p4 := ExactRat.mul A.hi B.hi
  ⟨min4 p1 p2 p3 p4, max4 p1 p2 p3 p4,
   ExactRat.le_trans (min4_le_1 p1 p2 p3 p4) (le_max4_1 p1 p2 p3 p4)⟩

/-- Fundamental Theorem of Exact Interval Multiplication (pure Lean 4 Init). -/
theorem mulInterval_contains {A B : IntervalQ} {x y : ExactRat}
    (hA : A.contains x) (hB : B.contains y) :
    (mulInterval A B).contains (ExactRat.mul x y) := by
  unfold mulInterval
  rcases ExactRat.le_total ExactRat.zero x with hxPos | hxNeg
  · have hLo : ExactRat.mul x B.lo ≤ ExactRat.mul x y := ExactRat.mul_le_mul_of_nonneg_left hxPos hB.1
    have hHi : ExactRat.mul x y ≤ ExactRat.mul x B.hi := ExactRat.mul_le_mul_of_nonneg_left hxPos hB.2
    constructor
    · rcases ExactRat.le_total ExactRat.zero B.lo with hblo | hblo
      · exact ExactRat.le_trans (min4_le_1 _ _ _ _)
          (ExactRat.le_trans (ExactRat.mul_le_mul_of_nonneg_right hA.1 hblo) hLo)
      · exact ExactRat.le_trans (min4_le_3 _ _ _ _)
          (ExactRat.le_trans (ExactRat.mul_le_mul_of_nonpos_right hA.2 hblo) hLo)
    · rcases ExactRat.le_total ExactRat.zero B.hi with hbhi | hbhi
      · exact ExactRat.le_trans hHi
          (ExactRat.le_trans (ExactRat.mul_le_mul_of_nonneg_right hA.2 hbhi) (le_max4_4 _ _ _ _))
      · exact ExactRat.le_trans hHi
          (ExactRat.le_trans (ExactRat.mul_le_mul_of_nonpos_right hA.1 hbhi) (le_max4_2 _ _ _ _))
  · have hLo : ExactRat.mul x B.hi ≤ ExactRat.mul x y := ExactRat.mul_le_mul_of_nonpos_left hxNeg hB.2
    have hHi : ExactRat.mul x y ≤ ExactRat.mul x B.lo := ExactRat.mul_le_mul_of_nonpos_left hxNeg hB.1
    constructor
    · rcases ExactRat.le_total ExactRat.zero B.hi with hbhi | hbhi
      · exact ExactRat.le_trans (min4_le_2 _ _ _ _)
          (ExactRat.le_trans (ExactRat.mul_le_mul_of_nonneg_right hA.1 hbhi) hLo)
      · exact ExactRat.le_trans (min4_le_4 _ _ _ _)
          (ExactRat.le_trans (ExactRat.mul_le_mul_of_nonpos_right hA.2 hbhi) hLo)
    · rcases ExactRat.le_total ExactRat.zero B.lo with hblo | hblo
      · exact ExactRat.le_trans hHi
          (ExactRat.le_trans (ExactRat.mul_le_mul_of_nonneg_right hA.2 hblo) (le_max4_3 _ _ _ _))
      · exact ExactRat.le_trans hHi
          (ExactRat.le_trans (ExactRat.mul_le_mul_of_nonpos_right hA.1 hblo) (le_max4_1 _ _ _ _))

def powRat (x : ExactRat) : Nat → ExactRat
  | 0 => ExactRat.one
  | n + 1 => ExactRat.mul x (powRat x n)

def powInterval (A : IntervalQ) : Nat → IntervalQ
  | 0 => pointInterval ExactRat.one
  | n + 1 => mulInterval A (powInterval A n)

theorem powInterval_contains {A : IntervalQ} {x : ExactRat} (hA : A.contains x) (n : Nat) :
    (powInterval A n).contains (powRat x n) := by
  induction n with
  | zero => exact pointInterval_contains ExactRat.one
  | succ n ih => exact mulInterval_contains hA ih

/-- Multivariate rational polynomial `ℚ[x_0, ..., x_{d-1}]` for nonlinear ODE vector fields. -/
abbrev MonoQ := List (Nat × Nat)
abbrev PolyQ := List (MonoQ × ExactRat)

def evalMonoQ (env : Nat → ExactRat) : MonoQ → ExactRat
  | [] => ExactRat.one
  | (v, e) :: ms => ExactRat.mul (powRat (env v) e) (evalMonoQ env ms)

def evalMonoInterval (box : Nat → IntervalQ) : MonoQ → IntervalQ
  | [] => pointInterval ExactRat.one
  | (v, e) :: ms => mulInterval (powInterval (box v) e) (evalMonoInterval box ms)

theorem evalMonoInterval_sound (box : Nat → IntervalQ) (env : Nat → ExactRat)
    (hEnv : ∀ v, (box v).contains (env v)) (m : MonoQ) :
    (evalMonoInterval box m).contains (evalMonoQ env m) := by
  induction m with
  | nil => exact pointInterval_contains ExactRat.one
  | cons hd tl ih =>
    rcases hd with ⟨v, e⟩
    exact mulInterval_contains (powInterval_contains (hEnv v) e) ih

def evalPolyQ (env : Nat → ExactRat) : PolyQ → ExactRat
  | [] => ExactRat.zero
  | (m, c) :: ps => ExactRat.mul c (evalMonoQ env m) + evalPolyQ env ps

def evalPolyInterval (box : Nat → IntervalQ) : PolyQ → IntervalQ
  | [] => pointInterval ExactRat.zero
  | (m, c) :: ps =>
    addInterval (mulInterval (pointInterval c) (evalMonoInterval box m)) (evalPolyInterval box ps)

/-- Zero-Oracle Multivariate Polynomial Inclusion Theorem:
    the kernel computes a rigorous vector-field enclosure `f(B)` internally. -/
theorem evalPolyInterval_sound (box : Nat → IntervalQ) (env : Nat → ExactRat)
    (hEnv : ∀ v, (box v).contains (env v)) (p : PolyQ) :
    (evalPolyInterval box p).contains (evalPolyQ env p) := by
  induction p with
  | nil => exact pointInterval_contains ExactRat.zero
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    exact addInterval_contains
      (mulInterval_contains (pointInterval_contains c) (evalMonoInterval_sound box env hEnv m))
      ih

/-- Safe lookup into a `d`-dimensional interval box. -/
def boxAt (boxes : List IntervalQ) (i : Nat) : IntervalQ :=
  boxes.getD i (pointInterval ExactRat.zero)

/-- Single coupled Picard-Lindelöf step for a `d`-dimensional ODE `dy_i/dt = f_i(y)`. -/
structure CoupledPicardStep where
  yStart     : List IntervalQ
  aprioriBox : List IntervalQ
  yEnd       : List IntervalQ
  h          : ExactRat
  hh         : ExactRat.zero ≤ h

/-- Exact variable-index bounds check for polynomial vector fields:
    ensures every variable index in `p` satisfies `v < d` (prevents silent OOB zeroing). -/
def polyVarsBounded (d : Nat) (p : PolyQ) : Bool :=
  p.all fun (m, _) => m.all fun (v, _) => v < d

/-- Kernel checker for one coupled nonlinear Picard step:
    1. `Y₀[i] + [0, h] · evalPolyInterval(B, f_i) ⊆ B[i]`  (a-priori invariance)
    2. `Y₀[i] + [h, h] · evalPolyInterval(B, f_i) ⊆ Y₁[i]` (tight endpoint enclosure) -/
def isCoupledStepCert (rhs : List PolyQ) (st : CoupledPicardStep) : Bool :=
  (rhs.length == st.yStart.length) &&
  (rhs.length == st.aprioriBox.length) &&
  (rhs.length == st.yEnd.length) &&
  (rhs.all (polyVarsBounded rhs.length)) &&
  (List.range rhs.length).all fun i =>
    let fi   := rhs.getD i []
    let fBox := evalPolyInterval (boxAt st.aprioriBox) fi
    let y0i  := boxAt st.yStart i
    let bi   := boxAt st.aprioriBox i
    let y1i  := boxAt st.yEnd i
    let hull := addInterval y0i (stepHull st.h st.hh fBox)
    let endB := addInterval y0i (mulInterval (pointInterval st.h) fBox)
    decide (IntervalQ.subset hull bi) && decide (IntervalQ.subset endB y1i)

/-- Soundness Theorem for a Coupled Nonlinear Picard Step:
    If `isCoupledStepCert rhs st = true`, then for EVERY coordinate `i < rhs.length`,
    EVERY initial state `y0_i ∈ st.yStart[i]`, EVERY intermediate point `ξ ∈ st.aprioriBox`,
    and EVERY `s ∈ [0, h]`:
      (a) `y0_i + s · f_i(ξ) ∈ st.aprioriBox[i]` (a-priori invariance across `[0, h]`)
      (b) `y0_i + h · f_i(ξ) ∈ st.yEnd[i]`       (tight endpoint enclosure at `t₀ + h`). -/
theorem coupledStep_sound
    (rhs : List PolyQ) (st : CoupledPicardStep)
    (hCert : isCoupledStepCert rhs st = true)
    (i : Nat) (hi : i < rhs.length)
    (y0i s : ExactRat) (ξ : Nat → ExactRat)
    (hy0 : (boxAt st.yStart i).contains y0i)
    (hξ  : ∀ v, (boxAt st.aprioriBox v).contains (ξ v))
    (hs0 : ExactRat.zero ≤ s) (hsh : s ≤ st.h) :
    (boxAt st.aprioriBox i).contains (y0i + ExactRat.mul s (evalPolyQ ξ (rhs.getD i []))) ∧
    (boxAt st.yEnd i).contains (y0i + ExactRat.mul st.h (evalPolyQ ξ (rhs.getD i []))) := by
  unfold isCoupledStepCert at hCert
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hCert
  have hAll := hCert.2
  rw [List.all_eq_true] at hAll
  have hCoord := hAll i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true] at hCoord
  have hHullSub : IntervalQ.subset
      (addInterval (boxAt st.yStart i)
        (stepHull st.h st.hh (evalPolyInterval (boxAt st.aprioriBox) (rhs.getD i []))))
      (boxAt st.aprioriBox i) := of_decide_eq_true hCoord.1
  have hEndSub : IntervalQ.subset
      (addInterval (boxAt st.yStart i)
        (mulInterval (pointInterval st.h) (evalPolyInterval (boxAt st.aprioriBox) (rhs.getD i []))))
      (boxAt st.yEnd i) := of_decide_eq_true hCoord.2
  have hfSound := evalPolyInterval_sound (boxAt st.aprioriBox) ξ hξ (rhs.getD i [])
  constructor
  · have hInc := stepHull_contains st.hh hs0 hsh hfSound
    exact IntervalQ.subset_contains hHullSub (addInterval_contains hy0 hInc)
  · have hMul := mulInterval_contains (pointInterval_contains st.h) hfSound
    exact IntervalQ.subset_contains hEndSub (addInterval_contains hy0 hMul)

/-- Multi-step coupled trajectory checker (`Y₀ → Y₁ → ... → Y_K`, non-empty) enforcing
    step certification AND exact junction inclusion `st_k.yEnd ⊆ st_{k+1}.yStart`. -/
def isCoupledTrajectoryCert (rhs : List PolyQ) : List CoupledPicardStep → Bool
  | [] => false
  | [s] => isCoupledStepCert rhs s
  | s1 :: s2 :: rest =>
    isCoupledStepCert rhs s1 &&
    (s1.yEnd.length == s2.yStart.length) &&
    ((List.range s1.yEnd.length).all fun i =>
      decide (IntervalQ.subset (boxAt s1.yEnd i) (boxAt s2.yStart i))) &&
    isCoupledTrajectoryCert rhs (s2 :: rest)

/-- Soundness of every step and every junction inside a certified multi-step trajectory. -/
theorem coupledTrajectory_all_steps_sound
    (rhs : List PolyQ) (steps : List CoupledPicardStep)
    (hCert : isCoupledTrajectoryCert rhs steps = true) :
    ∀ s ∈ steps, isCoupledStepCert rhs s = true := by
  induction steps with
  | nil => intro _ h; cases h
  | cons s1 rest ih =>
    cases rest with
    | nil =>
      intro s hs
      simp only [List.mem_singleton] at hs
      subst hs
      exact hCert
    | cons s2 tail =>
      unfold isCoupledTrajectoryCert at hCert
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hCert
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hTail
      · exact hCert.1.1.1
      · exact ih hCert.2 s hTail

/-- Junction continuity theorem: every consecutive pair `(s1, s2)` in a certified
    trajectory satisfies `s1.yEnd[i] ⊆ s2.yStart[i]`, enabling outward dyadic coarsening
    between steps so rational denominators remain bounded across 1,000+ steps. -/
theorem coupledTrajectory_junction_sound
    (rhs : List PolyQ) (s1 s2 : CoupledPicardStep) (tail : List CoupledPicardStep)
    (hCert : isCoupledTrajectoryCert rhs (s1 :: s2 :: tail) = true)
    (i : Nat) (hi : i < s1.yEnd.length) :
    IntervalQ.subset (boxAt s1.yEnd i) (boxAt s2.yStart i) := by
  unfold isCoupledTrajectoryCert at hCert
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hCert
  have hAll := hCert.1.2
  rw [List.all_eq_true] at hAll
  exact of_decide_eq_true (hAll i (List.mem_range.mpr hi))

/-- Compositional step-by-step constructor for Order-1 trajectories (eliminates heartbeat blowup on 100+ steps). -/
theorem isCoupledTrajectoryCert_cons_of_parts (rhs : List PolyQ)
    (s1 s2 : CoupledPicardStep) (rest : List CoupledPicardStep)
    (h1 : isCoupledStepCert rhs s1 = true)
    (hJunc : ((s1.yEnd.length == s2.yStart.length) &&
      (List.range s1.yEnd.length).all fun i =>
        decide (IntervalQ.subset (boxAt s1.yEnd i) (boxAt s2.yStart i))) = true)
    (hRest : isCoupledTrajectoryCert rhs (s2 :: rest) = true) :
    isCoupledTrajectoryCert rhs (s1 :: s2 :: rest) = true := by
  unfold isCoupledTrajectoryCert
  rw [Bool.and_eq_true] at hJunc
  simp [h1, hJunc.1, hJunc.2, hRest]

/-! ## Order-2 Taylor-Picard Coupled Nonlinear ODE Enclosures (10x-100x Wrapping Reduction) -/

/-- Exact symbolic coordinate derivative of a monomial `∏ x_u^{e_u}` w.r.t. variable `v`. -/
def derivMonoQ (v : Nat) : MonoQ → PolyQ
  | [] => []
  | (u, e) :: ms =>
    let dHead : PolyQ :=
      if u == v then
        match e with
        | 0 => []
        | k + 1 => [((u, k) :: ms, ExactRat.ofInt (k + 1))]
      else []
    let dTail : PolyQ :=
      (derivMonoQ v ms).map fun (m', c') => ((u, e) :: m', c')
    dHead ++ dTail

/-- Exact symbolic coordinate derivative `∂p/∂x_v` of a multivariate rational polynomial. -/
def derivPolyQ (v : Nat) : PolyQ → PolyQ
  | [] => []
  | (m, c) :: ps =>
    ((derivMonoQ v m).map fun (m', c') => (m', ExactRat.mul c c')) ++ derivPolyQ v ps

/-- Exact rational Lie derivative `L_f p(ξ) = ∑_j (∂p/∂x_j)(ξ) · f_j(ξ)`. -/
def evalLieDerivQGo (rhs : List PolyQ) (ξ : Nat → ExactRat) (p : PolyQ) (j : Nat) :
    List PolyQ → ExactRat
  | [] => ExactRat.zero
  | fj :: rest =>
    ExactRat.mul (evalPolyQ ξ (derivPolyQ j p)) (evalPolyQ ξ fj) +
    evalLieDerivQGo rhs ξ p (j + 1) rest

def evalLieDerivQ (rhs : List PolyQ) (ξ : Nat → ExactRat) (p : PolyQ) : ExactRat :=
  evalLieDerivQGo rhs ξ p 0 rhs

/-- Zero-oracle interval enclosure of the Lie derivative `L_f p(B)` computed directly
    from `∂p/∂x_j(B)` and `f_j(B)` without symbolic degree explosion. -/
def evalLieDerivIntervalGo (box : Nat → IntervalQ) (p : PolyQ) (j : Nat) :
    List PolyQ → IntervalQ
  | [] => pointInterval ExactRat.zero
  | fj :: rest =>
    addInterval
      (mulInterval (evalPolyInterval box (derivPolyQ j p)) (evalPolyInterval box fj))
      (evalLieDerivIntervalGo box p (j + 1) rest)

def evalLieDerivInterval (rhs : List PolyQ) (box : Nat → IntervalQ) (p : PolyQ) : IntervalQ :=
  evalLieDerivIntervalGo box p 0 rhs

private theorem evalLieDerivIntervalGo_sound (rhs : List PolyQ) (box : Nat → IntervalQ)
    (ξ : Nat → ExactRat) (hξ : ∀ v, (box v).contains (ξ v)) (p : PolyQ)
    (j : Nat) (rem : List PolyQ) :
    (evalLieDerivIntervalGo box p j rem).contains (evalLieDerivQGo rhs ξ p j rem) := by
  induction rem generalizing j with
  | nil => exact pointInterval_contains ExactRat.zero
  | cons fj rest ih =>
    exact addInterval_contains
      (mulInterval_contains
        (evalPolyInterval_sound box ξ hξ (derivPolyQ j p))
        (evalPolyInterval_sound box ξ hξ fj))
      (ih (j + 1))

theorem evalLieDerivInterval_sound (rhs : List PolyQ) (box : Nat → IntervalQ)
    (ξ : Nat → ExactRat) (hξ : ∀ v, (box v).contains (ξ v)) (p : PolyQ) :
    (evalLieDerivInterval rhs box p).contains (evalLieDerivQ rhs ξ p) :=
  evalLieDerivIntervalGo_sound rhs box ξ hξ p 0 rhs

private theorem nonneg_h2half {h : ExactRat} (hh : ExactRat.zero ≤ h) :
    ExactRat.zero ≤ ExactRat.mul (ExactRat.mul h h) ExactRat.half :=
  ExactRat.zero_le_mul (ExactRat.zero_le_mul hh hh) (by decide)

/-- Kernel checker for one **Order-2 Taylor-Picard** coupled nonlinear step:
    1. `Y₀[i] + [0, h] · F_i(Y₀) + [0, h²/2] · L_f F_i(B) ⊆ B[i]`  (a-priori invariance)
    2. `Y₀[i] + h · F_i(Y₀) + (h²/2) · L_f F_i(B) ⊆ Y₁[i]`         (tight Order-2 endpoint) -/
def isCoupledStep2Cert (rhs : List PolyQ) (st : CoupledPicardStep) : Bool :=
  let h2half := ExactRat.mul (ExactRat.mul st.h st.h) ExactRat.half
  let hh2 : ExactRat.zero ≤ h2half := nonneg_h2half st.hh
  (rhs.length == st.yStart.length) &&
  (rhs.length == st.aprioriBox.length) &&
  (rhs.length == st.yEnd.length) &&
  (rhs.all (polyVarsBounded rhs.length)) &&
  (List.range rhs.length).all fun i =>
    let fi    := rhs.getD i []
    let fY0   := evalPolyInterval (boxAt st.yStart) fi
    let lBox  := evalLieDerivInterval rhs (boxAt st.aprioriBox) fi
    let y0i   := boxAt st.yStart i
    let bi    := boxAt st.aprioriBox i
    let y1i   := boxAt st.yEnd i
    let hull2 := addInterval (addInterval y0i (stepHull st.h st.hh fY0)) (stepHull h2half hh2 lBox)
    let end2  := addInterval (addInterval y0i (mulInterval (pointInterval st.h) fY0))
                             (mulInterval (pointInterval h2half) lBox)
    decide (IntervalQ.subset hull2 bi) && decide (IntervalQ.subset end2 y1i)

/-- Soundness Theorem for an Order-2 Taylor-Picard Step:
    For every coordinate `i < d`, every `y0 ∈ st.yStart`, every intermediate `ξ ∈ st.aprioriBox`,
    and every `s ∈ [0, h]`, the exact 2nd-order Taylor-Lagrange remainder point lies in
    `st.aprioriBox[i]` across `[0, h]` and in `st.yEnd[i]` at `t₀ + h`. -/
theorem coupledStep2_sound
    (rhs : List PolyQ) (st : CoupledPicardStep)
    (hCert : isCoupledStep2Cert rhs st = true)
    (i : Nat) (hi : i < rhs.length)
    (s : ExactRat) (y0 ξ : Nat → ExactRat)
    (hy0 : ∀ v, (boxAt st.yStart v).contains (y0 v))
    (hξ  : ∀ v, (boxAt st.aprioriBox v).contains (ξ v))
    (hs0 : ExactRat.zero ≤ s) (hsh : s ≤ st.h) :
    let fi := rhs.getD i []
    let s2half := ExactRat.mul (ExactRat.mul s s) ExactRat.half
    let h2half := ExactRat.mul (ExactRat.mul st.h st.h) ExactRat.half
    (boxAt st.aprioriBox i).contains
      ((y0 i + ExactRat.mul s (evalPolyQ y0 fi)) + ExactRat.mul s2half (evalLieDerivQ rhs ξ fi)) ∧
    (boxAt st.yEnd i).contains
      ((y0 i + ExactRat.mul st.h (evalPolyQ y0 fi)) + ExactRat.mul h2half (evalLieDerivQ rhs ξ fi)) := by
  unfold isCoupledStep2Cert at hCert
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hCert
  have hAll := hCert.2
  rw [List.all_eq_true] at hAll
  have hCoord := hAll i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true] at hCoord
  have hHullSub := of_decide_eq_true hCoord.1
  have hEndSub := of_decide_eq_true hCoord.2
  have hfY0 := evalPolyInterval_sound (boxAt st.yStart) y0 hy0 (rhs.getD i [])
  have hlB := evalLieDerivInterval_sound rhs (boxAt st.aprioriBox) ξ hξ (rhs.getD i [])
  have hs2_nonneg : ExactRat.zero ≤ ExactRat.mul (ExactRat.mul s s) ExactRat.half :=
    nonneg_h2half hs0
  have hs2_le_h2 : ExactRat.mul s s ≤ ExactRat.mul st.h st.h :=
    ExactRat.le_trans
      (ExactRat.mul_le_mul_of_nonneg_left hs0 hsh)
      (ExactRat.mul_le_mul_of_nonneg_right hsh st.hh)
  have hs2h_le : ExactRat.mul (ExactRat.mul s s) ExactRat.half ≤
                 ExactRat.mul (ExactRat.mul st.h st.h) ExactRat.half :=
    ExactRat.mul_le_mul_of_nonneg_right hs2_le_h2 (by decide)
  constructor
  · have h1 := addInterval_contains (hy0 i) (stepHull_contains st.hh hs0 hsh hfY0)
    have h2 := stepHull_contains (nonneg_h2half st.hh) hs2_nonneg hs2h_le hlB
    exact IntervalQ.subset_contains hHullSub (addInterval_contains h1 h2)
  · have h1 := addInterval_contains (hy0 i) (mulInterval_contains (pointInterval_contains st.h) hfY0)
    have h2 := mulInterval_contains
      (pointInterval_contains (ExactRat.mul (ExactRat.mul st.h st.h) ExactRat.half)) hlB
    exact IntervalQ.subset_contains hEndSub (addInterval_contains h1 h2)

/-- Multi-step Order-2 Taylor-Picard trajectory checker (non-empty) with exact junction inclusion. -/
def isCoupledTrajectory2Cert (rhs : List PolyQ) : List CoupledPicardStep → Bool
  | [] => false
  | [s] => isCoupledStep2Cert rhs s
  | s1 :: s2 :: rest =>
    isCoupledStep2Cert rhs s1 &&
    (s1.yEnd.length == s2.yStart.length) &&
    ((List.range s1.yEnd.length).all fun i =>
      decide (IntervalQ.subset (boxAt s1.yEnd i) (boxAt s2.yStart i))) &&
    isCoupledTrajectory2Cert rhs (s2 :: rest)

theorem coupledTrajectory2_all_steps_sound
    (rhs : List PolyQ) (steps : List CoupledPicardStep)
    (hCert : isCoupledTrajectory2Cert rhs steps = true) :
    ∀ s ∈ steps, isCoupledStep2Cert rhs s = true := by
  induction steps with
  | nil => intro _ h; cases h
  | cons s1 rest ih =>
    cases rest with
    | nil =>
      intro s hs
      simp only [List.mem_singleton] at hs
      subst hs
      exact hCert
    | cons s2 tail =>
      unfold isCoupledTrajectory2Cert at hCert
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hCert
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hTail
      · exact hCert.1.1.1
      · exact ih hCert.2 s hTail

theorem coupledTrajectory2_junction_sound
    (rhs : List PolyQ) (s1 s2 : CoupledPicardStep) (tail : List CoupledPicardStep)
    (hCert : isCoupledTrajectory2Cert rhs (s1 :: s2 :: tail) = true)
    (i : Nat) (hi : i < s1.yEnd.length) :
    IntervalQ.subset (boxAt s1.yEnd i) (boxAt s2.yStart i) := by
  unfold isCoupledTrajectory2Cert at hCert
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hCert
  have hAll := hCert.1.2
  rw [List.all_eq_true] at hAll
  exact of_decide_eq_true (hAll i (List.mem_range.mpr hi))

/-- Compositional step-by-step constructor for Order-2 trajectories (scales to 100+ steps under default heartbeats). -/
theorem isCoupledTrajectory2Cert_cons_of_parts (rhs : List PolyQ)
    (s1 s2 : CoupledPicardStep) (rest : List CoupledPicardStep)
    (h1 : isCoupledStep2Cert rhs s1 = true)
    (hJunc : ((s1.yEnd.length == s2.yStart.length) &&
      (List.range s1.yEnd.length).all fun i =>
        decide (IntervalQ.subset (boxAt s1.yEnd i) (boxAt s2.yStart i))) = true)
    (hRest : isCoupledTrajectory2Cert rhs (s2 :: rest) = true) :
    isCoupledTrajectory2Cert rhs (s1 :: s2 :: rest) = true := by
  unfold isCoupledTrajectory2Cert
  rw [Bool.and_eq_true] at hJunc
  simp [h1, hJunc.1, hJunc.2, hRest]

/-! ## Exact Interval Subtraction, Division (Rational Vector Fields) & Transcendental Taylor-Lagrange -/

def subInterval (A B : IntervalQ) : IntervalQ :=
  ⟨A.lo - B.hi, A.hi - B.lo, ExactRat.sub_le_sub A.valid B.valid⟩

theorem subInterval_contains {A B : IntervalQ} {x y : ExactRat}
    (hA : A.contains x) (hB : B.contains y) :
    (subInterval A B).contains (x - y) :=
  ⟨ExactRat.sub_le_sub hA.1 hB.2, ExactRat.sub_le_sub hA.2 hB.1⟩

/-- Exact interval reciprocal: succeeds iff `0 ∉ B` (`0 < B.lo ∨ B.hi < 0`). -/
def invInterval (B : IntervalQ) : Option IntervalQ :=
  if hPos : ExactRat.zero < B.lo then
    let hHi : ExactRat.zero < B.hi := ExactRat.lt_of_lt_of_le hPos B.valid
    some ⟨ExactRat.invPos B.hi hHi, ExactRat.invPos B.lo hPos,
          ExactRat.invPos_antitone hPos hHi B.valid⟩
  else if hNeg : B.hi < ExactRat.zero then
    let hLo : B.lo < ExactRat.zero := ExactRat.lt_of_le_of_lt B.valid hNeg
    some ⟨ExactRat.invNeg B.hi hNeg, ExactRat.invNeg B.lo hLo,
          ExactRat.invNeg_antitone hLo hNeg B.valid⟩
  else
    none

def divInterval (A B : IntervalQ) : Option IntervalQ :=
  (invInterval B).map (mulInterval A)

theorem invInterval_pos_sound {B : IntervalQ} {y : ExactRat}
    (hPos : ExactRat.zero < B.lo) (hy : B.contains y) :
    ∃ I, invInterval B = some I ∧
      I.contains (ExactRat.invPos y (ExactRat.lt_of_lt_of_le hPos hy.1)) := by
  have hHi : ExactRat.zero < B.hi := ExactRat.lt_of_lt_of_le hPos B.valid
  have hyPos : ExactRat.zero < y := ExactRat.lt_of_lt_of_le hPos hy.1
  refine ⟨⟨ExactRat.invPos B.hi hHi, ExactRat.invPos B.lo hPos,
           ExactRat.invPos_antitone hPos hHi B.valid⟩, ?_, ?_⟩
  · unfold invInterval; simp [hPos]
  · exact ⟨ExactRat.invPos_antitone hyPos hHi hy.2, ExactRat.invPos_antitone hPos hyPos hy.1⟩

theorem invInterval_neg_sound {B : IntervalQ} {y : ExactRat}
    (hNeg : B.hi < ExactRat.zero) (hy : B.contains y) :
    ∃ I, invInterval B = some I ∧
      I.contains (ExactRat.invNeg y (ExactRat.lt_of_le_of_lt hy.2 hNeg)) := by
  have hNotPos : ¬ (ExactRat.zero < B.lo) := fun hPos =>
    ExactRat.not_le_of_lt (ExactRat.lt_of_lt_of_le hPos B.valid) (ExactRat.le_of_lt hNeg)
  have hLo : B.lo < ExactRat.zero := ExactRat.lt_of_le_of_lt B.valid hNeg
  have hyNeg : y < ExactRat.zero := ExactRat.lt_of_le_of_lt hy.2 hNeg
  refine ⟨⟨ExactRat.invNeg B.hi hNeg, ExactRat.invNeg B.lo hLo,
           ExactRat.invNeg_antitone hLo hNeg B.valid⟩, ?_, ?_⟩
  · unfold invInterval; simp [hNotPos, hNeg]
  · exact ⟨ExactRat.invNeg_antitone hyNeg hNeg hy.2, ExactRat.invNeg_antitone hLo hyNeg hy.1⟩

/-- Rational vector field component `P(x) / Q(x)` (e.g. Michaelis-Menten & Hill kinetics). -/
abbrev RatFieldQ := PolyQ × PolyQ

def evalRatFieldInterval (box : Nat → IntervalQ) (rf : RatFieldQ) : Option IntervalQ :=
  divInterval (evalPolyInterval box rf.1) (evalPolyInterval box rf.2)

/-- Coupled Picard step checker for rational vector fields `dy_i/dt = P_i(y) / Q_i(y)`. -/
def isCoupledRatStepCert (rhs : List RatFieldQ) (st : CoupledPicardStep) : Bool :=
  (rhs.length == st.yStart.length) &&
  (rhs.length == st.aprioriBox.length) &&
  (rhs.length == st.yEnd.length) &&
  (rhs.all fun rf => polyVarsBounded rhs.length rf.1 && polyVarsBounded rhs.length rf.2) &&
  (List.range rhs.length).all fun i =>
    match evalRatFieldInterval (boxAt st.aprioriBox) (rhs.getD i ([], [([], ExactRat.one)])) with
    | none => false
    | some fBox =>
      let y0i  := boxAt st.yStart i
      let bi   := boxAt st.aprioriBox i
      let y1i  := boxAt st.yEnd i
      let hull := addInterval y0i (stepHull st.h st.hh fBox)
      let endB := addInterval y0i (mulInterval (pointInterval st.h) fBox)
      decide (IntervalQ.subset hull bi) && decide (IntervalQ.subset endB y1i)

/-- Coupled Picard step soundness for rational vector fields `P_i(y) / Q_i(y)`:
    if `isCoupledRatStepCert rhs st = true`, then for every coordinate `i < d` and every
    intermediate state `ξ ∈ st.aprioriBox`, the exact denominator `Q_i(ξ)` is strictly nonzero
    (`0 < Q_i(ξ)` or `Q_i(ξ) < 0`) and the exact rational quotient `P_i(ξ) / Q_i(ξ)` lies in
    both `st.aprioriBox[i]` across `[0, h]` and `st.yEnd[i]` at `t₀ + h`. -/
theorem coupledRatStep_sound
    (rhs : List RatFieldQ) (st : CoupledPicardStep)
    (hCert : isCoupledRatStepCert rhs st = true)
    (i : Nat) (hi : i < rhs.length)
    (y0i s : ExactRat) (ξ : Nat → ExactRat)
    (hy0 : (boxAt st.yStart i).contains y0i)
    (hξ  : ∀ v, (boxAt st.aprioriBox v).contains (ξ v))
    (hs0 : ExactRat.zero ≤ s) (hsh : s ≤ st.h) :
    let rf := rhs.getD i ([], [([], ExactRat.one)])
    let numVal := evalPolyQ ξ rf.1
    let denVal := evalPolyQ ξ rf.2
    (∃ (hPos : ExactRat.zero < denVal),
      let d := ExactRat.mul numVal (ExactRat.invPos denVal hPos)
      (boxAt st.aprioriBox i).contains (y0i + ExactRat.mul s d) ∧
      (boxAt st.yEnd i).contains (y0i + ExactRat.mul st.h d)) ∨
    (∃ (hNeg : denVal < ExactRat.zero),
      let d := ExactRat.mul numVal (ExactRat.invNeg denVal hNeg)
      (boxAt st.aprioriBox i).contains (y0i + ExactRat.mul s d) ∧
      (boxAt st.yEnd i).contains (y0i + ExactRat.mul st.h d)) := by
  unfold isCoupledRatStepCert at hCert
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hCert
  have hAll := hCert.2
  rw [List.all_eq_true] at hAll
  have hCoord := hAll i (List.mem_range.mpr hi)
  let rf := rhs.getD i ([], [([], ExactRat.one)])
  let pBox := evalPolyInterval (boxAt st.aprioriBox) rf.1
  let qBox := evalPolyInterval (boxAt st.aprioriBox) rf.2
  have hpSound : pBox.contains (evalPolyQ ξ rf.1) :=
    evalPolyInterval_sound (boxAt st.aprioriBox) ξ hξ rf.1
  have hqSound : qBox.contains (evalPolyQ ξ rf.2) :=
    evalPolyInterval_sound (boxAt st.aprioriBox) ξ hξ rf.2
  cases hEv : evalRatFieldInterval (boxAt st.aprioriBox) rf with
  | none =>
    change (match evalRatFieldInterval (boxAt st.aprioriBox) rf with
      | none => false
      | some fBox => _) = true at hCoord
    rw [hEv] at hCoord
    cases hCoord
  | some fBox =>
    change (match evalRatFieldInterval (boxAt st.aprioriBox) rf with
      | none => false
      | some fBox => _) = true at hCoord
    rw [hEv] at hCoord
    dsimp only at hCoord
    rw [Bool.and_eq_true] at hCoord
    have hHullSub := of_decide_eq_true hCoord.1
    have hEndSub := of_decide_eq_true hCoord.2
    unfold evalRatFieldInterval divInterval at hEv
    cases hInv : invInterval qBox with
    | none =>
      change (invInterval qBox).map (mulInterval pBox) = some fBox at hEv
      rw [hInv] at hEv; cases hEv
    | some invB =>
      change (invInterval qBox).map (mulInterval pBox) = some fBox at hEv
      rw [hInv] at hEv
      dsimp only [Option.map] at hEv
      injection hEv with hEv
      subst hEv
      by_cases hQPos : ExactRat.zero < qBox.lo
      · rcases invInterval_pos_sound hQPos hqSound with ⟨I, hIeq, hIcont⟩
        rw [hInv] at hIeq
        injection hIeq with hEqI
        subst hEqI
        left
        refine ⟨ExactRat.lt_of_lt_of_le hQPos hqSound.1, ?_, ?_⟩
        · have hd := mulInterval_contains hpSound hIcont
          exact IntervalQ.subset_contains hHullSub (addInterval_contains hy0 (stepHull_contains st.hh hs0 hsh hd))
        · have hd := mulInterval_contains hpSound hIcont
          exact IntervalQ.subset_contains hEndSub
            (addInterval_contains hy0 (mulInterval_contains (pointInterval_contains st.h) hd))
      · by_cases hQNeg : qBox.hi < ExactRat.zero
        · rcases invInterval_neg_sound hQNeg hqSound with ⟨I, hIeq, hIcont⟩
          rw [hInv] at hIeq
          injection hIeq with hEqI
          subst hEqI
          right
          refine ⟨ExactRat.lt_of_le_of_lt hqSound.2 hQNeg, ?_, ?_⟩
          · have hd := mulInterval_contains hpSound hIcont
            exact IntervalQ.subset_contains hHullSub (addInterval_contains hy0 (stepHull_contains st.hh hs0 hsh hd))
          · have hd := mulInterval_contains hpSound hIcont
            exact IntervalQ.subset_contains hEndSub
              (addInterval_contains hy0 (mulInterval_contains (pointInterval_contains st.h) hd))
        · unfold invInterval at hInv
          simp [hQPos, hQNeg] at hInv

/-- Expand an interval symmetrically by a nonnegative exact rational remainder `r ≥ 0`. -/
def expandInterval (I : IntervalQ) (r : ExactRat) (hr : ExactRat.zero ≤ r) : IntervalQ :=
  ⟨I.lo - r, I.hi + r, by
    have h1 : I.lo - r ≤ I.lo := by
      have hSub := ExactRat.sub_le_sub (ExactRat.le_refl I.lo) hr
      have hZero : ExactRat.eq (I.lo - ExactRat.zero) I.lo := by
        change (I.lo.num * 1 - 0 * I.lo.den) * I.lo.den = I.lo.num * ((I.lo.den * 1 : Nat) : Int)
        simp
      exact ExactRat.le_of_eq_right hSub hZero
    have h2 : I.hi ≤ I.hi + r := by
      have hAdd := ExactRat.add_le_add (ExactRat.le_refl I.hi) hr
      have hZero : ExactRat.eq (I.hi + ExactRat.zero) I.hi := by
        change (I.hi.num * 1 + 0 * I.hi.den) * I.hi.den = I.hi.num * ((I.hi.den * 1 : Nat) : Int)
        simp
      exact ExactRat.le_of_eq_left hZero hAdd
    exact ExactRat.le_trans (ExactRat.le_trans h1 I.valid) h2⟩

/-- Fundamental Remainder Inclusion Theorem: if `I` contains Taylor value `t` and `|f - t| ≤ r`,
    then `expandInterval I r` rigorously contains `f`. -/
theorem expandInterval_contains {I : IntervalQ} {r t f : ExactRat}
    (hr : ExactRat.zero ≤ r) (ht : I.contains t) (hRem : ExactRat.distLe f t r) :
    (expandInterval I r hr).contains f := by
  constructor
  · have htf : t - r ≤ f := ExactRat.sub_le_of_le_add (ExactRat.le_add_of_sub_le hRem.2)
    exact ExactRat.le_trans (ExactRat.sub_le_sub ht.1 (ExactRat.le_refl r)) htf
  · have hft : f ≤ t + r := ExactRat.le_add_of_sub_le hRem.1
    exact ExactRat.le_trans hft (ExactRat.add_le_add ht.2 (ExactRat.le_refl r))

/-- Clamp an interval to `[-1, 1]` when enclosing functions satisfying `-1 ≤ f(x) ≤ 1` (`sin`, `cos`). -/
def clampUnitInterval (I : IntervalQ) : IntervalQ :=
  let neg1 := ExactRat.ofInt (-1)
  let pos1 := ExactRat.one
  let lo := ExactRat.min pos1 (ExactRat.max neg1 I.lo)
  let hi := ExactRat.max neg1 (ExactRat.min pos1 I.hi)
  ⟨lo, hi, by
    change ExactRat.min pos1 (ExactRat.max neg1 I.lo) ≤ ExactRat.max neg1 (ExactRat.min pos1 I.hi)
    rcases ExactRat.le_total I.lo pos1 with hLo1 | h1Lo
    · rcases ExactRat.le_total neg1 I.hi with hNegHi | hHiNeg
      · -- Both `I.lo ≤ 1` and `-1 ≤ I.hi`, so `max(-1, I.lo) ≤ min(1, I.hi)`
        have hStep : ExactRat.max neg1 I.lo ≤ ExactRat.min pos1 I.hi := by
          unfold ExactRat.max ExactRat.min
          split
          · split
            · exact hLo1
            · exact I.valid
          · split
            · decide
            · exact hNegHi
        exact ExactRat.le_trans (ExactRat.min_le_right _ _)
          (ExactRat.le_trans hStep (ExactRat.right_le_max _ _))
      · -- `I.hi ≤ -1`, so `I.lo ≤ -1`, hence `max(-1, I.lo) = -1 ≤ max(-1, ...)`
        have hLoNeg : I.lo ≤ neg1 := ExactRat.le_trans I.valid hHiNeg
        have hMax : ExactRat.max neg1 I.lo ≤ neg1 := by
          unfold ExactRat.max
          split
          · exact hLoNeg
          · exact ExactRat.le_refl neg1
        exact ExactRat.le_trans (ExactRat.min_le_right _ _)
          (ExactRat.le_trans hMax (ExactRat.left_le_max _ _))
    · -- `1 ≤ I.lo`, so `1 ≤ I.hi`, hence `min(1, I.hi) = 1 ≥ min(1, ...)`
      have h1Hi : pos1 ≤ I.hi := ExactRat.le_trans h1Lo I.valid
      have hMin : pos1 ≤ ExactRat.min pos1 I.hi := by
        unfold ExactRat.min
        simp [h1Hi, ExactRat.le_refl]
      exact ExactRat.le_trans (ExactRat.min_le_left _ _)
        (ExactRat.le_trans hMin (ExactRat.right_le_max _ _))⟩

/-- Soundness of `clampUnitInterval`: if `I.contains y` and `-1 ≤ y ≤ 1`, then `(clampUnitInterval I).contains y`. -/
theorem clampUnitInterval_contains {I : IntervalQ} {y : ExactRat}
    (hI : I.contains y) (hLo : ExactRat.ofInt (-1) ≤ y) (hHi : y ≤ ExactRat.one) :
    (clampUnitInterval I).contains y := by
  constructor
  · change ExactRat.min ExactRat.one (ExactRat.max (ExactRat.ofInt (-1)) I.lo) ≤ y
    have hm : ExactRat.max (ExactRat.ofInt (-1)) I.lo ≤ y := by
      unfold ExactRat.max
      split
      · exact hI.1
      · exact hLo
    exact ExactRat.le_trans (ExactRat.min_le_right _ _) hm
  · change y ≤ ExactRat.max (ExactRat.ofInt (-1)) (ExactRat.min ExactRat.one I.hi)
    have hm : y ≤ ExactRat.min ExactRat.one I.hi := by
      unfold ExactRat.min
      split
      · exact hHi
      · exact hI.2
    exact ExactRat.le_trans hm (ExactRat.right_le_max _ _)

/-- Maximum absolute value over a closed interval: `max(|I.lo|, |I.hi|) ≥ 0`. -/
def absMaxInterval (I : IntervalQ) : ExactRat :=
  ExactRat.max (ExactRat.abs I.lo) (ExactRat.abs I.hi)

theorem zero_le_absMaxInterval (I : IntervalQ) : ExactRat.zero ≤ absMaxInterval I :=
  ExactRat.le_trans (ExactRat.zero_le_abs I.lo) (ExactRat.left_le_max _ _)

private theorem zero_le_powRat {x : ExactRat} (hx : ExactRat.zero ≤ x) :
    ∀ k : Nat, ExactRat.zero ≤ powRat x k
  | 0 => by simp only [powRat]; decide
  | k + 1 => ExactRat.zero_le_mul hx (zero_le_powRat hx k)

/-- Exact scaling of an interval by a nonnegative constant `c ≥ 0` (zero branching in kernel WHNF). -/
def scaleIntervalPos (c : ExactRat) (hc : ExactRat.zero ≤ c) (A : IntervalQ) : IntervalQ :=
  ⟨ExactRat.mul c A.lo, ExactRat.mul c A.hi, ExactRat.mul_le_mul_of_nonneg_left hc A.valid⟩

/-- Exact scaling of an interval by a nonpositive constant `c ≤ 0` (zero branching in kernel WHNF). -/
def scaleIntervalNeg (c : ExactRat) (hc : c ≤ ExactRat.zero) (A : IntervalQ) : IntervalQ :=
  ⟨ExactRat.mul c A.hi, ExactRat.mul c A.lo, ExactRat.mul_le_mul_of_nonpos_left hc A.valid⟩

/-- Degree-7 Taylor polynomial for `sin(x)` in depth-3 Estrin form
    `x · ((1 - x²/6) + x⁴ · (1/120 - x²/5040))` with Lagrange remainder `|x|⁹ / 362880`. -/
def sinTaylor7 (I : IntervalQ) : IntervalQ :=
  let u := mulInterval I I
  let u2 := mulInterval u u
  let loPart := addInterval (pointInterval ExactRat.one) (scaleIntervalNeg ⟨-1, 6, by decide⟩ (by decide) u)
  let hiPart := addInterval (pointInterval ⟨1, 120, by decide⟩) (scaleIntervalNeg ⟨-1, 5040, by decide⟩ (by decide) u)
  let polyIv := mulInterval I (addInterval loPart (mulInterval u2 hiPart))
  let m := absMaxInterval I
  let rem := ExactRat.mul (powRat m 9) ⟨1, 362880, by decide⟩
  let hRem : ExactRat.zero ≤ rem :=
    ExactRat.zero_le_mul (zero_le_powRat (zero_le_absMaxInterval I) 9) (by decide)
  clampUnitInterval (expandInterval polyIv rem hRem)

/-- Degree-8 Taylor polynomial for `cos(x)` in depth-3 Estrin form
    `(1 - x²/2) + x⁴ · (1/24 - x²/720 + x⁴/40320)` with Lagrange remainder `|x|¹⁰ / 3628800`. -/
def cosTaylor8 (I : IntervalQ) : IntervalQ :=
  let u := mulInterval I I
  let u2 := mulInterval u u
  let loPart := addInterval (pointInterval ExactRat.one) (scaleIntervalNeg ⟨-1, 2, by decide⟩ (by decide) u)
  let hiPart := addInterval
    (addInterval (pointInterval ⟨1, 24, by decide⟩) (scaleIntervalNeg ⟨-1, 720, by decide⟩ (by decide) u))
    (scaleIntervalPos ⟨1, 40320, by decide⟩ (by decide) u2)
  let polyIv := addInterval loPart (mulInterval u2 hiPart)
  let m := absMaxInterval I
  let rem := ExactRat.mul (powRat m 10) ⟨1, 3628800, by decide⟩
  let hRem : ExactRat.zero ≤ rem :=
    ExactRat.zero_le_mul (zero_le_powRat (zero_le_absMaxInterval I) 10) (by decide)
  clampUnitInterval (expandInterval polyIv rem hRem)

/-- Maximum certified integer ceiling exponent for `expUpperBound` (matches Rust `MAX_EXP_K = 64` bit-for-bit). -/
def maxExpUpperBoundK : Nat := 64

/-- Integer ceiling upper bound `3^k ≥ e^{I.hi}` for nonnegative `I.hi`, or `1` when `I.hi ≤ 0`.
    Returns `none` when `k > 64` so neither Lean nor Rust can ever silently under-enclose `exp(x)`. -/
def expUpperBoundOpt (hi : ExactRat) : Option ExactRat :=
  if hi ≤ ExactRat.zero then some ExactRat.one
  else
    let k : Nat := (hi.num.toNat / hi.den) + 1
    if k ≤ maxExpUpperBoundK then some (powRat (ExactRat.ofInt 3) k)
    else none

theorem zero_le_expUpperBoundOpt {hi u : ExactRat} (h : expUpperBoundOpt hi = some u) :
    ExactRat.zero ≤ u := by
  unfold expUpperBoundOpt at h
  by_cases hle : hi ≤ ExactRat.zero
  · simp [hle] at h
    subst h; decide
  · simp only [hle, ↓reduceIte] at h
    by_cases hk : (hi.num.toNat / hi.den) + 1 ≤ maxExpUpperBoundK
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact zero_le_powRat (by decide) _
    · simp [hk] at h

/-- Degree-6 Taylor polynomial for `exp(x)` in depth-3 Estrin form
    `(1 + x + x²/2) + x³ · (1/6 + x/24 + x²/120 + x³/720)`
    with Lagrange remainder `expUpperBoundOpt(I.hi) · |x|⁷ / 5040`.
    Returns `none` if `I.hi` exceeds the certified domain `k ≤ 64`. -/
def expTaylor6 (I : IntervalQ) : Option IntervalQ :=
  match hU : expUpperBoundOpt I.hi with
  | none => none
  | some uB =>
    let u := mulInterval I I
    let u3 := mulInterval I u
    let loPart := addInterval (addInterval (pointInterval ExactRat.one) I)
      (scaleIntervalPos ⟨1, 2, by decide⟩ (by decide) u)
    let hiPart := addInterval
      (addInterval (pointInterval ⟨1, 6, by decide⟩) (scaleIntervalPos ⟨1, 24, by decide⟩ (by decide) I))
      (addInterval (scaleIntervalPos ⟨1, 120, by decide⟩ (by decide) u)
        (scaleIntervalPos ⟨1, 720, by decide⟩ (by decide) u3))
    let polyIv := addInterval loPart (mulInterval u3 hiPart)
    let m := absMaxInterval I
    let rem := ExactRat.mul uB (ExactRat.mul (powRat m 7) ⟨1, 5040, by decide⟩)
    let hRem : ExactRat.zero ≤ rem :=
      ExactRat.zero_le_mul (zero_le_expUpperBoundOpt hU)
        (ExactRat.zero_le_mul (zero_le_powRat (zero_le_absMaxInterval I) 7) (by decide))
    some (expandInterval polyIv rem hRem)

/-- General nonlinear vector-field expression AST supporting polynomials, rational functions,
    and transcendental `sin`, `cos`, `exp` (Kuramoto, nonlinear pendulum, Hodgkin-Huxley, Hill kinetics). -/
inductive ExprQ where
  | const (q : ExactRat)
  | var (v : Nat)
  | add (a b : ExprQ)
  | sub (a b : ExprQ)
  | mul (a b : ExprQ)
  | pow (a : ExprQ) (n : Nat)
  | div (a b : ExprQ)
  | sin (a : ExprQ)
  | cos (a : ExprQ)
  | exp (a : ExprQ)
  deriving Repr

/-- Exact interval evaluator for general nonlinear `ExprQ` (returns `none` on possible division by zero). -/
def evalExprInterval (box : Nat → IntervalQ) : ExprQ → Option IntervalQ
  | .const q  => some (pointInterval q)
  | .var v    => some (box v)
  | .add a b  =>
    match evalExprInterval box a, evalExprInterval box b with
    | some ia, some ib => some (addInterval ia ib)
    | _, _ => none
  | .sub a b  =>
    match evalExprInterval box a, evalExprInterval box b with
    | some ia, some ib => some (subInterval ia ib)
    | _, _ => none
  | .mul a b  =>
    match evalExprInterval box a, evalExprInterval box b with
    | some ia, some ib => some (mulInterval ia ib)
    | _, _ => none
  | .pow a n  =>
    match evalExprInterval box a with
    | some ia => some (powInterval ia n)
    | none => none
  | .div a b  =>
    match evalExprInterval box a, evalExprInterval box b with
    | some ia, some ib => divInterval ia ib
    | _, _ => none
  | .sin a    =>
    match evalExprInterval box a with
    | some ia => some (sinTaylor7 ia)
    | none => none
  | .cos a    =>
    match evalExprInterval box a with
    | some ia => some (cosTaylor8 ia)
    | none => none
  | .exp a    =>
    match evalExprInterval box a with
    | some ia => expTaylor6 ia
    | none => none

/-- Exact variable-index bounds check: ensures every variable index in `e` satisfies `v < d`
    (prevents silent zero-substitution on out-of-bounds variable indices). -/
def exprVarsBounded (d : Nat) : ExprQ → Bool
  | .const _ => true
  | .var v => v < d
  | .add a b | .sub a b | .mul a b | .div a b => exprVarsBounded d a && exprVarsBounded d b
  | .pow a _ | .sin a | .cos a | .exp a => exprVarsBounded d a

/-- Universe-polymorphic ordered-field & transcendental real-analysis backend `RealEvalBackend R`.
    Parameterized over an arbitrary continuum carrier `R : Type u` (e.g. `ℝ` in `lean-bridge`) so
    transcendental values `sin(x), cos(x), exp(x) : R` are NOT constrained to `ExactRat` (resolving
    the Lindemann-Weierstrass obstruction for real `sin`/`cos`/`exp`). -/
structure RealEvalBackend (R : Type u) where
  embedQ   : ExactRat → R
  le       : R → R → Prop
  add      : R → R → R
  sub      : R → R → R
  mul      : R → R → R
  inv      : R → R
  sinFn    : R → R
  cosFn    : R → R
  expFn    : R → R
  le_refl  : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  embedQ_mono : ∀ {a b : ExactRat}, a ≤ b → le (embedQ a) (embedQ b)
  add_bounds : ∀ {A B : IntervalQ} {x y : R},
    le (embedQ A.lo) x → le x (embedQ A.hi) →
    le (embedQ B.lo) y → le y (embedQ B.hi) →
    le (embedQ (addInterval A B).lo) (add x y) ∧ le (add x y) (embedQ (addInterval A B).hi)
  sub_bounds : ∀ {A B : IntervalQ} {x y : R},
    le (embedQ A.lo) x → le x (embedQ A.hi) →
    le (embedQ B.lo) y → le y (embedQ B.hi) →
    le (embedQ (subInterval A B).lo) (sub x y) ∧ le (sub x y) (embedQ (subInterval A B).hi)
  mul_bounds : ∀ {A B : IntervalQ} {x y : R},
    le (embedQ A.lo) x → le x (embedQ A.hi) →
    le (embedQ B.lo) y → le y (embedQ B.hi) →
    le (embedQ (mulInterval A B).lo) (mul x y) ∧ le (mul x y) (embedQ (mulInterval A B).hi)
  inv_pos_bounds : ∀ {B : IntervalQ} {y : R} (hPos : ExactRat.zero < B.lo),
    le (embedQ B.lo) y → le y (embedQ B.hi) →
    le (embedQ (ExactRat.invPos B.hi (ExactRat.lt_of_lt_of_le hPos B.valid))) (inv y) ∧
    le (inv y) (embedQ (ExactRat.invPos B.lo hPos))
  inv_neg_bounds : ∀ {B : IntervalQ} {y : R} (hNeg : B.hi < ExactRat.zero),
    le (embedQ B.lo) y → le y (embedQ B.hi) →
    le (embedQ (ExactRat.invNeg B.hi hNeg)) (inv y) ∧
    le (inv y) (embedQ (ExactRat.invNeg B.lo (ExactRat.lt_of_le_of_lt B.valid hNeg)))
  sin_bounds : ∀ {I : IntervalQ} {x : R},
    le (embedQ I.lo) x → le x (embedQ I.hi) →
    le (embedQ (sinTaylor7 I).lo) (sinFn x) ∧ le (sinFn x) (embedQ (sinTaylor7 I).hi)
  cos_bounds : ∀ {I : IntervalQ} {x : R},
    le (embedQ I.lo) x → le x (embedQ I.hi) →
    le (embedQ (cosTaylor8 I).lo) (cosFn x) ∧ le (cosFn x) (embedQ (cosTaylor8 I).hi)
  exp_bounds : ∀ {I J : IntervalQ} {x : R},
    le (embedQ I.lo) x → le x (embedQ I.hi) → expTaylor6 I = some J →
    le (embedQ J.lo) (expFn x) ∧ le (expFn x) (embedQ J.hi)

/-- Containment of a real-valued point `x : R` inside an exact rational `IntervalQ`. -/
def inBoxR {R : Type u} (B : RealEvalBackend R) (I : IntervalQ) (x : R) : Prop :=
  B.le (B.embedQ I.lo) x ∧ B.le x (B.embedQ I.hi)

theorem inBoxR_subset {R : Type u} (B : RealEvalBackend R)
    {I J : IntervalQ} (hSub : IntervalQ.subset I J) {x : R} (hx : inBoxR B I x) :
    inBoxR B J x :=
  ⟨B.le_trans (B.embedQ_mono hSub.1) hx.1, B.le_trans hx.2 (B.embedQ_mono hSub.2)⟩

def powRBackend {R : Type u} (B : RealEvalBackend R) (x : R) : Nat → R
  | 0 => B.embedQ ExactRat.one
  | n + 1 => B.mul x (powRBackend B x n)

theorem powInterval_inBoxR {R : Type u} (B : RealEvalBackend R)
    {A : IntervalQ} {x : R} (hA : inBoxR B A x) :
    ∀ n : Nat, inBoxR B (powInterval A n) (powRBackend B x n)
  | 0 => ⟨B.le_refl _, B.le_refl _⟩
  | n + 1 => B.mul_bounds hA.1 hA.2 (powInterval_inBoxR B hA n).1 (powInterval_inBoxR B hA n).2

/-- Exact real-valued evaluation of an `ExprQ` AST over any `RealEvalBackend R`
    (succeeds with `some v` whenever no subexpression divides by zero). -/
def evalExprR {R : Type u} (B : RealEvalBackend R) (env : Nat → R) : ExprQ → R
  | .const q => B.embedQ q
  | .var v   => env v
  | .add a b => B.add (evalExprR B env a) (evalExprR B env b)
  | .sub a b => B.sub (evalExprR B env a) (evalExprR B env b)
  | .mul a b => B.mul (evalExprR B env a) (evalExprR B env b)
  | .pow a n => powRBackend B (evalExprR B env a) n
  | .div a b => B.mul (evalExprR B env a) (B.inv (evalExprR B env b))
  | .sin a   => B.sinFn (evalExprR B env a)
  | .cos a   => B.cosFn (evalExprR B env a)
  | .exp a   => B.expFn (evalExprR B env a)

/-- Structural Soundness Theorem for `evalExprInterval` over ANY `RealEvalBackend R` (including `ℝ`):
    Whenever `evalExprInterval box e = some I` and `env ∈ box`, every denominator inside `e` is
    strictly separated from `0` and the exact value `evalExprR B env e : R` lies inside `I`. -/
theorem evalExprInterval_sound {R : Type u} (B : RealEvalBackend R)
    (box : Nat → IntervalQ) (env : Nat → R)
    (hEnv : ∀ v, inBoxR B (box v) (env v)) (e : ExprQ) :
    ∀ I, evalExprInterval box e = some I →
      inBoxR B I (evalExprR B env e) := by
  induction e with
  | const q =>
    intro I hI
    simp only [evalExprInterval, Option.some.injEq] at hI
    subst hI
    exact ⟨B.le_refl _, B.le_refl _⟩
  | var v =>
    intro I hI
    simp only [evalExprInterval, Option.some.injEq] at hI
    subst hI
    exact hEnv v
  | add a b iha ihb =>
    intro I hI
    simp only [evalExprInterval] at hI
    cases ha : evalExprInterval box a with
    | none => simp [ha] at hI
    | some ia =>
      cases hb : evalExprInterval box b with
      | none => simp [ha, hb] at hI
      | some ib =>
        simp only [ha, hb, Option.some.injEq] at hI
        subst hI
        have hca := iha ia ha
        have hcb := ihb ib hb
        exact B.add_bounds hca.1 hca.2 hcb.1 hcb.2
  | sub a b iha ihb =>
    intro I hI
    simp only [evalExprInterval] at hI
    cases ha : evalExprInterval box a with
    | none => simp [ha] at hI
    | some ia =>
      cases hb : evalExprInterval box b with
      | none => simp [ha, hb] at hI
      | some ib =>
        simp only [ha, hb, Option.some.injEq] at hI
        subst hI
        have hca := iha ia ha
        have hcb := ihb ib hb
        exact B.sub_bounds hca.1 hca.2 hcb.1 hcb.2
  | mul a b iha ihb =>
    intro I hI
    simp only [evalExprInterval] at hI
    cases ha : evalExprInterval box a with
    | none => simp [ha] at hI
    | some ia =>
      cases hb : evalExprInterval box b with
      | none => simp [ha, hb] at hI
      | some ib =>
        simp only [ha, hb, Option.some.injEq] at hI
        subst hI
        have hca := iha ia ha
        have hcb := ihb ib hb
        exact B.mul_bounds hca.1 hca.2 hcb.1 hcb.2
  | pow a n iha =>
    intro I hI
    simp only [evalExprInterval] at hI
    cases ha : evalExprInterval box a with
    | none => simp [ha] at hI
    | some ia =>
      simp only [ha, Option.some.injEq] at hI
      subst hI
      exact powInterval_inBoxR B (iha ia ha) n
  | div a b iha ihb =>
    intro I hI
    simp only [evalExprInterval] at hI
    cases ha : evalExprInterval box a with
    | none => simp [ha] at hI
    | some ia =>
      cases hb : evalExprInterval box b with
      | none => simp [ha, hb] at hI
      | some ib =>
        simp only [ha, hb] at hI
        have hca := iha ia ha
        have hcb := ihb ib hb
        unfold divInterval at hI
        cases hInv : invInterval ib with
        | none => rw [hInv] at hI; cases hI
        | some invB =>
          rw [hInv] at hI
          dsimp only [Option.map] at hI
          injection hI with hI
          subst hI
          by_cases hPos : ExactRat.zero < ib.lo
          · have hEqInv : invB = ⟨ExactRat.invPos ib.hi (ExactRat.lt_of_lt_of_le hPos ib.valid),
                ExactRat.invPos ib.lo hPos,
                ExactRat.invPos_antitone hPos (ExactRat.lt_of_lt_of_le hPos ib.valid) ib.valid⟩ := by
              unfold invInterval at hInv; simp [hPos] at hInv; exact hInv.symm
            subst hEqInv
            have hInvC := B.inv_pos_bounds hPos hcb.1 hcb.2
            exact B.mul_bounds hca.1 hca.2 hInvC.1 hInvC.2
          · by_cases hNeg : ib.hi < ExactRat.zero
            · have hEqInv : invB = ⟨ExactRat.invNeg ib.hi hNeg,
                  ExactRat.invNeg ib.lo (ExactRat.lt_of_le_of_lt ib.valid hNeg),
                  ExactRat.invNeg_antitone (ExactRat.lt_of_le_of_lt ib.valid hNeg) hNeg ib.valid⟩ := by
                unfold invInterval at hInv; simp [hPos, hNeg] at hInv; exact hInv.symm
              subst hEqInv
              have hInvC := B.inv_neg_bounds hNeg hcb.1 hcb.2
              exact B.mul_bounds hca.1 hca.2 hInvC.1 hInvC.2
            · unfold invInterval at hInv; simp [hPos, hNeg] at hInv
  | sin a iha =>
    intro I hI
    simp only [evalExprInterval] at hI
    cases ha : evalExprInterval box a with
    | none => simp [ha] at hI
    | some ia =>
      simp only [ha, Option.some.injEq] at hI
      subst hI
      have hca := iha ia ha
      exact B.sin_bounds hca.1 hca.2
  | cos a iha =>
    intro I hI
    simp only [evalExprInterval] at hI
    cases ha : evalExprInterval box a with
    | none => simp [ha] at hI
    | some ia =>
      simp only [ha, Option.some.injEq] at hI
      subst hI
      have hca := iha ia ha
      exact B.cos_bounds hca.1 hca.2
  | exp a iha =>
    intro I hI
    change (match evalExprInterval box a with | some ia => expTaylor6 ia | none => none) = some I at hI
    cases ha : evalExprInterval box a with
    | none => rw [ha] at hI; cases hI
    | some ia =>
      rw [ha] at hI
      dsimp only at hI
      have hca := iha ia ha
      exact B.exp_bounds hca.1 hca.2 hI

/-- Coupled Picard step checker for general nonlinear (`div`/`sin`/`cos`/`exp`) ODEs. -/
def isCoupledExprStepCert (rhs : List ExprQ) (st : CoupledPicardStep) : Bool :=
  (rhs.length == st.yStart.length) &&
  (rhs.length == st.aprioriBox.length) &&
  (rhs.length == st.yEnd.length) &&
  (rhs.all (exprVarsBounded rhs.length)) &&
  (List.range rhs.length).all fun i =>
    match evalExprInterval (boxAt st.aprioriBox) (rhs.getD i (.const ExactRat.zero)) with
    | none => false
    | some fBox =>
      let y0i  := boxAt st.yStart i
      let bi   := boxAt st.aprioriBox i
      let y1i  := boxAt st.yEnd i
      let hull := addInterval y0i (stepHull st.h st.hh fBox)
      let endB := addInterval y0i (mulInterval (pointInterval st.h) fBox)
      decide (IntervalQ.subset hull bi) && decide (IntervalQ.subset endB y1i)

private theorem zero_mul_le (x : ExactRat) : ExactRat.zero ≤ ExactRat.mul ExactRat.zero x := by
  change (0 : Int) * ((1 * x.den : Nat) : Int) ≤ (0 * x.num) * (1 : Nat)
  simp

private theorem mul_zero_le_zero (x : ExactRat) : ExactRat.mul ExactRat.zero x ≤ ExactRat.zero := by
  change (0 * x.num) * (1 : Nat) ≤ (0 : Int) * ((1 * x.den : Nat) : Int)
  simp

private theorem le_min4 {x a b c d : ExactRat}
    (ha : x ≤ a) (hb : x ≤ b) (hc : x ≤ c) (hd : x ≤ d) : x ≤ min4 a b c d := by
  unfold min4 ExactRat.min
  split
  · split
    · split <;> assumption
    · split <;> assumption
  · split
    · split <;> assumption
    · split <;> assumption

private theorem max4_le {a b c d x : ExactRat}
    (ha : a ≤ x) (hb : b ≤ x) (hc : c ≤ x) (hd : d ≤ x) : max4 a b c d ≤ x := by
  unfold max4 ExactRat.max
  split
  · split
    · split <;> assumption
    · split <;> assumption
  · split
    · split <;> assumption
    · split <;> assumption

theorem mulInterval_zero_h_subset_stepHull (h : ExactRat) (hh : ExactRat.zero ≤ h) (F : IntervalQ) :
    IntervalQ.subset (mulInterval ⟨ExactRat.zero, h, hh⟩ F) (stepHull h hh F) := by
  have hLoHi : ExactRat.mul h F.lo ≤ ExactRat.mul h F.hi :=
    ExactRat.mul_le_mul_of_nonneg_left hh F.valid
  constructor
  · exact le_min4
      (ExactRat.le_trans (ExactRat.min_le_left _ _) (zero_mul_le F.lo))
      (ExactRat.le_trans (ExactRat.min_le_left _ _) (zero_mul_le F.hi))
      (ExactRat.min_le_right _ _)
      (ExactRat.le_trans (ExactRat.min_le_right _ _) hLoHi)
  · exact max4_le
      (ExactRat.le_trans (mul_zero_le_zero F.lo) (ExactRat.left_le_max _ _))
      (ExactRat.le_trans (mul_zero_le_zero F.hi) (ExactRat.left_le_max _ _))
      (ExactRat.le_trans hLoHi (ExactRat.right_le_max _ _))
      (ExactRat.right_le_max _ _)

/-- Soundness Theorem for `isCoupledExprStepCert` over ANY `RealEvalBackend R` (including `ℝ`):
    For every coordinate `i < d`, every `y0i ∈ yStart[i]`, every `ξ ∈ aprioriBox`, and every
    `s ∈ [0, h]`, `y0i + s·rhs[i](ξ) ∈ aprioriBox[i]` and `y0i + h·rhs[i](ξ) ∈ yEnd[i]`. -/
theorem coupledExprStep_sound {R : Type u} (B : RealEvalBackend R)
    (rhs : List ExprQ) (st : CoupledPicardStep)
    (hCert : isCoupledExprStepCert rhs st = true)
    (i : Nat) (hi : i < rhs.length)
    (y0i s : R) (ξ : Nat → R)
    (hy0 : inBoxR B (boxAt st.yStart i) y0i)
    (hξ  : ∀ v, inBoxR B (boxAt st.aprioriBox v) (ξ v))
    (hs0 : B.le (B.embedQ ExactRat.zero) s) (hsh : B.le s (B.embedQ st.h)) :
    let d := evalExprR B ξ (rhs.getD i (.const ExactRat.zero))
    inBoxR B (boxAt st.aprioriBox i) (B.add y0i (B.mul s d)) ∧
    inBoxR B (boxAt st.yEnd i) (B.add y0i (B.mul (B.embedQ st.h) d)) := by
  unfold isCoupledExprStepCert at hCert
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hCert
  have hAll := hCert.2
  rw [List.all_eq_true] at hAll
  have hCoord := hAll i (List.mem_range.mpr hi)
  cases hEv : evalExprInterval (boxAt st.aprioriBox) (rhs.getD i (.const ExactRat.zero)) with
  | none => rw [hEv] at hCoord; cases hCoord
  | some fBox =>
    rw [hEv] at hCoord
    dsimp only at hCoord
    rw [Bool.and_eq_true] at hCoord
    have hdCont := evalExprInterval_sound B (boxAt st.aprioriBox) ξ hξ
      (rhs.getD i (.const ExactRat.zero)) fBox hEv
    constructor
    · have hMulRaw := B.mul_bounds (A := ⟨ExactRat.zero, st.h, st.hh⟩) (B := fBox) hs0 hsh hdCont.1 hdCont.2
      have hMulS := inBoxR_subset B (mulInterval_zero_h_subset_stepHull st.h st.hh fBox) hMulRaw
      exact inBoxR_subset B (of_decide_eq_true hCoord.1) (B.add_bounds hy0.1 hy0.2 hMulS.1 hMulS.2)
    · have hMulH := B.mul_bounds (A := pointInterval st.h) (B := fBox)
        (B.le_refl _) (B.le_refl _) hdCont.1 hdCont.2
      exact inBoxR_subset B (of_decide_eq_true hCoord.2) (B.add_bounds hy0.1 hy0.2 hMulH.1 hMulH.2)

/-- Multi-step trajectory checker (non-empty) for general nonlinear (`div`/`sin`/`cos`/`exp`) ODEs. -/
def isCoupledExprTrajectoryCert (rhs : List ExprQ) : List CoupledPicardStep → Bool
  | [] => false
  | [s] => isCoupledExprStepCert rhs s
  | s1 :: s2 :: rest =>
    isCoupledExprStepCert rhs s1 &&
    (s1.yEnd.length == s2.yStart.length) &&
    ((List.range s1.yEnd.length).all fun i =>
      decide (IntervalQ.subset (boxAt s1.yEnd i) (boxAt s2.yStart i))) &&
    isCoupledExprTrajectoryCert rhs (s2 :: rest)

theorem coupledExprTrajectory_all_steps_sound
    (rhs : List ExprQ) (steps : List CoupledPicardStep)
    (hCert : isCoupledExprTrajectoryCert rhs steps = true) :
    ∀ s ∈ steps, isCoupledExprStepCert rhs s = true := by
  induction steps with
  | nil => intro _ h; cases h
  | cons s1 rest ih =>
    cases rest with
    | nil =>
      intro s hs
      simp only [List.mem_singleton] at hs
      subst hs
      exact hCert
    | cons s2 tail =>
      unfold isCoupledExprTrajectoryCert at hCert
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hCert
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hTail
      · exact hCert.1.1.1
      · exact ih hCert.2 s hTail

theorem coupledExprTrajectory_junction_sound
    (rhs : List ExprQ) (s1 s2 : CoupledPicardStep) (tail : List CoupledPicardStep)
    (hCert : isCoupledExprTrajectoryCert rhs (s1 :: s2 :: tail) = true)
    (i : Nat) (hi : i < s1.yEnd.length) :
    IntervalQ.subset (boxAt s1.yEnd i) (boxAt s2.yStart i) := by
  unfold isCoupledExprTrajectoryCert at hCert
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hCert
  have hAll := hCert.1.2
  rw [List.all_eq_true] at hAll
  exact of_decide_eq_true (hAll i (List.mem_range.mpr hi))

/-- Compositional step-by-step constructor for general nonlinear (`div`/`sin`/`cos`/`exp`) trajectories. -/
theorem isCoupledExprTrajectoryCert_cons_of_parts (rhs : List ExprQ)
    (s1 s2 : CoupledPicardStep) (rest : List CoupledPicardStep)
    (h1 : isCoupledExprStepCert rhs s1 = true)
    (hJunc : ((s1.yEnd.length == s2.yStart.length) &&
      (List.range s1.yEnd.length).all fun i =>
        decide (IntervalQ.subset (boxAt s1.yEnd i) (boxAt s2.yStart i))) = true)
    (hRest : isCoupledExprTrajectoryCert rhs (s2 :: rest) = true) :
    isCoupledExprTrajectoryCert rhs (s1 :: s2 :: rest) = true := by
  unfold isCoupledExprTrajectoryCert
  rw [Bool.and_eq_true] at hJunc
  simp [h1, hJunc.1, hJunc.2, hRest]

end IntervalArith

end OrganonKernel.Dynamics
