/-
  OrganonKernel.Dynamics.PicardNonlinear
  Zero-oracle multivariate polynomial interval arithmetic + coupled multi-step
  nonlinear ODE Picard-Lindelöf trajectory certification WITH full soundness theorems.
  Zero Mathlib, exact rational arithmetic only.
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

/-- Kernel checker for one coupled nonlinear Picard step:
    1. `Y₀[i] + [0, h] · evalPolyInterval(B, f_i) ⊆ B[i]`  (a-priori invariance)
    2. `Y₀[i] + [h, h] · evalPolyInterval(B, f_i) ⊆ Y₁[i]` (tight endpoint enclosure) -/
def isCoupledStepCert (rhs : List PolyQ) (st : CoupledPicardStep) : Bool :=
  (rhs.length == st.yStart.length) &&
  (rhs.length == st.aprioriBox.length) &&
  (rhs.length == st.yEnd.length) &&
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
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hCert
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

/-- Multi-step coupled trajectory checker (`Y₀ → Y₁ → ... → Y_K`) enforcing
    step certification AND exact junction inclusion `st_k.yEnd ⊆ st_{k+1}.yStart`. -/
def isCoupledTrajectoryCert (rhs : List PolyQ) : List CoupledPicardStep → Bool
  | [] => true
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

end IntervalArith

end OrganonKernel.Dynamics
