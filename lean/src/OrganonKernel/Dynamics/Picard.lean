/-
  OrganonKernel.Dynamics.Picard
  Single-step Picard-Lindelöf / Mean-Value enclosure arithmetic over `IntervalQ`.
  Zero external dependencies, exact rational arithmetic only.
-/

import OrganonKernel.ExactRat

namespace OrganonKernel.Dynamics

open OrganonKernel

/-- Sum of two exact closed rational intervals. -/
def addInterval (A B : IntervalQ) : IntervalQ :=
  ⟨A.lo + B.lo, A.hi + B.hi, ExactRat.add_le_add A.valid B.valid⟩

theorem addInterval_contains {A B : IntervalQ} {x y : ExactRat}
    (hA : A.contains x) (hB : B.contains y) :
    (addInterval A B).contains (x + y) :=
  ⟨ExactRat.add_le_add hA.1 hB.1, ExactRat.add_le_add hA.2 hB.2⟩

/-- Exact hull of `[0, h] * F` for `h ≥ 0` (handles positive, negative, and zero-straddling `F`). -/
def stepHull (h : ExactRat) (_hh : ExactRat.zero ≤ h) (F : IntervalQ) : IntervalQ :=
  let hLo := ExactRat.mul h F.lo
  let hHi := ExactRat.mul h F.hi
  ⟨ExactRat.min ExactRat.zero hLo, ExactRat.max ExactRat.zero hHi,
   ExactRat.le_trans (ExactRat.min_le_left ExactRat.zero hLo) (ExactRat.left_le_max ExactRat.zero hHi)⟩

/-- Closure theorem for `stepHull`: for every `s ∈ [0, h]` and `d ∈ F`, `s * d ∈ stepHull h F`. -/
theorem stepHull_contains {h s d : ExactRat} {F : IntervalQ}
    (hh : ExactRat.zero ≤ h) (hs0 : ExactRat.zero ≤ s) (hsh : s ≤ h) (hd : F.contains d) :
    (stepHull h hh F).contains (ExactRat.mul s d) := by
  rcases ExactRat.le_total ExactRat.zero d with hdPos | hdNeg
  · constructor
    · exact ExactRat.le_trans (ExactRat.min_le_left _ _) (ExactRat.zero_le_mul hs0 hdPos)
    · have h1 : ExactRat.mul s d ≤ ExactRat.mul h d := ExactRat.mul_le_mul_of_nonneg_right hsh hdPos
      have h2 : ExactRat.mul h d ≤ ExactRat.mul h F.hi := ExactRat.mul_le_mul_of_nonneg_left hh hd.2
      exact ExactRat.le_trans (ExactRat.le_trans h1 h2) (ExactRat.right_le_max _ _)
  · constructor
    · have h1 : ExactRat.mul h F.lo ≤ ExactRat.mul h d := ExactRat.mul_le_mul_of_nonneg_left hh hd.1
      have h2 : ExactRat.mul h d ≤ ExactRat.mul s d := ExactRat.mul_le_mul_of_nonpos_right hsh hdNeg
      exact ExactRat.le_trans (ExactRat.min_le_right _ _) (ExactRat.le_trans h1 h2)
    · exact ExactRat.le_trans (ExactRat.mul_le_zero_of_nonneg_nonpos hs0 hdNeg) (ExactRat.left_le_max _ _)

/-- Single-coordinate Picard-Lindelöf enclosure certificate checker. -/
def isPicardStepCert (y0 fBox aprioriBox : IntervalQ) (h : ExactRat) (hh : ExactRat.zero ≤ h) : Bool :=
  decide (IntervalQ.subset (addInterval y0 (stepHull h hh fBox)) aprioriBox)

/-- Soundness of single-coordinate Picard-Lindelöf enclosure. -/
theorem picard_step_enclosure_sound
    (y0 fBox aprioriBox : IntervalQ) (h : ExactRat) (hh : ExactRat.zero ≤ h)
    (hCert : isPicardStepCert y0 fBox aprioriBox h hh = true)
    (y s d : ExactRat)
    (hy : y0.contains y) (hs0 : ExactRat.zero ≤ s) (hsh : s ≤ h) (hd : fBox.contains d) :
    aprioriBox.contains (y + ExactRat.mul s d) := by
  have hSub : IntervalQ.subset (addInterval y0 (stepHull h hh fBox)) aprioriBox :=
    of_decide_eq_true hCert
  have hInc := stepHull_contains hh hs0 hsh hd
  exact IntervalQ.subset_contains hSub (addInterval_contains hy hInc)

end OrganonKernel.Dynamics
