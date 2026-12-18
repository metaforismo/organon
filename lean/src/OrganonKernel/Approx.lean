/-
  OrganonKernel.Approx
  Algebra of scientific approximations (EFT, non-relativistic limits, QSSA)
  with automatic additive error budgets and mandatory joint regime witnesses.
  Zero external dependencies (Lean 4 Init only).
-/

import OrganonKernel.Regime

namespace OrganonKernel

/-- Certified approximation law: within regime `R`, `approxModel` approximates
    `refModel` within exact rational error bound `errBound`. -/
structure ApproxLaw (S : Type u) (R : Regime S) where
  refModel    : S → ExactRat
  approxModel : S → ExactRat
  errBound    : ExactRat
  sound       : ∀ s : S, R.holds s → ExactRat.distLe (refModel s) (approxModel s) errBound

namespace ApproxLaw

/-- Compose two approximation laws across regimes `R₁` and `R₂`.
    Automatically adds error budgets (`ε₁ + ε₂`) via the exact triangle inequality
    and compiles ONLY when a concrete joint witness proves `R₁` and `R₂` overlap. -/
def composeChain {S : Type u} {R₁ R₂ : Regime S}
    (L₁ : ApproxLaw S R₁) (L₂ : ApproxLaw S R₂)
    (hMatch : L₁.approxModel = L₂.refModel)
    (jointWitness : S)
    (h₁ : R₁.holds jointWitness) (h₂ : R₂.holds jointWitness) :
    ApproxLaw S (Regime.compose id id R₁ R₂ jointWitness h₁ h₂) :=
  { refModel := L₁.refModel
    approxModel := L₂.approxModel
    errBound := L₁.errBound + L₂.errBound
    sound := by
      intro s hBoth
      have hR1 : R₁.holds s := Regime.holds_left_of_compose hBoth
      have hR2 : R₂.holds s := Regime.holds_right_of_compose hBoth
      have d1 := L₁.sound s hR1
      rw [hMatch] at d1
      have d2 := L₂.sound s hR2
      exact ExactRat.distLe_trans d1 d2 }

private theorem exactRat_add_neg_eq_sub (a b : ExactRat) : ExactRat.eq (a + -b) (a - b) := by
  change (a.num * b.den + (-b.num) * a.den) * ((a.den * b.den : Nat) : Int) =
         (a.num * b.den - b.num * a.den) * ((a.den * b.den : Nat) : Int)
  rw [Int.neg_mul, ← Int.sub_eq_add_neg]

private theorem exactRat_sub_add_cancel (a b : ExactRat) : ExactRat.eq ((a - b) + b) a := by
  change ((a.num * b.den - b.num * a.den) * b.den + b.num * ((a.den * b.den : Nat) : Int)) * a.den =
         a.num * (((a.den * b.den) * b.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.sub_mul, Int.add_mul]
  have e1 : a.num * (b.den : Int) * (b.den : Int) * (a.den : Int) =
            a.num * ((a.den : Int) * (b.den : Int) * (b.den : Int)) := by
    calc a.num * (b.den : Int) * (b.den : Int) * (a.den : Int)
        = a.num * (b.den : Int) * (a.den : Int) * (b.den : Int) := Int.mul_right_comm _ _ _
      _ = a.num * (a.den : Int) * (b.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm a.num]
      _ = a.num * ((a.den : Int) * (b.den : Int)) * (b.den : Int) := by rw [Int.mul_assoc a.num]
      _ = a.num * ((a.den : Int) * (b.den : Int) * (b.den : Int)) := by rw [Int.mul_assoc a.num]
  have e2 : b.num * (a.den : Int) * (b.den : Int) * (a.den : Int) =
            b.num * ((a.den : Int) * (b.den : Int)) * (a.den : Int) := by
    rw [Int.mul_assoc b.num]
  rw [e1, e2]
  omega

private theorem exactRat_sub_sub_cancel (a b : ExactRat) : ExactRat.eq (a - (a - b)) b := by
  change (a.num * ((a.den * b.den : Nat) : Int) -
          (a.num * b.den - b.num * a.den) * a.den) * b.den =
         b.num * ((a.den * (a.den * b.den) : Nat) : Int)
  simp only [Int.natCast_mul, Int.sub_mul]
  have e1 : a.num * ((a.den : Int) * (b.den : Int)) * (b.den : Int) =
            a.num * (b.den : Int) * (a.den : Int) * (b.den : Int) := by
    rw [← Int.mul_assoc a.num, Int.mul_right_comm a.num]
  have e2 : b.num * ((a.den : Int) * ((a.den : Int) * (b.den : Int))) =
            b.num * (a.den : Int) * (a.den : Int) * (b.den : Int) := by
    rw [← Int.mul_assoc (a.den : Int), ← Int.mul_assoc b.num, ← Int.mul_assoc b.num]
  rw [e1, e2]
  omega

/-- Derive a `CertifiedPrediction` for `refModel` from a certified bound on `approxModel`
    by inflating the interval symmetrically by `errBound`. -/
def liftPrediction {S : Type u} {R : Regime S}
    (L : ApproxLaw S R)
    (hErrNonNeg : ExactRat.zero ≤ L.errBound)
    (approxBound : IntervalQ)
    (hApprox : ∀ s : S, R.holds s → approxBound.contains (L.approxModel s)) :
    CertifiedPrediction S R :=
  { observable := L.refModel
    bound :=
      ⟨approxBound.lo - L.errBound, approxBound.hi + L.errBound, by
        have h1 : approxBound.lo - L.errBound ≤ approxBound.lo := by
          change (approxBound.lo.num * L.errBound.den - L.errBound.num * approxBound.lo.den) *
                 approxBound.lo.den ≤ approxBound.lo.num * ((approxBound.lo.den * L.errBound.den : Nat) : Int)
          change (0 : Int) * L.errBound.den ≤ L.errBound.num * (1 : Nat) at hErrNonNeg
          have hE : 0 ≤ L.errBound.num := by omega
          have hD : 0 ≤ (approxBound.lo.den : Int) := Int.le_of_lt (ExactRat.den_pos_int _)
          have hNonNeg : 0 ≤ L.errBound.num * (approxBound.lo.den : Int) * (approxBound.lo.den : Int) :=
            Int.mul_nonneg (Int.mul_nonneg hE hD) hD
          simp only [Int.natCast_mul, Int.sub_mul]
          have eL : approxBound.lo.num * (L.errBound.den : Int) * (approxBound.lo.den : Int) =
                    approxBound.lo.num * ((approxBound.lo.den : Int) * (L.errBound.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (L.errBound.den : Int) (approxBound.lo.den : Int)]
          rw [eL]
          omega
        have h2 : approxBound.hi ≤ approxBound.hi + L.errBound := by
          change approxBound.hi.num * ((approxBound.hi.den * L.errBound.den : Nat) : Int) ≤
                 (approxBound.hi.num * L.errBound.den + L.errBound.num * approxBound.hi.den) * approxBound.hi.den
          change (0 : Int) * L.errBound.den ≤ L.errBound.num * (1 : Nat) at hErrNonNeg
          have hE : 0 ≤ L.errBound.num := by omega
          have hD : 0 ≤ (approxBound.hi.den : Int) := Int.le_of_lt (ExactRat.den_pos_int _)
          have hNonNeg : 0 ≤ L.errBound.num * (approxBound.hi.den : Int) * (approxBound.hi.den : Int) :=
            Int.mul_nonneg (Int.mul_nonneg hE hD) hD
          simp only [Int.natCast_mul, Int.add_mul]
          have eR : approxBound.hi.num * (L.errBound.den : Int) * (approxBound.hi.den : Int) =
                    approxBound.hi.num * ((approxBound.hi.den : Int) * (L.errBound.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (L.errBound.den : Int) (approxBound.hi.den : Int)]
          rw [eR]
          omega
        exact ExactRat.le_trans h1 (ExactRat.le_trans approxBound.valid h2)⟩
    sound := by
      intro s hR
      have hAp := hApprox s hR
      have hDist := L.sound s hR
      constructor
      · have hNeg : -L.errBound ≤ -(L.approxModel s - L.refModel s) := by
          change (-L.errBound.num) * ((L.approxModel s).den * (L.refModel s).den : Nat) ≤
                 (-((L.approxModel s).num * (L.refModel s).den - (L.refModel s).num * (L.approxModel s).den)) * L.errBound.den
          have hd2 := hDist.2
          change ((L.approxModel s).num * (L.refModel s).den - (L.refModel s).num * (L.approxModel s).den) * L.errBound.den ≤
                 L.errBound.num * ((L.approxModel s).den * (L.refModel s).den : Nat) at hd2
          rw [Int.neg_mul, Int.neg_mul]
          omega
        have hAdd := ExactRat.add_le_add hAp.1 hNeg
        have hSub := ExactRat.le_of_eq_right
          (ExactRat.le_of_eq_left (exactRat_add_neg_eq_sub approxBound.lo L.errBound) hAdd)
          (exactRat_add_neg_eq_sub (L.approxModel s) (L.approxModel s - L.refModel s))
        exact ExactRat.le_of_eq_right hSub (exactRat_sub_sub_cancel (L.approxModel s) (L.refModel s))
      · have hSum := ExactRat.add_le_add hDist.1 hAp.2
        have hStep := ExactRat.le_of_eq_left (exactRat_sub_add_cancel (L.refModel s) (L.approxModel s)) hSum
        exact ExactRat.le_of_eq_right hStep (ExactRat.add_comm_eq L.errBound approxBound.hi) }

end ApproxLaw

end OrganonKernel
