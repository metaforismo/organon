/-
  OrganonKernel.Regime
  First-class scientific validity regimes with mandatory non-vacuity witnesses,
  lens-based regime composition, deterministic Popperian falsification,
  and δ-calibrated statistical empirical falsification.
  Zero external dependencies (Lean 4 Init only).
-/

import OrganonKernel.ExactRat

namespace OrganonKernel

/-- Explicit, traceable, falsifiable scientific assumption over state space `S`. -/
structure Assumption (S : Type u) where
  id : String
  ontologyRef : Option String := none
  holds : S → Prop

/-- Scientific validity regime carrying a mandatory concrete non-vacuity witness.
    Incompatible regimes cannot be composed because no joint witness exists. -/
structure Regime (S : Type u) where
  assumptions : List (Assumption S)
  witness : S
  witness_valid : ∀ a ∈ assumptions, a.holds witness

namespace Regime

def holds {S : Type u} (R : Regime S) (s : S) : Prop :=
  ∀ a ∈ R.assumptions, a.holds s

def pullbackAssumption {S₁ S₂ : Type u} (proj : S₂ → S₁) (a : Assumption S₁) : Assumption S₂ :=
  { id := a.id, ontologyRef := a.ontologyRef, holds := fun s => a.holds (proj s) }

/-- Compose two regimes over a joint state space via projections `proj₁`, `proj₂`.
    Type-checks ONLY when a concrete joint witness satisfying both regimes is provided. -/
def compose {S₁ S₂ S_joint : Type u}
    (proj₁ : S_joint → S₁) (proj₂ : S_joint → S₂)
    (R₁ : Regime S₁) (R₂ : Regime S₂)
    (jointWitness : S_joint)
    (h₁ : R₁.holds (proj₁ jointWitness))
    (h₂ : R₂.holds (proj₂ jointWitness)) : Regime S_joint :=
  { assumptions :=
      (R₁.assumptions.map (pullbackAssumption proj₁)) ++
      (R₂.assumptions.map (pullbackAssumption proj₂))
    witness := jointWitness
    witness_valid := by
      intro a ha
      rw [List.mem_append] at ha
      rcases ha with hL | hR
      · rw [List.mem_map] at hL
        rcases hL with ⟨a₁, ha₁, rfl⟩
        exact h₁ a₁ ha₁
      · rw [List.mem_map] at hR
        rcases hR with ⟨a₂, ha₂, rfl⟩
        exact h₂ a₂ ha₂ }

theorem holds_left_of_compose {S₁ S₂ S_joint : Type u}
    {proj₁ : S_joint → S₁} {proj₂ : S_joint → S₂}
    {R₁ : Regime S₁} {R₂ : Regime S₂}
    {jw : S_joint} {h₁ : R₁.holds (proj₁ jw)} {h₂ : R₂.holds (proj₂ jw)}
    {s : S_joint}
    (hBoth : (compose proj₁ proj₂ R₁ R₂ jw h₁ h₂).holds s) :
    R₁.holds (proj₁ s) := by
  intro a ha
  have hmem : pullbackAssumption proj₁ a ∈ (compose proj₁ proj₂ R₁ R₂ jw h₁ h₂).assumptions := by
    simp only [compose, List.mem_append, List.mem_map]
    exact Or.inl ⟨a, ha, rfl⟩
  exact hBoth _ hmem

theorem holds_right_of_compose {S₁ S₂ S_joint : Type u}
    {proj₁ : S_joint → S₁} {proj₂ : S_joint → S₂}
    {R₁ : Regime S₁} {R₂ : Regime S₂}
    {jw : S_joint} {h₁ : R₁.holds (proj₁ jw)} {h₂ : R₂.holds (proj₂ jw)}
    {s : S_joint}
    (hBoth : (compose proj₁ proj₂ R₁ R₂ jw h₁ h₂).holds s) :
    R₂.holds (proj₂ s) := by
  intro a ha
  have hmem : pullbackAssumption proj₂ a ∈ (compose proj₁ proj₂ R₁ R₂ jw h₁ h₂).assumptions := by
    simp only [compose, List.mem_append, List.mem_map]
    exact Or.inr ⟨a, ha, rfl⟩
  exact hBoth _ hmem

end Regime

/-- Certified interval prediction of an observable under regime `R`. -/
structure CertifiedPrediction (S : Type u) (R : Regime S) where
  observable : S → ExactRat
  bound : IntervalQ
  sound : ∀ s : S, R.holds s → bound.contains (observable s)

/-- Deterministic Popperian Falsification:
    if a certified prediction interval is disjoint from an exact experimental bound
    containing the true observable, then at least one explicit assumption in `R` is false. -/
theorem exists_falsified_assumption {S : Type u} {R : Regime S}
    (pred : CertifiedPrediction S R)
    (expBound : IntervalQ)
    (s_real : S)
    (hDisj : pred.bound.disjoint expBound)
    (hData : expBound.contains (pred.observable s_real)) :
    ∃ a ∈ R.assumptions, ¬ a.holds s_real := by
  have hNotAll : ¬ R.holds s_real := fun hR =>
    IntervalQ.not_both_contains hDisj (pred.sound s_real hR) hData
  exact Classical.byContradiction fun hNoCounter => by
    apply hNotAll
    intro a ha
    exact Classical.byContradiction fun hFalse => hNoCounter ⟨a, ha, hFalse⟩

/-- Abstract monotone probability valuation over sample space `Ω`,
    zero external dependencies for certifying noisy empirical falsifications. -/
structure ProbSpace (Ω : Type u) where
  prob : (Ω → Prop) → ExactRat
  mono : ∀ {E₁ E₂ : Ω → Prop}, (∀ ω, E₁ ω → E₂ ω) → prob E₁ ≤ prob E₂

/-- δ-Calibrated Statistical Empirical Falsification:
    if the measurement instrument's confidence interval misses the true observable with
    probability ≤ δ, and the certified model prediction is disjoint from the measured CI,
    then the joint event "regime R holds AND these data are observed" has probability ≤ δ. -/
theorem calibrated_empirical_falsification
    {S Ω : Type u} {R : Regime S}
    (P : ProbSpace Ω)
    (pred : CertifiedPrediction S R)
    (trueState : Ω → S)
    (measuredCI : Ω → IntervalQ)
    (delta : ExactRat)
    (hSensorCalibrated :
      P.prob (fun ω => ¬ (measuredCI ω).contains (pred.observable (trueState ω))) ≤ delta) :
    P.prob (fun ω => R.holds (trueState ω) ∧ pred.bound.disjoint (measuredCI ω)) ≤ delta := by
  have hImpl : ∀ ω,
      (R.holds (trueState ω) ∧ pred.bound.disjoint (measuredCI ω)) →
      ¬ (measuredCI ω).contains (pred.observable (trueState ω)) := by
    intro ω ⟨hR, hDisj⟩ hContains
    exact IntervalQ.not_both_contains hDisj (pred.sound (trueState ω) hR) hContains
  exact ExactRat.le_trans (P.mono hImpl) hSensorCalibrated

end OrganonKernel
