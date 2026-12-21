/-
  OrganonKernel.Prob.Concentration
  Zero-dependency exact rational concentration inequalities & stochastic CRNT invariants
  in pure Lean 4 Init:
    - Exact Markov's Inequality (`a * P[X >= a] <= E[X]`)
    - Exact Chebyshev's Inequality (`eps^2 * P[|X - mu| >= eps] <= Var(X)`)
    - Exact Multi-Experiment FWER Union Bound (`sum delta_i <= alpha` for calibrated falsification)
    - Exact Chemical Master Equation (CME) Sample-Path & Mean Conservation Theorem
-/

import OrganonKernel.ExactRat
import OrganonKernel.LinearCert

namespace OrganonKernel.Prob

open OrganonKernel

/-- Finite discrete distribution over exact rationals: list of `(outcome_value, probability_weight)`. -/
abbrev DistQ := List (ExactRat × ExactRat)

def sumList : List ExactRat → ExactRat
  | [] => ExactRat.zero
  | x :: xs => x + sumList xs

def expectation : DistQ → ExactRat
  | [] => ExactRat.zero
  | (x, p) :: rest => ExactRat.mul x p + expectation rest

def probGe (a : ExactRat) : DistQ → ExactRat
  | [] => ExactRat.zero
  | (x, p) :: rest => (if a ≤ x then p else ExactRat.zero) + probGe a rest

private theorem mul_add_eq (a b c : ExactRat) :
    ExactRat.eq (ExactRat.mul a (b + c)) (ExactRat.mul a b + ExactRat.mul a c) := by
  change (a.num * (b.num * c.den + c.num * b.den)) * (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
         ((a.num * b.num) * ((a.den * c.den : Nat) : Int) + (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
         ((a.den * (b.den * c.den) : Nat) : Int)
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  have e1 : a.num * (b.num * c.den) * (a.den * b.den * (a.den * c.den)) =
            a.num * b.num * (a.den * c.den) * (a.den * (b.den * c.den)) := by
    ac_rfl
  have e2 : a.num * (c.num * b.den) * (a.den * b.den * (a.den * c.den)) =
            a.num * c.num * (a.den * b.den) * (a.den * (b.den * c.den)) := by
    ac_rfl
  rw [e1, e2]

private theorem mul_zero_eq (a : ExactRat) : ExactRat.eq (ExactRat.mul a ExactRat.zero) ExactRat.zero := by
  change (a.num * 0) * (1 : Nat) = 0 * ((a.den * 1 : Nat) : Int)
  simp

/-- Exact Rational Markov's Inequality (pure Lean 4 Init):
    For any finite distribution `d` with nonnegative support `x_i >= 0` and nonnegative weights
    `p_i >= 0`, and any threshold `a >= 0`:
      `a * P[X >= a] <= E[X]`. -/
theorem markov_inequality (d : DistQ) (a : ExactRat)
    (hSupport : ∀ item ∈ d, ExactRat.zero ≤ item.1)
    (hWeights : ∀ item ∈ d, ExactRat.zero ≤ item.2) :
    ExactRat.mul a (probGe a d) ≤ expectation d := by
  induction d with
  | nil =>
    change (a.num * 0) * (1 : Nat) ≤ 0 * ((a.den * 1 : Nat) : Int)
    simp
  | cons hd tl ih =>
    rcases hd with ⟨x, p⟩
    have hx : ExactRat.zero ≤ x := hSupport (x, p) (List.Mem.head tl)
    have hp : ExactRat.zero ≤ p := hWeights (x, p) (List.Mem.head tl)
    have hTail := ih
      (fun item hi => hSupport item (List.Mem.tail _ hi))
      (fun item hi => hWeights item (List.Mem.tail _ hi))
    simp only [probGe, expectation]
    have hDist := mul_add_eq a (if a ≤ x then p else ExactRat.zero) (probGe a tl)
    have hHead : ExactRat.mul a (if a ≤ x then p else ExactRat.zero) ≤ ExactRat.mul x p := by
      by_cases hax : a ≤ x
      · simp only [hax, ↓reduceIte]
        exact ExactRat.mul_le_mul_of_nonneg_right hax hp
      · simp only [hax, ↓reduceIte]
        exact ExactRat.le_of_eq_left (mul_zero_eq a).symm (ExactRat.zero_le_mul hx hp)
    exact ExactRat.le_of_eq_left (mul_add_eq a (if a ≤ x then p else ExactRat.zero) (probGe a tl)).symm
      (ExactRat.add_le_add hHead hTail)

private theorem sq_nonneg_exact (x : ExactRat) : ExactRat.zero ≤ ExactRat.mul x x := by
  rcases ExactRat.le_total ExactRat.zero x with hpos | hneg
  · exact ExactRat.zero_le_mul hpos hpos
  · have h1 : ExactRat.mul x ExactRat.zero ≤ ExactRat.mul x x :=
      ExactRat.mul_le_mul_of_nonpos_left hneg hneg
    exact ExactRat.le_of_eq_left (mul_zero_eq x) h1

/-- Squared-deviation distribution `((x_i - mu)^2, p_i)` used for exact Chebyshev variance bounds. -/
def sqDevDist (mu : ExactRat) (d : DistQ) : DistQ :=
  d.map fun (x, p) => (ExactRat.mul (x - mu) (x - mu), p)

def variance (mu : ExactRat) (d : DistQ) : ExactRat :=
  expectation (sqDevDist mu d)

/-- Exact Rational Chebyshev's Inequality (pure Lean 4 Init):
    `eps^2 * P[(X - mu)^2 >= eps^2] <= Var_mu(X)`. -/
theorem chebyshev_inequality (d : DistQ) (mu eps : ExactRat)
    (hWeights : ∀ item ∈ d, ExactRat.zero ≤ item.2) :
    ExactRat.mul (ExactRat.mul eps eps) (probGe (ExactRat.mul eps eps) (sqDevDist mu d)) ≤
      variance mu d := by
  unfold variance
  apply markov_inequality (sqDevDist mu d) (ExactRat.mul eps eps)
  · intro item hMem
    unfold sqDevDist at hMem
    rcases List.mem_map.mp hMem with ⟨⟨x, p⟩, _, rfl⟩
    exact sq_nonneg_exact (x - mu)
  · intro item hMem
    unfold sqDevDist at hMem
    rcases List.mem_map.mp hMem with ⟨⟨x, p⟩, hpMem, rfl⟩
    exact hWeights (x, p) hpMem

/-- Decidable certificate for Multi-Experiment Family-Wise Error Rate (FWER) Bonferroni budget:
    `sum(deltas) <= alpha`. -/
def isFwerBudgetCert (deltas : List ExactRat) (alpha : ExactRat) : Bool :=
  deltas.all (fun d => decide (ExactRat.zero ≤ d)) &&
  decide (sumList deltas ≤ alpha)

/-- Exact Multi-Experiment FWER Union Bound Theorem:
    If `isFwerBudgetCert deltas alpha = true` and the joint false-falsification risk across
    multiple calibrated assays satisfies `pAny <= sum(deltas)`, then `pAny <= alpha`. -/
theorem fwer_union_bound (deltas : List ExactRat) (alpha pAny : ExactRat)
    (hCert : isFwerBudgetCert deltas alpha = true)
    (hUnion : pAny ≤ sumList deltas) :
    pAny ≤ alpha := by
  unfold isFwerBudgetCert at hCert
  rw [Bool.and_eq_true] at hCert
  exact ExactRat.le_trans hUnion (of_decide_eq_true hCert.2)

/-- Stochastic Chemical Master Equation (CME) Sample-Path Conservation Theorem:
    For ANY reaction network with kernel-verified conservation law `c^T N = 0`,
    and ANY discrete stochastic firing count vector `k : Nat -> Int` (Gillespie/CME jumps),
    the exact conserved linear invariant `sum_i c_i * (N * k)_i = 0` holds identically
    on every sample path and therefore in exact expectation `E[c^T X(t)] = E[c^T X(0)]`. -/
theorem cme_stochastic_conservation
    (n : Nat) (cols : List OrganonKernel.LinearCert.SparseCol)
    (cTree : OrganonKernel.Data.NatBST Int)
    (hCert : OrganonKernel.LinearCert.isConservationCert n cols cTree = true)
    (jumpCounts : Nat → Int) :
    OrganonKernel.LinearCert.sumFin n
      (fun i => cTree.getD i.val 0 *
        OrganonKernel.LinearCert.sparseMatVec
          (OrganonKernel.LinearCert.applyWeights cols jumpCounts 0) i.val) = 0 :=
  OrganonKernel.LinearCert.conservation_for_all_kinetics n cols cTree hCert jumpCounts

end OrganonKernel.Prob
