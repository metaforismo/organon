/-
  OrganonDemos.StochasticConcentration
  Zero-dependency Lean 4 demonstrations of exact rational Markov, Chebyshev,
  Multi-Experiment FWER Union Bound, and Chemical Master Equation (CME)
  sample-path copy-number conservation.
-/

import OrganonKernel.Prob.Concentration

namespace OrganonDemos.StochasticConcentration

open OrganonKernel OrganonKernel.Prob OrganonKernel.LinearCert OrganonKernel.Data

private def mkQ (n : Int) (d : Nat) (h : 0 < d := by decide) : ExactRat := ⟨n, d, h⟩

/-- Concrete 3-state low-copy-number mRNA burst distribution:
    X ∈ {0, 2, 10} with exact probabilities {1/2, 2/5, 1/10}, E[X] = 9/5. -/
def mrnaBurstDist : DistQ := [
  (mkQ 0 1, mkQ 1 2),
  (mkQ 2 1, mkQ 2 5),
  (mkQ 10 1, mkQ 1 10)
]

theorem mrna_markov_tail_bound :
    ExactRat.mul (mkQ 5 1) (probGe (mkQ 5 1) mrnaBurstDist) ≤ expectation mrnaBurstDist := by
  apply markov_inequality mrnaBurstDist (mkQ 5 1)
  · intro item h
    simp only [mrnaBurstDist, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide
  · intro item h
    simp only [mrnaBurstDist, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide

theorem mrna_chebyshev_deviation_bound :
    ExactRat.mul (ExactRat.mul (mkQ 4 1) (mkQ 4 1))
      (probGe (ExactRat.mul (mkQ 4 1) (mkQ 4 1)) (sqDevDist (mkQ 9 5) mrnaBurstDist)) ≤
    variance (mkQ 9 5) mrnaBurstDist := by
  apply chebyshev_inequality mrnaBurstDist (mkQ 9 5) (mkQ 4 1)
  intro item h
  simp only [mrnaBurstDist, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

/-- Multi-experiment FWER Bonferroni budget across 3 calibrated OED falsification assays:
    1/100 + 1/100 + 1/50 = 4/100 ≤ 5/100 = 0.05. -/
theorem oed_three_assay_fwer_cert :
    isFwerBudgetCert [mkQ 1 100, mkQ 1 100, mkQ 1 50] (mkQ 1 20) = true := by
  decide

theorem oed_three_assay_fwer_sound (pAny : ExactRat)
    (hUnion : pAny ≤ sumList [mkQ 1 100, mkQ 1 100, mkQ 1 50]) :
    pAny ≤ mkQ 1 20 :=
  fwer_union_bound [mkQ 1 100, mkQ 1 100, mkQ 1 50] (mkQ 1 20) pAny
    oed_three_assay_fwer_cert hUnion

/-- Exact CME discrete copy-number conservation on stochastic Michaelis-Menten (E + S ⇌ ES → E + P):
    for ANY discrete reaction firing count vector `jumpCounts : Nat → Int`,
    `Δ(E + ES) = 0` holds identically along every Gillespie sample path. -/
def mmCols : List SparseCol := [
  [(0, -1), (1, -1), (2, 1)],
  [(0, 1), (1, 1), (2, -1)],
  [(0, 1), (2, -1), (3, 1)]
]

def enzymeTree : NatBST Int :=
  NatBST.node 2 1 (NatBST.node 0 1 NatBST.empty NatBST.empty) NatBST.empty

theorem mm_cme_sample_path_conservation (jumpCounts : Nat → Int) :
    sumFin 4 (fun i => enzymeTree.getD i.val 0 *
      sparseMatVec (applyWeights mmCols jumpCounts 0) i.val) = 0 :=
  cme_stochastic_conservation 4 mmCols enzymeTree (by decide) jumpCounts

end OrganonDemos.StochasticConcentration
