/-
  OrganonKernel.LinearCert
  Unified sparse linear duality engine (`sparse_fubini_dot`) in pure Lean 4 Init:
    Pillar 1 : Mass / moiety / charge conservation for arbitrary kinetics (O(E log |c|))
    Pillar 2a: 2nd Law of Thermodynamics (Farkas dual: μᵀ N < 0 ⇒ no futile cycles)
    Pillar 2b: 2nd Law Violation Counterexample (v ≥ 0, v ≠ 0, N v = 0 ⇒ no μ with μᵀ N < 0)
    Pillar 3 : Buckingham Π / Scale Invariance across the 7 SI base dimensions
  Zero external dependencies (Lean 4 Init only).
-/

import OrganonKernel.Data.NatBST

namespace OrganonKernel.LinearCert

open OrganonKernel.Data

abbrev SparseCol := List (Nat × Int)

def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFin_add (n : Nat) (f g : Fin n → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_mul_right (n : Nat) (f : Fin n → Int) (k : Int) :
    sumFin n (fun i => f i * k) = sumFin n f * k := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

theorem sumFin_single (n : Nat) (k : Nat) (hk : k < n) (f : Nat → Int) :
    sumFin n (fun i => if k = i.val then f i.val else 0) = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumFin]
    by_cases hkn : k = n
    · subst hkn
      have hzero : ∀ i : Fin k, (if k = i.castSucc.val then f i.castSucc.val else 0) = 0 := by
        intro i
        have hlt : i.val < k := i.isLt
        have hne : k ≠ i.val := by omega
        simp [Fin.castSucc, hne]
      rw [sumFin_congr hzero, sumFin_zero]
      simp [Fin.last]
    · have hklt : k < n := by omega
      have hcast : ∀ i : Fin n,
          (if k = i.castSucc.val then f i.castSucc.val else 0) =
          (if k = i.val then f i.val else 0) := fun _ => rfl
      rw [sumFin_congr hcast, ih hklt]
      have hlast : (if k = (Fin.last n).val then f (Fin.last n).val else 0) = 0 := by
        simp [Fin.last, hkn]
      rw [hlast, Int.add_zero]

def colEntry (col : SparseCol) (row : Nat) : Int :=
  match col with
  | [] => 0
  | (r, val) :: rest => (if r = row then val else 0) + colEntry rest row

def colDot (c : Nat → Int) (col : SparseCol) : Int :=
  match col with
  | [] => 0
  | (r, val) :: rest => c r * val + colDot c rest

def sparseMatVec (colsWithWeights : List (SparseCol × Int)) (row : Nat) : Int :=
  match colsWithWeights with
  | [] => 0
  | (col, w) :: rest => colEntry col row * w + sparseMatVec rest row

def dualFluxSum (c : Nat → Int) (colsWithWeights : List (SparseCol × Int)) : Int :=
  match colsWithWeights with
  | [] => 0
  | (col, w) :: rest => colDot c col * w + dualFluxSum c rest

def applyWeights : List SparseCol → (Nat → Int) → Nat → List (SparseCol × Int)
  | [], _, _ => []
  | c :: cs, w, idx => (c, w idx) :: applyWeights cs w (idx + 1)

theorem mem_applyWeights {cols : List SparseCol} {w : Nat → Int} {idx : Nat} {cw : SparseCol × Int}
    (h : cw ∈ applyWeights cols w idx) : cw.1 ∈ cols := by
  induction cols generalizing idx with
  | nil => cases h
  | cons c cs ih =>
    simp only [applyWeights, List.mem_cons] at h
    rcases h with rfl | htail
    · exact List.Mem.head cs
    · exact List.Mem.tail c (ih htail)

theorem sumFin_colEntry (n : Nat) (c : Nat → Int) (col : SparseCol)
    (hB : ∀ p ∈ col, p.1 < n) :
    sumFin n (fun i => c i.val * colEntry col i.val) = colDot c col := by
  induction col with
  | nil =>
    simp only [colEntry, colDot]
    rw [sumFin_congr (fun i => Int.mul_zero (c i.val)), sumFin_zero]
  | cons hd tl ih =>
    rcases hd with ⟨r, val⟩
    have hr : r < n := hB (r, val) (List.Mem.head tl)
    have htl : ∀ p ∈ tl, p.1 < n := fun p hp => hB p (List.Mem.tail _ hp)
    simp only [colEntry, colDot]
    have hsplit : ∀ i : Fin n,
        c i.val * ((if r = i.val then val else 0) + colEntry tl i.val) =
        (if r = i.val then c i.val * val else 0) + c i.val * colEntry tl i.val := by
      intro i
      rw [Int.mul_add]
      by_cases h : r = i.val <;> simp [h]
    rw [sumFin_congr hsplit, sumFin_add, sumFin_single n r hr (fun k => c k * val), ih htl]

/-- Universal Sparse Duality Identity (Fubini): `⟨c, N · w⟩ = ⟨Nᵀ · c, w⟩`. -/
theorem sparse_fubini_dot (n : Nat) (c : Nat → Int)
    (colsW : List (SparseCol × Int))
    (hB : ∀ cw ∈ colsW, ∀ p ∈ cw.1, p.1 < n) :
    sumFin n (fun i => c i.val * sparseMatVec colsW i.val) = dualFluxSum c colsW := by
  induction colsW with
  | nil =>
    simp only [sparseMatVec, dualFluxSum]
    rw [sumFin_congr (fun i => Int.mul_zero (c i.val)), sumFin_zero]
  | cons hd tl ih =>
    rcases hd with ⟨col, w⟩
    have hcolB : ∀ p ∈ col, p.1 < n := hB (col, w) (List.Mem.head tl)
    have htlB : ∀ cw ∈ tl, ∀ p ∈ cw.1, p.1 < n := fun cw h => hB cw (List.Mem.tail _ h)
    simp only [sparseMatVec, dualFluxSum]
    have hsplit : ∀ i : Fin n,
        c i.val * (colEntry col i.val * w + sparseMatVec tl i.val) =
        (c i.val * colEntry col i.val) * w + c i.val * sparseMatVec tl i.val := by
      intro i
      rw [Int.mul_add, Int.mul_assoc]
    rw [sumFin_congr hsplit, sumFin_add, sumFin_mul_right,
        sumFin_colEntry n c col hcolB, ih htlB]

-- ============================================================================
-- PILLAR 1: CONSERVATION LAWS (Biology CRNT / Physics Mass & Charge)
-- ============================================================================

/-- Fast sparse dot product against a `NatBST Int`: skips `Int.mul`/`Int.add` completely
    whenever species `r` is absent from the conservation law (95%+ of terms on large CRNTs). -/
def colDotTree (cTree : NatBST Int) : SparseCol → Int
  | [] => 0
  | (r, val) :: rest =>
    match cTree.get? r with
    | none => colDotTree cTree rest
    | some cv => cv * val + colDotTree cTree rest

theorem colDotTree_eq_colDot (cTree : NatBST Int) (col : SparseCol) :
    colDotTree cTree col = colDot (fun s => cTree.getD s 0) col := by
  induction col with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨r, val⟩
    simp only [colDotTree, colDot]
    rw [ih]
    unfold NatBST.getD
    cases cTree.get? r with
    | none => simp
    | some cv => rfl

private theorem lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

/-- Check species-index bounds `< n` ONCE per network using kernel-native `Nat.blt`. -/
def isSparseColsBounded (n : Nat) (cols : List SparseCol) : Bool :=
  cols.all fun col => col.all fun p => Nat.blt p.1 n

theorem isSparseColsBounded_append (n : Nat) (c1 c2 : List SparseCol)
    (h1 : isSparseColsBounded n c1 = true)
    (h2 : isSparseColsBounded n c2 = true) :
    isSparseColsBounded n (c1 ++ c2) = true := by
  unfold isSparseColsBounded at *
  rw [List.all_append, h1, h2]
  rfl

/-- Check zero dot product per conservation law using `colDotTree` + kernel-native `Int` BEq. -/
def isZeroDotCert (cols : List SparseCol) (cTree : NatBST Int) : Bool :=
  cols.all fun col => colDotTree cTree col == 0

theorem isZeroDotCert_append (c1 c2 : List SparseCol) (cTree : NatBST Int)
    (h1 : isZeroDotCert c1 cTree = true)
    (h2 : isZeroDotCert c2 cTree = true) :
    isZeroDotCert (c1 ++ c2) cTree = true := by
  unfold isZeroDotCert at *
  rw [List.all_append, h1, h2]
  rfl

def isConservationCert (n : Nat) (cols : List SparseCol) (cTree : NatBST Int) : Bool :=
  cols.all fun col =>
    col.all (fun p => Nat.blt p.1 n) &&
    (colDotTree cTree col == 0)

/-- Compositional chunking lemma: proves a full conservation certificate by combining
    independently verified reaction chunks, keeping Lean 4 elaboration & kernel
    reduction O(chunk_size) even on 1,000+ reaction genome-scale networks. -/
theorem isConservationCert_append (n : Nat) (c1 c2 : List SparseCol) (cTree : NatBST Int)
    (h1 : isConservationCert n c1 cTree = true)
    (h2 : isConservationCert n c2 cTree = true) :
    isConservationCert n (c1 ++ c2) cTree = true := by
  unfold isConservationCert at *
  rw [List.all_append, h1, h2]
  rfl

private theorem dualFluxSum_zero_of_zero_dot (c : Nat → Int) (colsW : List (SparseCol × Int))
    (hZero : ∀ cw ∈ colsW, colDot c cw.1 = 0) :
    dualFluxSum c colsW = 0 := by
  induction colsW with
  | nil => rfl
  | cons hd tl ih =>
    simp only [dualFluxSum]
    rw [hZero hd (List.Mem.head tl), Int.zero_mul, Int.zero_add]
    exact ih (fun cw h => hZero cw (List.Mem.tail _ h))

/-- Decoupled conservation theorem: bounds are checked ONCE for the network (`hBounded`),
    and each conservation law checks ONLY `isZeroDotCert` with zero-weight short-circuiting. -/
theorem conservation_of_bounded_and_zeroDot
    (n : Nat) (cols : List SparseCol) (cTree : NatBST Int)
    (hBounded : isSparseColsBounded n cols = true)
    (hZeroDot : isZeroDotCert cols cTree = true)
    (v : Nat → Int) :
    sumFin n (fun i => cTree.getD i.val 0 * sparseMatVec (applyWeights cols v 0) i.val) = 0 := by
  unfold isSparseColsBounded at hBounded
  unfold isZeroDotCert at hZeroDot
  rw [List.all_eq_true] at hBounded hZeroDot
  have hB : ∀ cw ∈ applyWeights cols v 0, ∀ p ∈ cw.1, p.1 < n := by
    intro cw hcw p hp
    have hAll := hBounded cw.1 (mem_applyWeights hcw)
    rw [List.all_eq_true] at hAll
    exact lt_of_blt (hAll p hp)
  have hDot : ∀ cw ∈ applyWeights cols v 0, colDot (fun s => cTree.getD s 0) cw.1 = 0 := by
    intro cw hcw
    have hEq := beq_iff_eq.mp (hZeroDot cw.1 (mem_applyWeights hcw))
    rw [← colDotTree_eq_colDot]
    exact hEq
  rw [sparse_fubini_dot n (fun s => cTree.getD s 0) (applyWeights cols v 0) hB]
  exact dualFluxSum_zero_of_zero_dot _ _ hDot

/-- Universal conservation law: if `isConservationCert` holds via `by decide` / `rfl`,
    then `∑ c_i (N · v)_i = 0` holds for EVERY arbitrary kinetic rate vector `v : Nat → Int`. -/
theorem conservation_for_all_kinetics
    (n : Nat) (cols : List SparseCol) (cTree : NatBST Int)
    (hCert : isConservationCert n cols cTree = true)
    (v : Nat → Int) :
    sumFin n (fun i => cTree.getD i.val 0 * sparseMatVec (applyWeights cols v 0) i.val) = 0 := by
  unfold isConservationCert at hCert
  rw [List.all_eq_true] at hCert
  have hB : ∀ cw ∈ applyWeights cols v 0, ∀ p ∈ cw.1, p.1 < n := by
    intro cw hcw p hp
    have hpair := hCert cw.1 (mem_applyWeights hcw)
    rw [Bool.and_eq_true] at hpair
    have hAll := hpair.1
    rw [List.all_eq_true] at hAll
    exact lt_of_blt (hAll p hp)
  have hDot : ∀ cw ∈ applyWeights cols v 0, colDot (fun s => cTree.getD s 0) cw.1 = 0 := by
    intro cw hcw
    have hpair := hCert cw.1 (mem_applyWeights hcw)
    rw [Bool.and_eq_true] at hpair
    have hEq := beq_iff_eq.mp hpair.2
    rw [← colDotTree_eq_colDot]
    exact hEq
  rw [sparse_fubini_dot n (fun s => cTree.getD s 0) (applyWeights cols v 0) hB]
  exact dualFluxSum_zero_of_zero_dot _ _ hDot

/-- Strengthened non-trivial conservation certificate: rules out the vacuous all-zero
    vector `c = 0` by checking an explicit non-zero species witness `witnessIdx < n`. -/
def isNonTrivialConservationCert (n : Nat) (cols : List SparseCol) (cTree : NatBST Int)
    (witnessIdx : Nat) : Bool :=
  isConservationCert n cols cTree &&
  decide (witnessIdx < n) &&
  decide (cTree.getD witnessIdx 0 ≠ 0)

theorem nontrivial_conservation_for_all_kinetics
    (n : Nat) (cols : List SparseCol) (cTree : NatBST Int) (witnessIdx : Nat)
    (hCert : isNonTrivialConservationCert n cols cTree witnessIdx = true) :
    (∀ v : Nat → Int,
      sumFin n (fun i => cTree.getD i.val 0 * sparseMatVec (applyWeights cols v 0) i.val) = 0) ∧
    (∃ i : Fin n, cTree.getD i.val 0 ≠ 0) := by
  unfold isNonTrivialConservationCert at hCert
  rw [Bool.and_eq_true, Bool.and_eq_true] at hCert
  have hCons := hCert.1.1
  have hLt : witnessIdx < n := of_decide_eq_true hCert.1.2
  have hNz : cTree.getD witnessIdx 0 ≠ 0 := of_decide_eq_true hCert.2
  exact ⟨fun v => conservation_for_all_kinetics n cols cTree hCons v,
         ⟨⟨witnessIdx, hLt⟩, hNz⟩⟩

-- ============================================================================
-- PILLAR 2A: 2ND LAW OF THERMODYNAMICS (Farkas Dual — Zero Futile Cycles)
-- ============================================================================

def isThermoPotentialCert (n : Nat) (irrevCols : List SparseCol) (muTree : NatBST Int) : Bool :=
  irrevCols.all fun col =>
    col.all (fun p => decide (p.1 < n)) &&
    decide (colDot (fun s => muTree.getD s 0) col < 0)

private theorem dualFluxSum_nonpos_of_strict_potentials
    (mu : Nat → Int) (colsW : List (SparseCol × Int))
    (hNeg : ∀ cw ∈ colsW, colDot mu cw.1 < 0)
    (hNonNeg : ∀ cw ∈ colsW, 0 ≤ cw.2) :
    dualFluxSum mu colsW ≤ 0 := by
  induction colsW with
  | nil => simp [dualFluxSum]
  | cons x xs ih =>
    simp only [dualFluxSum]
    have hxN : colDot mu x.1 < 0 := hNeg x (List.Mem.head xs)
    have hxW : 0 ≤ x.2 := hNonNeg x (List.Mem.head xs)
    have hterm : colDot mu x.1 * x.2 ≤ 0 := by
      have hnn : 0 ≤ (-colDot mu x.1) * x.2 := Int.mul_nonneg (by omega) hxW
      rw [Int.neg_mul] at hnn
      omega
    have hrest : dualFluxSum mu xs ≤ 0 :=
      ih (fun c hc => hNeg c (List.Mem.tail _ hc)) (fun c hc => hNonNeg c (List.Mem.tail _ hc))
    omega

private theorem dualFluxSum_neg_of_strict_potentials
    (mu : Nat → Int) (colsW : List (SparseCol × Int))
    (hNeg : ∀ cw ∈ colsW, colDot mu cw.1 < 0)
    (hNonNeg : ∀ cw ∈ colsW, 0 ≤ cw.2)
    (hPosEx : ∃ cw ∈ colsW, 0 < cw.2) :
    dualFluxSum mu colsW < 0 := by
  induction colsW with
  | nil =>
    rcases hPosEx with ⟨_, hmem, _⟩
    cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨col, w⟩
    have hcolNeg : colDot mu col < 0 := hNeg (col, w) (List.Mem.head tl)
    have hwNN : 0 ≤ w := hNonNeg (col, w) (List.Mem.head tl)
    have htlNeg : ∀ cw ∈ tl, colDot mu cw.1 < 0 := fun cw h => hNeg cw (List.Mem.tail _ h)
    have htlNN : ∀ cw ∈ tl, 0 ≤ cw.2 := fun cw h => hNonNeg cw (List.Mem.tail _ h)
    simp only [dualFluxSum]
    by_cases hwPos : 0 < w
    · have hhdNeg : colDot mu col * w < 0 := by
        have hpos_neg : 0 < (-colDot mu col) * w := Int.mul_pos (by omega) hwPos
        rw [Int.neg_mul] at hpos_neg
        omega
      have htlLE : dualFluxSum mu tl ≤ 0 :=
        dualFluxSum_nonpos_of_strict_potentials mu tl htlNeg htlNN
      omega
    · have hw0 : w = 0 := by omega
      subst hw0
      rw [Int.mul_zero, Int.zero_add]
      rcases hPosEx with ⟨cw, hmem, hpos⟩
      cases hmem with
      | head => omega
      | tail _ htail => exact ih htlNeg htlNN ⟨cw, htail, hpos⟩

/-- 2nd Law of Thermodynamics (Farkas Primal Impossibility):
    If `isThermoPotentialCert` holds via `by decide`, NO non-trivial nonnegative
    steady-state flux cycle `v ≥ 0, v ≠ 0, N · v = 0` can exist. -/
theorem no_perpetual_motion_cycle
    (n : Nat) (irrevCols : List SparseCol) (muTree : NatBST Int)
    (hCert : isThermoPotentialCert n irrevCols muTree = true)
    (colsW : List (SparseCol × Int))
    (hSub : ∀ cw ∈ colsW, cw.1 ∈ irrevCols)
    (hNonNeg : ∀ cw ∈ colsW, 0 ≤ cw.2)
    (hPosEx : ∃ cw ∈ colsW, 0 < cw.2)
    (hSteadyState : ∀ i : Fin n, sparseMatVec colsW i.val = 0) :
    False := by
  unfold isThermoPotentialCert at hCert
  rw [List.all_eq_true] at hCert
  have hB : ∀ cw ∈ colsW, ∀ p ∈ cw.1, p.1 < n := by
    intro cw hcw p hp
    have hpair := hCert cw.1 (hSub cw hcw)
    rw [Bool.and_eq_true] at hpair
    have hAll := hpair.1
    rw [List.all_eq_true] at hAll
    exact of_decide_eq_true (hAll p hp)
  have hNeg : ∀ cw ∈ colsW, colDot (fun s => muTree.getD s 0) cw.1 < 0 := by
    intro cw hcw
    have hpair := hCert cw.1 (hSub cw hcw)
    rw [Bool.and_eq_true] at hpair
    exact of_decide_eq_true hpair.2
  have hZero : sumFin n (fun i => muTree.getD i.val 0 * sparseMatVec colsW i.val) = 0 := by
    rw [sumFin_congr (fun i => by rw [hSteadyState i, Int.mul_zero]), sumFin_zero]
  have hFub := sparse_fubini_dot n (fun s => muTree.getD s 0) colsW hB
  have hLt := dualFluxSum_neg_of_strict_potentials (fun s => muTree.getD s 0) colsW hNeg hNonNeg hPosEx
  rw [hFub] at hZero
  omega

-- ============================================================================
-- PILLAR 2B: 2ND LAW COUNTEREXAMPLE (Futile Cycle Refutes Any Chemical Potential)
-- ============================================================================

def isFutileCycleCert (n : Nat) (colsW : List (SparseCol × Int)) : Bool :=
  colsW.all (fun cw => cw.1.all (fun p => decide (p.1 < n)) && decide (0 ≤ cw.2)) &&
  colsW.any (fun cw => decide (0 < cw.2)) &&
  (List.range n).all (fun i => decide (sparseMatVec colsW i = 0))

/-- Futile Cycle Refutation (Farkas Dual Impossibility):
    If `isFutileCycleCert` holds via `by decide`, NO chemical potential `μ : Nat → Int`
    can satisfy `μᵀ · N_j < 0` on all reactions in `colsW`. -/
theorem futile_cycle_refutes_thermo_potential
    (n : Nat) (colsW : List (SparseCol × Int))
    (hCert : isFutileCycleCert n colsW = true)
    (mu : Nat → Int)
    (hStrict : ∀ cw ∈ colsW, colDot mu cw.1 < 0) :
    False := by
  unfold isFutileCycleCert at hCert
  rw [Bool.and_eq_true, Bool.and_eq_true] at hCert
  have hAll := hCert.1.1
  rw [List.all_eq_true] at hAll
  have hB : ∀ cw ∈ colsW, ∀ p ∈ cw.1, p.1 < n := by
    intro cw hcw p hp
    have hp1 := hAll cw hcw
    rw [Bool.and_eq_true] at hp1
    have hP := hp1.1
    rw [List.all_eq_true] at hP
    exact of_decide_eq_true (hP p hp)
  have hNonNeg : ∀ cw ∈ colsW, 0 ≤ cw.2 := by
    intro cw hcw
    have hp1 := hAll cw hcw
    rw [Bool.and_eq_true] at hp1
    exact of_decide_eq_true hp1.2
  have hAny := hCert.1.2
  rw [List.any_eq_true] at hAny
  rcases hAny with ⟨cwPos, hcwPosMem, hcwPosDec⟩
  have hPosEx : ∃ cw ∈ colsW, 0 < cw.2 := ⟨cwPos, hcwPosMem, of_decide_eq_true hcwPosDec⟩
  have hSteady := hCert.2
  rw [List.all_eq_true] at hSteady
  have hZero : sumFin n (fun i => mu i.val * sparseMatVec colsW i.val) = 0 := by
    have hEach : ∀ i : Fin n, mu i.val * sparseMatVec colsW i.val = 0 := by
      intro i
      have hi := of_decide_eq_true (hSteady i.val (List.mem_range.mpr i.isLt))
      rw [hi, Int.mul_zero]
    rw [sumFin_congr hEach, sumFin_zero]
  have hFub := sparse_fubini_dot n mu colsW hB
  have hLt := dualFluxSum_neg_of_strict_potentials mu colsW hStrict hNonNeg hPosEx
  rw [hFub] at hZero
  omega

-- ============================================================================
-- PILLAR 3: BUCKINGHAM Π / SCALE INVARIANCE (7 SI Base Dimensions)
-- ============================================================================

/-- Strengthened Buckingham Π certificate: verifies every axis index lies in `[0, 6]`,
    at least one exponent is non-zero (ruling out the vacuous `x^0 = 1` group),
    and all 7 SI base dimensions cancel exactly. -/
def isBuckinghamPiCert (dimColsWithExponents : List (SparseCol × Int)) : Bool :=
  dimColsWithExponents.all (fun cw => cw.1.all (fun p => decide (p.1 < 7))) &&
  dimColsWithExponents.any (fun cw => decide (cw.2 ≠ 0)) &&
  (List.range 7).all fun d =>
    decide (sparseMatVec dimColsWithExponents d = 0)

theorem buckingham_pi_dimensionless
    (group : List (SparseCol × Int))
    (hCert : isBuckinghamPiCert group = true) :
    ∀ d : Fin 7, sparseMatVec group d.val = 0 := by
  intro d
  unfold isBuckinghamPiCert at hCert
  rw [Bool.and_eq_true, Bool.and_eq_true] at hCert
  have hDims := hCert.2
  rw [List.all_eq_true] at hDims
  exact of_decide_eq_true (hDims d.val (List.mem_range.mpr d.isLt))

theorem buckingham_pi_nontrivial
    (group : List (SparseCol × Int))
    (hCert : isBuckinghamPiCert group = true) :
    ∃ cw ∈ group, cw.2 ≠ 0 := by
  unfold isBuckinghamPiCert at hCert
  rw [Bool.and_eq_true, Bool.and_eq_true] at hCert
  have hAny := hCert.1.2
  rw [List.any_eq_true] at hAny
  rcases hAny with ⟨cw, hmem, hdec⟩
  exact ⟨cw, hmem, of_decide_eq_true hdec⟩

end OrganonKernel.LinearCert
