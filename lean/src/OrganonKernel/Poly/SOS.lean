/-
  OrganonKernel.Poly.SOS
  Zero-Mathlib Multivariate Sum-of-Squares & Positivstellensatz (Schmüdgen/Putinar)
  in pure Lean 4 Init.
  Covers both Physics (2HDM / Higgs potential boundedness from below, EFT positivity bounds)
  and Systems Biology (global Lyapunov functions V̇(x) ≤ 0, steady-state refutation).
-/

namespace OrganonKernel.Poly

/-- Integer power defined directly in Lean 4 Init (zero cross-release fragility). -/
def powInt (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * powInt x n

theorem powInt_add (x : Int) (a b : Nat) :
    powInt x (a + b) = powInt x a * powInt x b := by
  induction a with
  | zero => simp [powInt]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [powInt]
    rw [ih, ← Int.mul_assoc]

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

/-- Sparse multivariate monomial: sorted list of `(var_idx, exponent)`. -/
abbrev Mono := List (Nat × Nat)

def evalMono (env : Nat → Int) : Mono → Int
  | [] => 1
  | (v, e) :: ms => powInt (env v) e * evalMono env ms

def insertVar (v e : Nat) : Mono → Mono
  | [] => if e == 0 then [] else [(v, e)]
  | (v', e') :: ms =>
    if e == 0 then (v', e') :: ms
    else if v == v' then (v, e + e') :: ms
    else if v < v' then (v, e) :: (v', e') :: ms
    else (v', e') :: insertVar v e ms

theorem evalMono_insertVar (env : Nat → Int) (v e : Nat) (m : Mono) :
    evalMono env (insertVar v e m) = powInt (env v) e * evalMono env m := by
  induction m with
  | nil =>
    by_cases he : e == 0
    · have he0 : e = 0 := beq_iff_eq.mp he
      subst he0; simp [insertVar, evalMono, powInt]
    · simp [insertVar, he, evalMono]
  | cons hd tl ih =>
    rcases hd with ⟨v', e'⟩
    by_cases he : e == 0
    · have he0 : e = 0 := beq_iff_eq.mp he
      subst he0; simp [insertVar, evalMono, powInt]
    · by_cases hv : v == v'
      · have hveq : v = v' := beq_iff_eq.mp hv
        subst hveq
        simp only [insertVar, he, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
                   evalMono, powInt_add, Int.mul_assoc]
      · by_cases hlt : v < v'
        · simp [insertVar, he, hv, hlt, evalMono]
        · simp only [insertVar, he, hv, hlt, Bool.false_eq_true, ↓reduceIte, evalMono]
          rw [ih, Int.mul_left_comm]

def mulMono : Mono → Mono → Mono
  | [], m2 => m2
  | (v, e) :: m1, m2 => insertVar v e (mulMono m1 m2)

theorem evalMono_mulMono (env : Nat → Int) (m1 m2 : Mono) :
    evalMono env (mulMono m1 m2) = evalMono env m1 * evalMono env m2 := by
  induction m1 with
  | nil => simp [mulMono, evalMono]
  | cons hd tl ih =>
    rcases hd with ⟨v, e⟩
    simp only [mulMono, evalMono]
    rw [evalMono_insertVar, ih, Int.mul_assoc]

/-- Canonical lexicographic order on monomials. -/
def monoLt : Mono → Mono → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | (v1, e1) :: r1, (v2, e2) :: r2 =>
    if v1 != v2 then v1 < v2
    else if e1 != e2 then e1 < e2
    else monoLt r1 r2

/-- Sparse multivariate polynomial in `ℤ[x_0, x_1, ...]`. -/
abbrev Poly := List (Mono × Int)

def evalPoly (env : Nat → Int) : Poly → Int
  | [] => 0
  | (m, c) :: ps => c * evalMono env m + evalPoly env ps

def insertTerm (m : Mono) (c : Int) (p : Poly) : Poly :=
  if c == 0 then p
  else match p with
    | [] => [(m, c)]
    | (m', c') :: ps =>
      if m == m' then
        let s := c + c'
        if s == 0 then ps else (m', s) :: ps
      else if monoLt m m' then
        (m, c) :: (m', c') :: ps
      else
        (m', c') :: insertTerm m c ps

theorem evalPoly_insertTerm (env : Nat → Int) (m : Mono) (c : Int) (p : Poly) :
    evalPoly env (insertTerm m c p) = c * evalMono env m + evalPoly env p := by
  by_cases hc : c == 0
  · have hc0 : c = 0 := beq_iff_eq.mp hc
    subst hc0
    unfold insertTerm
    simp [Int.zero_mul]
  · induction p with
    | nil => simp [insertTerm, hc, evalPoly]
    | cons hd tl ih =>
      rcases hd with ⟨m', c'⟩
      unfold insertTerm
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      by_cases hm : m == m'
      · have hmeq : m = m' := beq_iff_eq.mp hm
        subst hmeq
        simp only [beq_self_eq_true, ↓reduceIte]
        by_cases hs : c + c' == 0
        · have hs0 : c + c' = 0 := beq_iff_eq.mp hs
          simp only [hs, ↓reduceIte, evalPoly]
          have hzero : c * evalMono env m + c' * evalMono env m = 0 := by
            rw [← Int.add_mul, hs0, Int.zero_mul]
          omega
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, evalPoly, Int.add_mul]
          omega
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : monoLt m m'
        · simp [hlt, evalPoly]
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte, evalPoly]
          rw [ih]; omega

def normPoly : Poly → Poly
  | [] => []
  | (m, c) :: ps => insertTerm m c (normPoly ps)

theorem evalPoly_normPoly (env : Nat → Int) (p : Poly) :
    evalPoly env (normPoly p) = evalPoly env p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [normPoly, evalPoly]
    rw [evalPoly_insertTerm, ih]

def addPoly (p q : Poly) : Poly :=
  match p with
  | [] => normPoly q
  | (m, c) :: ps => insertTerm m c (addPoly ps q)

theorem evalPoly_addPoly (env : Nat → Int) (p q : Poly) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p with
  | nil => simp [addPoly, evalPoly, evalPoly_normPoly]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [addPoly, evalPoly]
    rw [evalPoly_insertTerm, ih]; omega

def scalePoly (k : Int) (p : Poly) : Poly :=
  match p with
  | [] => []
  | (m, c) :: ps => insertTerm m (k * c) (scalePoly k ps)

theorem evalPoly_scalePoly (env : Nat → Int) (k : Int) (p : Poly) :
    evalPoly env (scalePoly k p) = k * evalPoly env p := by
  induction p with
  | nil => simp [scalePoly, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [scalePoly, evalPoly]
    rw [evalPoly_insertTerm, ih, Int.mul_add, Int.mul_assoc]

def mulTermPoly (m : Mono) (c : Int) (q : Poly) : Poly :=
  match q with
  | [] => []
  | (m', c') :: qs => insertTerm (mulMono m m') (c * c') (mulTermPoly m c qs)

theorem evalPoly_mulTermPoly (env : Nat → Int) (m : Mono) (c : Int) (q : Poly) :
    evalPoly env (mulTermPoly m c q) = (c * evalMono env m) * evalPoly env q := by
  induction q with
  | nil => simp [mulTermPoly, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    simp only [mulTermPoly, evalPoly]
    rw [evalPoly_insertTerm, evalMono_mulMono, ih, Int.mul_add]
    have hterm : (c * c') * (evalMono env m * evalMono env m') =
                 (c * evalMono env m) * (c' * evalMono env m') := by
      rw [Int.mul_assoc, Int.mul_left_comm c', ← Int.mul_assoc]
    rw [hterm]

def mulPoly (p q : Poly) : Poly :=
  match p with
  | [] => []
  | (m, c) :: ps => addPoly (mulTermPoly m c q) (mulPoly ps q)

theorem evalPoly_mulPoly (env : Nat → Int) (p q : Poly) :
    evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil => simp [mulPoly, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [mulPoly, evalPoly]
    rw [evalPoly_addPoly, evalPoly_mulTermPoly, ih, Int.add_mul]

/-- Weighted sum-of-squares decomposition: `∑ w_i * (q_i(x))²` with `w_i ≥ 0`. -/
abbrev SOSDecomp := List (Int × Poly)

def evalSOS (env : Nat → Int) : SOSDecomp → Int
  | [] => 0
  | (w, q) :: rest => w * (evalPoly env q * evalPoly env q) + evalSOS env rest

def expandSOS : SOSDecomp → Poly
  | [] => []
  | (w, q) :: rest => addPoly (scalePoly w (mulPoly q q)) (expandSOS rest)

theorem evalPoly_expandSOS (env : Nat → Int) (sos : SOSDecomp) :
    evalPoly env (expandSOS sos) = evalSOS env sos := by
  induction sos with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨w, q⟩
    simp only [expandSOS, evalSOS]
    rw [evalPoly_addPoly, evalPoly_scalePoly, evalPoly_mulPoly, ih]

theorem evalSOS_nonneg (env : Nat → Int) (sos : SOSDecomp)
    (hWeights : ∀ p ∈ sos, 0 ≤ p.1) : 0 ≤ evalSOS env sos := by
  induction sos with
  | nil => simp [evalSOS]
  | cons hd tl ih =>
    rcases hd with ⟨w, q⟩
    have hw : 0 ≤ w := hWeights (w, q) (List.Mem.head tl)
    have hsq : 0 ≤ evalPoly env q * evalPoly env q := int_sq_nonneg _
    have hterm : 0 ≤ w * (evalPoly env q * evalPoly env q) := Int.mul_nonneg hw hsq
    have hrest : 0 ≤ evalSOS env tl := ih (fun p hp => hWeights p (List.Mem.tail _ hp))
    simp only [evalSOS]; omega

/-- Positivstellensatz certificate proving `target(x) ≥ 0` on every state satisfying
    inequality constraints `g_i(x) ≥ 0` and equality constraints `h_j(x) = 0`. -/
structure PositivstellensatzCert where
  s0 : SOSDecomp
  ineqTerms : List (SOSDecomp × Poly)
  eqTerms   : List (Poly × Poly)

def expandIneqTerms : List (SOSDecomp × Poly) → Poly
  | [] => []
  | (si, gi) :: rest => addPoly (mulPoly (expandSOS si) gi) (expandIneqTerms rest)

def expandEqTerms : List (Poly × Poly) → Poly
  | [] => []
  | (lam, hj) :: rest => addPoly (mulPoly lam hj) (expandEqTerms rest)

def expandPosCert (cert : PositivstellensatzCert) : Poly :=
  addPoly (expandSOS cert.s0) (addPoly (expandIneqTerms cert.ineqTerms) (expandEqTerms cert.eqTerms))

def isPositivstellensatzCert (target : Poly) (cert : PositivstellensatzCert) : Bool :=
  cert.s0.all (fun p => decide (0 ≤ p.1)) &&
  cert.ineqTerms.all (fun (si, _) => si.all (fun p => decide (0 ≤ p.1))) &&
  (normPoly target == normPoly (expandPosCert cert))

private theorem eval_ineqTerms_nonneg (env : Nat → Int) (terms : List (SOSDecomp × Poly))
    (hW : ∀ t ∈ terms, ∀ p ∈ t.1, 0 ≤ p.1)
    (hG : ∀ t ∈ terms, 0 ≤ evalPoly env t.2) :
    0 ≤ evalPoly env (expandIneqTerms terms) := by
  induction terms with
  | nil => simp [expandIneqTerms, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨si, gi⟩
    simp only [expandIneqTerms]
    rw [evalPoly_addPoly, evalPoly_mulPoly, evalPoly_expandSOS]
    have hsi : 0 ≤ evalSOS env si := evalSOS_nonneg env si (hW (si, gi) (List.Mem.head tl))
    have hgi : 0 ≤ evalPoly env gi := hG (si, gi) (List.Mem.head tl)
    have hmul : 0 ≤ evalSOS env si * evalPoly env gi := Int.mul_nonneg hsi hgi
    have hrest := ih (fun t ht => hW t (List.Mem.tail _ ht)) (fun t ht => hG t (List.Mem.tail _ ht))
    omega

private theorem eval_eqTerms_zero (env : Nat → Int) (terms : List (Poly × Poly))
    (hH : ∀ t ∈ terms, evalPoly env t.2 = 0) :
    evalPoly env (expandEqTerms terms) = 0 := by
  induction terms with
  | nil => simp [expandEqTerms, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨lam, hj⟩
    simp only [expandEqTerms]
    rw [evalPoly_addPoly, evalPoly_mulPoly, hH (lam, hj) (List.Mem.head tl), Int.mul_zero, Int.zero_add]
    exact ih (fun t ht => hH t (List.Mem.tail _ ht))

/-- Universal Positivstellensatz Soundness Theorem (pure Lean 4 Init):
    `isPositivstellensatzCert target cert = true` implies `target(x) ≥ 0` on all feasible states. -/
theorem positivstellensatz_sound (target : Poly) (cert : PositivstellensatzCert)
    (hCert : isPositivstellensatzCert target cert = true)
    (env : Nat → Int)
    (hIneq : ∀ t ∈ cert.ineqTerms, 0 ≤ evalPoly env t.2)
    (hEq   : ∀ t ∈ cert.eqTerms, evalPoly env t.2 = 0) :
    0 ≤ evalPoly env target := by
  unfold isPositivstellensatzCert at hCert
  rw [Bool.and_eq_true, Bool.and_eq_true] at hCert
  have hS0W : ∀ p ∈ cert.s0, 0 ≤ p.1 := by
    intro p hp
    have hAll := hCert.1.1; rw [List.all_eq_true] at hAll
    exact of_decide_eq_true (hAll p hp)
  have hInW : ∀ t ∈ cert.ineqTerms, ∀ p ∈ t.1, 0 ≤ p.1 := by
    intro t ht p hp
    have hAll := hCert.1.2; rw [List.all_eq_true] at hAll
    have hT := hAll t ht; rw [List.all_eq_true] at hT
    exact of_decide_eq_true (hT p hp)
  have hPolyEq : normPoly target = normPoly (expandPosCert cert) := beq_iff_eq.mp hCert.2
  have hEvalEq : evalPoly env target = evalPoly env (expandPosCert cert) := by
    rw [← evalPoly_normPoly env target, hPolyEq, evalPoly_normPoly]
  rw [hEvalEq]
  unfold expandPosCert
  rw [evalPoly_addPoly, evalPoly_addPoly, evalPoly_expandSOS]
  have h0 := evalSOS_nonneg env cert.s0 hS0W
  have h1 := eval_ineqTerms_nonneg env cert.ineqTerms hInW hIneq
  have h2 := eval_eqTerms_zero env cert.eqTerms hEq
  omega

/-- Global Refutation Corollary: if `-1` admits a Positivstellensatz certificate under the
    polynomial constraints, then NO feasible physical/biological state exists. -/
theorem refutation_no_feasible_state (cert : PositivstellensatzCert)
    (hCert : isPositivstellensatzCert [([], -1)] cert = true)
    (env : Nat → Int)
    (hIneq : ∀ t ∈ cert.ineqTerms, 0 ≤ evalPoly env t.2)
    (hEq   : ∀ t ∈ cert.eqTerms, evalPoly env t.2 = 0) :
    False := by
  have h := positivstellensatz_sound [([], -1)] cert hCert env hIneq hEq
  simp [evalPoly, evalMono] at h

end OrganonKernel.Poly
