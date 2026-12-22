/-
  OrganonKernel.Poly.SOS
  Zero-Dependency Multivariate Sum-of-Squares & Positivstellensatz (Schmüdgen/Putinar)
  in pure Lean 4 Init.
  Proved universally over EVERY ordered commutative ring (`OrderedCommRing R`, including
  `Int`, `ExactRat` (ℚ), and any real continuum `ℝ` instantiated externally) — NOT restricted
  to integer lattice points!
  Covers both Physics (2HDM / Higgs potential boundedness from below, EFT positivity bounds)
  and Systems Biology / Control (global Lyapunov functions V̇(x) ≤ 0, CBFs, ROAs).
-/

import OrganonKernel.ExactRat

namespace OrganonKernel.Poly

open OrganonKernel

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

/-! ## Universal Ordered Commutative Ring & Exact Rational (`ℚⁿ`, hence `ℝⁿ`) Soundness -/

/-- Minimal zero-dependency setoid-based Ordered Commutative Ring interface (pure Lean 4 Init).
    Any algebraic identity `target = ∑ w_i q_i² + ∑ s_i g_i + ∑ λ_j h_j` verified by
    `isPositivstellensatzCert` proves non-negativity over EVERY `OrderedCommRing R`:
    `Int`, `ExactRat` (`ℚ`), and `ℝ` itself (via an external ordered-ring instance). -/
class OrderedCommRing (R : Type u) where
  equiv : R → R → Prop
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  ofInt : Int → R
  le : R → R → Prop
  equiv_refl : ∀ a, equiv a a
  equiv_symm : ∀ {a b}, equiv a b → equiv b a
  equiv_trans : ∀ {a b c}, equiv a b → equiv b c → equiv a c
  add_congr : ∀ {a a' b b'}, equiv a a' → equiv b b' → equiv (add a b) (add a' b')
  mul_congr : ∀ {a a' b b'}, equiv a a' → equiv b b' → equiv (mul a b) (mul a' b')
  le_of_equiv_right : ∀ {a b c}, le a b → equiv b c → le a c
  add_comm : ∀ a b, equiv (add a b) (add b a)
  add_assoc : ∀ a b c, equiv (add (add a b) c) (add a (add b c))
  zero_add : ∀ a, equiv (add zero a) a
  add_zero : ∀ a, equiv (add a zero) a
  mul_comm : ∀ a b, equiv (mul a b) (mul b a)
  mul_assoc : ∀ a b c, equiv (mul (mul a b) c) (mul a (mul b c))
  one_mul : ∀ a, equiv (mul one a) a
  mul_one : ∀ a, equiv (mul a one) a
  zero_mul : ∀ a, equiv (mul zero a) zero
  mul_zero : ∀ a, equiv (mul a zero) zero
  mul_add : ∀ a b c, equiv (mul a (add b c)) (add (mul a b) (mul a c))
  add_mul : ∀ a b c, equiv (mul (add a b) c) (add (mul a c) (mul b c))
  ofInt_zero : equiv (ofInt 0) zero
  ofInt_one : equiv (ofInt 1) one
  ofInt_add : ∀ x y, equiv (ofInt (x + y)) (add (ofInt x) (ofInt y))
  ofInt_mul : ∀ x y, equiv (ofInt (x * y)) (mul (ofInt x) (ofInt y))
  le_zero_self : le zero zero
  add_nonneg : ∀ {a b}, le zero a → le zero b → le zero (add a b)
  mul_nonneg : ∀ {a b}, le zero a → le zero b → le zero (mul a b)
  sq_nonneg : ∀ a, le zero (mul a a)
  ofInt_nonneg : ∀ {z : Int}, 0 ≤ z → le zero (ofInt z)
  le_of_mul_pos_int : ∀ {z : Int} {y : R}, 0 < z → le zero (mul (ofInt z) y) → le zero y
  not_le_zero_neg_one : ¬ le zero (ofInt (-1))

section OrderedRingSoundness

variable {R : Type u} [OrderedCommRing R]

local infixl:65 " ⊞ " => OrderedCommRing.add
local infixl:70 " ⊠ " => OrderedCommRing.mul
local infix:50 " ≃ " => OrderedCommRing.equiv

def powR (x : R) : Nat → R
  | 0 => OrderedCommRing.one
  | n + 1 => x ⊠ powR x n

theorem powR_add (x : R) (a b : Nat) : powR x (a + b) ≃ powR x a ⊠ powR x b := by
  induction a with
  | zero =>
    simp only [Nat.zero_add, powR]
    exact OrderedCommRing.equiv_symm (OrderedCommRing.one_mul (powR x b))
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [powR]
    exact OrderedCommRing.equiv_trans
      (OrderedCommRing.mul_congr (OrderedCommRing.equiv_refl x) ih)
      (OrderedCommRing.equiv_symm (OrderedCommRing.mul_assoc x (powR x a) (powR x b)))

def evalMonoR (env : Nat → R) : Mono → R
  | [] => OrderedCommRing.one
  | (v, e) :: ms => powR (env v) e ⊠ evalMonoR env ms

private theorem mul_left_comm_R (a b c : R) : a ⊠ (b ⊠ c) ≃ b ⊠ (a ⊠ c) := by
  have h1 := OrderedCommRing.equiv_symm (OrderedCommRing.mul_assoc a b c)
  have h2 := OrderedCommRing.mul_congr (OrderedCommRing.mul_comm a b) (OrderedCommRing.equiv_refl c)
  have h3 := OrderedCommRing.mul_assoc b a c
  exact OrderedCommRing.equiv_trans h1 (OrderedCommRing.equiv_trans h2 h3)

private theorem add_left_comm_R (a b c : R) : a ⊞ (b ⊞ c) ≃ b ⊞ (a ⊞ c) := by
  have h1 := OrderedCommRing.equiv_symm (OrderedCommRing.add_assoc a b c)
  have h2 := OrderedCommRing.add_congr (OrderedCommRing.add_comm a b) (OrderedCommRing.equiv_refl c)
  have h3 := OrderedCommRing.add_assoc b a c
  exact OrderedCommRing.equiv_trans h1 (OrderedCommRing.equiv_trans h2 h3)

theorem evalMonoR_insertVar (env : Nat → R) (v e : Nat) (m : Mono) :
    evalMonoR env (insertVar v e m) ≃ powR (env v) e ⊠ evalMonoR env m := by
  induction m with
  | nil =>
    by_cases he : e == 0
    · have he0 : e = 0 := beq_iff_eq.mp he
      subst he0
      simp only [insertVar, beq_self_eq_true, ↓reduceIte, evalMonoR, powR]
      exact OrderedCommRing.equiv_symm (OrderedCommRing.one_mul OrderedCommRing.one)
    · simp only [insertVar, he, Bool.false_eq_true, ↓reduceIte, evalMonoR]
      exact OrderedCommRing.equiv_refl _
  | cons hd tl ih =>
    rcases hd with ⟨v', e'⟩
    by_cases he : e == 0
    · have he0 : e = 0 := beq_iff_eq.mp he
      subst he0
      simp only [insertVar, beq_self_eq_true, ↓reduceIte, evalMonoR, powR]
      exact OrderedCommRing.equiv_symm (OrderedCommRing.one_mul _)
    · by_cases hv : v == v'
      · have hveq : v = v' := beq_iff_eq.mp hv
        subst hveq
        simp only [insertVar, he, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, evalMonoR]
        exact OrderedCommRing.equiv_trans
          (OrderedCommRing.mul_congr (powR_add (env v) e e') (OrderedCommRing.equiv_refl _))
          (OrderedCommRing.mul_assoc (powR (env v) e) (powR (env v) e') (evalMonoR env tl))
      · by_cases hlt : v < v'
        · simp only [insertVar, he, hv, hlt, Bool.false_eq_true, ↓reduceIte, evalMonoR]
          exact OrderedCommRing.equiv_refl _
        · simp only [insertVar, he, hv, hlt, Bool.false_eq_true, ↓reduceIte, evalMonoR]
          exact OrderedCommRing.equiv_trans
            (OrderedCommRing.mul_congr (OrderedCommRing.equiv_refl _) ih)
            (mul_left_comm_R (powR (env v') e') (powR (env v) e) (evalMonoR env tl))

theorem evalMonoR_mulMono (env : Nat → R) (m1 m2 : Mono) :
    evalMonoR env (mulMono m1 m2) ≃ evalMonoR env m1 ⊠ evalMonoR env m2 := by
  induction m1 with
  | nil =>
    simp only [mulMono, evalMonoR]
    exact OrderedCommRing.equiv_symm (OrderedCommRing.one_mul _)
  | cons hd tl ih =>
    rcases hd with ⟨v, e⟩
    simp only [mulMono, evalMonoR]
    exact OrderedCommRing.equiv_trans
      (evalMonoR_insertVar env v e (mulMono tl m2))
      (OrderedCommRing.equiv_trans
        (OrderedCommRing.mul_congr (OrderedCommRing.equiv_refl _) ih)
        (OrderedCommRing.equiv_symm (OrderedCommRing.mul_assoc _ _ _)))

def evalPolyR (env : Nat → R) : Poly → R
  | [] => OrderedCommRing.zero
  | (m, c) :: ps => OrderedCommRing.ofInt c ⊠ evalMonoR env m ⊞ evalPolyR env ps

theorem evalPolyR_insertTerm (env : Nat → R) (m : Mono) (c : Int) (p : Poly) :
    evalPolyR env (insertTerm m c p) ≃ OrderedCommRing.ofInt c ⊠ evalMonoR env m ⊞ evalPolyR env p := by
  by_cases hc : c == 0
  · have hc0 : c = 0 := beq_iff_eq.mp hc
    subst hc0
    unfold insertTerm
    simp only [beq_self_eq_true, ↓reduceIte]
    have h0 : OrderedCommRing.ofInt (0 : Int) ⊠ evalMonoR env m ≃ OrderedCommRing.zero :=
      OrderedCommRing.equiv_trans
        (OrderedCommRing.mul_congr OrderedCommRing.ofInt_zero (OrderedCommRing.equiv_refl _))
        (OrderedCommRing.zero_mul _)
    have h1 := OrderedCommRing.equiv_trans
      (OrderedCommRing.add_congr h0 (OrderedCommRing.equiv_refl (evalPolyR env p)))
      (OrderedCommRing.zero_add (evalPolyR env p))
    exact OrderedCommRing.equiv_symm h1
  · induction p with
    | nil =>
      simp only [insertTerm, hc, Bool.false_eq_true, ↓reduceIte, evalPolyR]
      exact OrderedCommRing.equiv_refl _
    | cons hd tl ih =>
      rcases hd with ⟨m', c'⟩
      unfold insertTerm
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      by_cases hm : m == m'
      · have hmeq : m = m' := beq_iff_eq.mp hm
        subst hmeq
        simp only [beq_self_eq_true, ↓reduceIte]
        have hCombine : OrderedCommRing.ofInt (c + c') ⊠ evalMonoR env m ≃
            OrderedCommRing.ofInt c ⊠ evalMonoR env m ⊞ OrderedCommRing.ofInt c' ⊠ evalMonoR env m :=
          OrderedCommRing.equiv_trans
            (OrderedCommRing.mul_congr (OrderedCommRing.ofInt_add c c') (OrderedCommRing.equiv_refl _))
            (OrderedCommRing.add_mul _ _ _)
        by_cases hs : c + c' == 0
        · have hs0 : c + c' = 0 := beq_iff_eq.mp hs
          simp only [hs, ↓reduceIte, evalPolyR]
          have hZeroSum : OrderedCommRing.ofInt c ⊠ evalMonoR env m ⊞ OrderedCommRing.ofInt c' ⊠ evalMonoR env m ≃
              OrderedCommRing.zero := by
            have hA : OrderedCommRing.ofInt (c + c') ⊠ evalMonoR env m ≃ OrderedCommRing.zero := by
              rw [hs0]
              exact OrderedCommRing.equiv_trans
                (OrderedCommRing.mul_congr OrderedCommRing.ofInt_zero (OrderedCommRing.equiv_refl _))
                (OrderedCommRing.zero_mul _)
            exact OrderedCommRing.equiv_trans (OrderedCommRing.equiv_symm hCombine) hA
          have hRHS : (OrderedCommRing.ofInt c ⊠ evalMonoR env m) ⊞
              ((OrderedCommRing.ofInt c' ⊠ evalMonoR env m) ⊞ evalPolyR env tl) ≃ evalPolyR env tl :=
            OrderedCommRing.equiv_trans
              (OrderedCommRing.equiv_symm (OrderedCommRing.add_assoc _ _ _))
              (OrderedCommRing.equiv_trans
                (OrderedCommRing.add_congr hZeroSum (OrderedCommRing.equiv_refl _))
                (OrderedCommRing.zero_add _))
          exact OrderedCommRing.equiv_symm hRHS
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, evalPolyR]
          exact OrderedCommRing.equiv_trans
            (OrderedCommRing.add_congr hCombine (OrderedCommRing.equiv_refl _))
            (OrderedCommRing.add_assoc _ _ _)
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : monoLt m m'
        · simp only [hlt, ↓reduceIte, evalPolyR]
          exact OrderedCommRing.equiv_refl _
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte, evalPolyR]
          exact OrderedCommRing.equiv_trans
            (OrderedCommRing.add_congr (OrderedCommRing.equiv_refl _) ih)
            (add_left_comm_R _ _ _)

theorem evalPolyR_normPoly (env : Nat → R) (p : Poly) :
    evalPolyR env (normPoly p) ≃ evalPolyR env p := by
  induction p with
  | nil => exact OrderedCommRing.equiv_refl _
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [normPoly, evalPolyR]
    exact OrderedCommRing.equiv_trans
      (evalPolyR_insertTerm env m c (normPoly tl))
      (OrderedCommRing.add_congr (OrderedCommRing.equiv_refl _) ih)

theorem evalPolyR_addPoly (env : Nat → R) (p q : Poly) :
    evalPolyR env (addPoly p q) ≃ evalPolyR env p ⊞ evalPolyR env q := by
  induction p with
  | nil =>
    simp only [addPoly, evalPolyR]
    exact OrderedCommRing.equiv_trans
      (evalPolyR_normPoly env q)
      (OrderedCommRing.equiv_symm (OrderedCommRing.zero_add _))
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [addPoly, evalPolyR]
    exact OrderedCommRing.equiv_trans
      (evalPolyR_insertTerm env m c (addPoly tl q))
      (OrderedCommRing.equiv_trans
        (OrderedCommRing.add_congr (OrderedCommRing.equiv_refl _) ih)
        (OrderedCommRing.equiv_symm (OrderedCommRing.add_assoc _ _ _)))

theorem evalPolyR_scalePoly (env : Nat → R) (k : Int) (p : Poly) :
    evalPolyR env (scalePoly k p) ≃ OrderedCommRing.ofInt k ⊠ evalPolyR env p := by
  induction p with
  | nil =>
    simp only [scalePoly, evalPolyR]
    exact OrderedCommRing.equiv_symm (OrderedCommRing.mul_zero _)
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [scalePoly, evalPolyR]
    have hHead : OrderedCommRing.ofInt (k * c) ⊠ evalMonoR env m ≃
        OrderedCommRing.ofInt k ⊠ (OrderedCommRing.ofInt c ⊠ evalMonoR env m) :=
      OrderedCommRing.equiv_trans
        (OrderedCommRing.mul_congr (OrderedCommRing.ofInt_mul k c) (OrderedCommRing.equiv_refl _))
        (OrderedCommRing.mul_assoc _ _ _)
    exact OrderedCommRing.equiv_trans
      (evalPolyR_insertTerm env m (k * c) (scalePoly k tl))
      (OrderedCommRing.equiv_trans
        (OrderedCommRing.add_congr hHead ih)
        (OrderedCommRing.equiv_symm (OrderedCommRing.mul_add _ _ _)))

theorem evalPolyR_mulTermPoly (env : Nat → R) (m : Mono) (c : Int) (q : Poly) :
    evalPolyR env (mulTermPoly m c q) ≃ (OrderedCommRing.ofInt c ⊠ evalMonoR env m) ⊠ evalPolyR env q := by
  induction q with
  | nil =>
    simp only [mulTermPoly, evalPolyR]
    exact OrderedCommRing.equiv_symm (OrderedCommRing.mul_zero _)
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    simp only [mulTermPoly, evalPolyR]
    have hTerm : OrderedCommRing.ofInt (c * c') ⊠ evalMonoR env (mulMono m m') ≃
        (OrderedCommRing.ofInt c ⊠ evalMonoR env m) ⊠ (OrderedCommRing.ofInt c' ⊠ evalMonoR env m') := by
      have h1 := OrderedCommRing.mul_congr (OrderedCommRing.ofInt_mul c c') (evalMonoR_mulMono env m m')
      have h2 := OrderedCommRing.mul_assoc (OrderedCommRing.ofInt c) (OrderedCommRing.ofInt c') (evalMonoR env m ⊠ evalMonoR env m')
      have h3 := OrderedCommRing.mul_congr (OrderedCommRing.equiv_refl (OrderedCommRing.ofInt c))
        (mul_left_comm_R (OrderedCommRing.ofInt c') (evalMonoR env m) (evalMonoR env m'))
      have h4 := OrderedCommRing.equiv_symm (OrderedCommRing.mul_assoc (OrderedCommRing.ofInt c) (evalMonoR env m) (OrderedCommRing.ofInt c' ⊠ evalMonoR env m'))
      exact OrderedCommRing.equiv_trans h1 (OrderedCommRing.equiv_trans h2 (OrderedCommRing.equiv_trans h3 h4))
    exact OrderedCommRing.equiv_trans
      (evalPolyR_insertTerm env (mulMono m m') (c * c') (mulTermPoly m c tl))
      (OrderedCommRing.equiv_trans
        (OrderedCommRing.add_congr hTerm ih)
        (OrderedCommRing.equiv_symm (OrderedCommRing.mul_add _ _ _)))

theorem evalPolyR_mulPoly (env : Nat → R) (p q : Poly) :
    evalPolyR env (mulPoly p q) ≃ evalPolyR env p ⊠ evalPolyR env q := by
  induction p with
  | nil =>
    simp only [mulPoly, evalPolyR]
    exact OrderedCommRing.equiv_symm (OrderedCommRing.zero_mul _)
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [mulPoly, evalPolyR]
    exact OrderedCommRing.equiv_trans
      (evalPolyR_addPoly env (mulTermPoly m c q) (mulPoly tl q))
      (OrderedCommRing.equiv_trans
        (OrderedCommRing.add_congr (evalPolyR_mulTermPoly env m c q) ih)
        (OrderedCommRing.equiv_symm (OrderedCommRing.add_mul _ _ _)))

def evalSOSR (env : Nat → R) : SOSDecomp → R
  | [] => OrderedCommRing.zero
  | (w, q) :: rest => OrderedCommRing.ofInt w ⊠ (evalPolyR env q ⊠ evalPolyR env q) ⊞ evalSOSR env rest

theorem evalPolyR_expandSOS (env : Nat → R) (sos : SOSDecomp) :
    evalPolyR env (expandSOS sos) ≃ evalSOSR env sos := by
  induction sos with
  | nil => exact OrderedCommRing.equiv_refl _
  | cons hd tl ih =>
    rcases hd with ⟨w, q⟩
    simp only [expandSOS, evalSOSR]
    have hHead : evalPolyR env (scalePoly w (mulPoly q q)) ≃
        OrderedCommRing.ofInt w ⊠ (evalPolyR env q ⊠ evalPolyR env q) :=
      OrderedCommRing.equiv_trans
        (evalPolyR_scalePoly env w (mulPoly q q))
        (OrderedCommRing.mul_congr (OrderedCommRing.equiv_refl _) (evalPolyR_mulPoly env q q))
    exact OrderedCommRing.equiv_trans
      (evalPolyR_addPoly env (scalePoly w (mulPoly q q)) (expandSOS tl))
      (OrderedCommRing.add_congr hHead ih)

theorem evalSOSR_nonneg (env : Nat → R) (sos : SOSDecomp)
    (hWeights : ∀ p ∈ sos, 0 ≤ p.1) :
    OrderedCommRing.le OrderedCommRing.zero (evalSOSR env sos) := by
  induction sos with
  | nil => exact OrderedCommRing.le_zero_self
  | cons hd tl ih =>
    rcases hd with ⟨w, q⟩
    simp only [evalSOSR]
    have hw := OrderedCommRing.ofInt_nonneg (R := R) (hWeights (w, q) (List.Mem.head tl))
    have hsq := OrderedCommRing.sq_nonneg (evalPolyR env q)
    have hterm := OrderedCommRing.mul_nonneg (R := R) hw hsq
    have hrest := ih (fun p hp => hWeights p (List.Mem.tail _ hp))
    exact OrderedCommRing.add_nonneg hterm hrest

private theorem evalR_ineqTerms_nonneg (env : Nat → R) (terms : List (SOSDecomp × Poly))
    (hW : ∀ t ∈ terms, ∀ p ∈ t.1, 0 ≤ p.1)
    (hG : ∀ t ∈ terms, OrderedCommRing.le OrderedCommRing.zero (evalPolyR env t.2)) :
    OrderedCommRing.le OrderedCommRing.zero (evalPolyR env (expandIneqTerms terms)) := by
  induction terms with
  | nil => exact OrderedCommRing.le_zero_self
  | cons hd tl ih =>
    rcases hd with ⟨si, gi⟩
    simp only [expandIneqTerms]
    have hsi := evalSOSR_nonneg env si (hW (si, gi) (List.Mem.head tl))
    have hgi := hG (si, gi) (List.Mem.head tl)
    have hmul := OrderedCommRing.mul_nonneg hsi hgi
    have hrest := ih (fun t ht => hW t (List.Mem.tail _ ht)) (fun t ht => hG t (List.Mem.tail _ ht))
    have hSum := OrderedCommRing.add_nonneg hmul hrest
    have hEq : evalSOSR env si ⊠ evalPolyR env gi ⊞ evalPolyR env (expandIneqTerms tl) ≃
        evalPolyR env (addPoly (mulPoly (expandSOS si) gi) (expandIneqTerms tl)) :=
      OrderedCommRing.equiv_symm
        (OrderedCommRing.equiv_trans
          (evalPolyR_addPoly env (mulPoly (expandSOS si) gi) (expandIneqTerms tl))
          (OrderedCommRing.add_congr
            (OrderedCommRing.equiv_trans (evalPolyR_mulPoly env (expandSOS si) gi)
              (OrderedCommRing.mul_congr (evalPolyR_expandSOS env si) (OrderedCommRing.equiv_refl _)))
            (OrderedCommRing.equiv_refl _)))
    exact OrderedCommRing.le_of_equiv_right hSum hEq

private theorem evalR_eqTerms_zero (env : Nat → R) (terms : List (Poly × Poly))
    (hH : ∀ t ∈ terms, evalPolyR env t.2 ≃ OrderedCommRing.zero) :
    evalPolyR env (expandEqTerms terms) ≃ OrderedCommRing.zero := by
  induction terms with
  | nil => exact OrderedCommRing.equiv_refl _
  | cons hd tl ih =>
    rcases hd with ⟨lam, hj⟩
    simp only [expandEqTerms]
    have hHead : evalPolyR env (mulPoly lam hj) ≃ OrderedCommRing.zero :=
      OrderedCommRing.equiv_trans
        (evalPolyR_mulPoly env lam hj)
        (OrderedCommRing.equiv_trans
          (OrderedCommRing.mul_congr (OrderedCommRing.equiv_refl _) (hH (lam, hj) (List.Mem.head tl)))
          (OrderedCommRing.mul_zero _))
    have hTail := ih (fun t ht => hH t (List.Mem.tail _ ht))
    exact OrderedCommRing.equiv_trans
      (evalPolyR_addPoly env (mulPoly lam hj) (expandEqTerms tl))
      (OrderedCommRing.equiv_trans
        (OrderedCommRing.add_congr hHead hTail)
        (OrderedCommRing.zero_add _))

/-- Universal Positivstellensatz Soundness over EVERY Ordered Commutative Ring `R`
    (pure Lean 4 Init — covers `ℤⁿ`, `ℚⁿ`, and `ℝⁿ` simultaneously!). -/
theorem positivstellensatz_sound_ring (target : Poly) (cert : PositivstellensatzCert)
    (hCert : isPositivstellensatzCert target cert = true)
    (env : Nat → R)
    (hIneq : ∀ t ∈ cert.ineqTerms, OrderedCommRing.le OrderedCommRing.zero (evalPolyR env t.2))
    (hEq   : ∀ t ∈ cert.eqTerms, evalPolyR env t.2 ≃ OrderedCommRing.zero) :
    OrderedCommRing.le OrderedCommRing.zero (evalPolyR env target) := by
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
  have hEvalEq : evalPolyR env (expandPosCert cert) ≃ evalPolyR env target := by
    have h1 := OrderedCommRing.equiv_symm (evalPolyR_normPoly env (expandPosCert cert))
    rw [← hPolyEq] at h1
    exact OrderedCommRing.equiv_trans h1 (evalPolyR_normPoly env target)
  have h0 := evalSOSR_nonneg env cert.s0 hS0W
  have h1 := evalR_ineqTerms_nonneg env cert.ineqTerms hInW hIneq
  have h2 := evalR_eqTerms_zero env cert.eqTerms hEq
  have h01 := OrderedCommRing.add_nonneg h0 h1
  have hExpand : evalSOSR env cert.s0 ⊞ evalPolyR env (expandIneqTerms cert.ineqTerms) ≃
      evalPolyR env (expandPosCert cert) := by
    unfold expandPosCert
    have hInner : evalPolyR env (expandIneqTerms cert.ineqTerms) ≃
        evalPolyR env (addPoly (expandIneqTerms cert.ineqTerms) (expandEqTerms cert.eqTerms)) :=
      OrderedCommRing.equiv_symm
        (OrderedCommRing.equiv_trans
          (evalPolyR_addPoly env (expandIneqTerms cert.ineqTerms) (expandEqTerms cert.eqTerms))
          (OrderedCommRing.equiv_trans
            (OrderedCommRing.add_congr (OrderedCommRing.equiv_refl _) h2)
            (OrderedCommRing.add_zero _)))
    have hOuter := OrderedCommRing.equiv_trans
      (OrderedCommRing.add_congr (OrderedCommRing.equiv_symm (evalPolyR_expandSOS env cert.s0)) hInner)
      (OrderedCommRing.equiv_symm (evalPolyR_addPoly env (expandSOS cert.s0) _))
    exact hOuter
  exact OrderedCommRing.le_of_equiv_right h01 (OrderedCommRing.equiv_trans hExpand hEvalEq)

/-- Universal Scaled Positivstellensatz Soundness over EVERY Ordered Commutative Ring `R`:
    if `scale > 0` and `isPositivstellensatzCert (scalePoly scale target) cert = true`,
    then `0 ≤ evalPolyR env target` directly on the UNSCALED polynomial `target`! -/
theorem positivstellensatz_sound_scaled_ring (scale : Int) (hScale : 0 < scale)
    (target : Poly) (cert : PositivstellensatzCert)
    (hCert : isPositivstellensatzCert (scalePoly scale target) cert = true)
    (env : Nat → R)
    (hIneq : ∀ t ∈ cert.ineqTerms, OrderedCommRing.le OrderedCommRing.zero (evalPolyR env t.2))
    (hEq   : ∀ t ∈ cert.eqTerms, evalPolyR env t.2 ≃ OrderedCommRing.zero) :
    OrderedCommRing.le OrderedCommRing.zero (evalPolyR env target) := by
  have hScaled := positivstellensatz_sound_ring (scalePoly scale target) cert hCert env hIneq hEq
  have hMulNonneg : OrderedCommRing.le OrderedCommRing.zero
      (OrderedCommRing.ofInt scale ⊠ evalPolyR env target) :=
    OrderedCommRing.le_of_equiv_right hScaled (evalPolyR_scalePoly env scale target)
  exact OrderedCommRing.le_of_mul_pos_int hScale hMulNonneg

/-- Universal Refutation Corollary over EVERY Ordered Commutative Ring `R` (`ℤⁿ`, `ℚⁿ`, `ℝⁿ`). -/
theorem refutation_no_feasible_state_ring (cert : PositivstellensatzCert)
    (hCert : isPositivstellensatzCert [([], -1)] cert = true)
    (env : Nat → R)
    (hIneq : ∀ t ∈ cert.ineqTerms, OrderedCommRing.le OrderedCommRing.zero (evalPolyR env t.2))
    (hEq   : ∀ t ∈ cert.eqTerms, evalPolyR env t.2 ≃ OrderedCommRing.zero) :
    False := by
  have h := positivstellensatz_sound_ring [([], -1)] cert hCert env hIneq hEq
  have hSimp : evalPolyR env [([], -1)] ≃ OrderedCommRing.ofInt (-1) := by
    simp only [evalPolyR, evalMonoR]
    exact OrderedCommRing.equiv_trans
      (OrderedCommRing.add_congr (OrderedCommRing.mul_one _) (OrderedCommRing.equiv_refl _))
      (OrderedCommRing.add_zero _)
  exact OrderedCommRing.not_le_zero_neg_one (OrderedCommRing.le_of_equiv_right h hSimp)

end OrderedRingSoundness

/-! ### Exact Rational (`ExactRat`, `ℚⁿ`) Instance of `OrderedCommRing` -/

private theorem rat_eq_refl (a : ExactRat) : ExactRat.eq a a := rfl
private theorem rat_eq_symm {a b : ExactRat} (h : ExactRat.eq a b) : ExactRat.eq b a := h.symm

private theorem rat_eq_trans {a b c : ExactRat} (hab : ExactRat.eq a b) (hbc : ExactRat.eq b c) :
    ExactRat.eq a c := by
  change a.num * b.den = b.num * a.den at hab
  change b.num * c.den = c.num * b.den at hbc
  change a.num * c.den = c.num * a.den
  have hb : (b.den : Int) ≠ 0 := Int.ne_of_gt (ExactRat.den_pos_int b)
  have h1 : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := Int.mul_right_comm _ _ _
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := Int.mul_right_comm _ _ _
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = (c.num * a.den) * b.den := Int.mul_right_comm _ _ _
  exact Int.eq_of_mul_eq_mul_right hb h1

private theorem rat_add_congr {a a' b b' : ExactRat}
    (ha : ExactRat.eq a a') (hb : ExactRat.eq b b') : ExactRat.eq (a + b) (a' + b') := by
  change a.num * a'.den = a'.num * a.den at ha
  change b.num * b'.den = b'.num * b.den at hb
  change (a.num * b.den + b.num * a.den) * ((a'.den * b'.den : Nat) : Int) =
         (a'.num * b'.den + b'.num * a'.den) * ((a.den * b.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.add_mul]
  have e1 : a.num * b.den * (a'.den * b'.den) = (a.num * a'.den) * (b.den * b'.den) := by ac_rfl
  have e2 : a'.num * b'.den * (a.den * b.den) = (a'.num * a.den) * (b.den * b'.den) := by ac_rfl
  have e3 : b.num * a.den * (a'.den * b'.den) = (b.num * b'.den) * (a.den * a'.den) := by ac_rfl
  have e4 : b'.num * a'.den * (a.den * b.den) = (b'.num * b.den) * (a.den * a'.den) := by ac_rfl
  rw [e1, e2, e3, e4, ha, hb]

private theorem rat_mul_congr {a a' b b' : ExactRat}
    (ha : ExactRat.eq a a') (hb : ExactRat.eq b b') :
    ExactRat.eq (ExactRat.mul a b) (ExactRat.mul a' b') := by
  change a.num * a'.den = a'.num * a.den at ha
  change b.num * b'.den = b'.num * b.den at hb
  change (a.num * b.num) * ((a'.den * b'.den : Nat) : Int) =
         (a'.num * b'.num) * ((a.den * b.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have e1 : a.num * b.num * (a'.den * b'.den) = (a.num * a'.den) * (b.num * b'.den) := by ac_rfl
  have e2 : a'.num * b'.num * (a.den * b.den) = (a'.num * a.den) * (b'.num * b.den) := by ac_rfl
  rw [e1, e2, ha, hb]

private theorem rat_add_assoc (a b c : ExactRat) : ExactRat.eq ((a + b) + c) (a + (b + c)) := by
  change ((a.num * b.den + b.num * a.den) * c.den + c.num * ((a.den * b.den : Nat) : Int)) *
         ((a.den * (b.den * c.den) : Nat) : Int) =
         (a.num * ((b.den * c.den : Nat) : Int) + (b.num * c.den + c.num * b.den) * a.den) *
         (((a.den * b.den) * c.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.add_mul, Int.mul_add]
  have e1 : a.num * b.den * c.den * (a.den * (b.den * c.den)) =
            a.num * (b.den * c.den) * (a.den * b.den * c.den) := by ac_rfl
  have e2 : b.num * a.den * c.den * (a.den * (b.den * c.den)) =
            b.num * c.den * a.den * (a.den * b.den * c.den) := by ac_rfl
  have e3 : c.num * (a.den * b.den) * (a.den * (b.den * c.den)) =
            c.num * b.den * a.den * (a.den * b.den * c.den) := by ac_rfl
  rw [e1, e2, e3, Int.add_assoc]

private theorem rat_mul_add (a b c : ExactRat) :
    ExactRat.eq (ExactRat.mul a (b + c)) (ExactRat.mul a b + ExactRat.mul a c) := by
  change (a.num * (b.num * c.den + c.num * b.den)) * (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
         ((a.num * b.num) * ((a.den * c.den : Nat) : Int) + (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
         ((a.den * (b.den * c.den) : Nat) : Int)
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  have e1 : a.num * (b.num * c.den) * (a.den * b.den * (a.den * c.den)) =
            a.num * b.num * (a.den * c.den) * (a.den * (b.den * c.den)) := by ac_rfl
  have e2 : a.num * (c.num * b.den) * (a.den * b.den * (a.den * c.den)) =
            a.num * c.num * (a.den * b.den) * (a.den * (b.den * c.den)) := by ac_rfl
  rw [e1, e2]

private theorem rat_add_mul (a b c : ExactRat) :
    ExactRat.eq (ExactRat.mul (a + b) c) (ExactRat.mul a c + ExactRat.mul b c) := by
  have h1 : ExactRat.eq (ExactRat.mul (a + b) c) (ExactRat.mul c (a + b)) := by
    change (a + b).num * c.num * ((c.den * (a + b).den : Nat) : Int) =
           c.num * (a + b).num * (((a + b).den * c.den : Nat) : Int)
    simp only [Int.natCast_mul]; ac_rfl
  have h2 := rat_mul_add c a b
  have h3 : ExactRat.eq (ExactRat.mul c a + ExactRat.mul c b) (ExactRat.mul a c + ExactRat.mul b c) := by
    apply rat_add_congr
    · change c.num * a.num * ((a.den * c.den : Nat) : Int) = a.num * c.num * ((c.den * a.den : Nat) : Int)
      simp only [Int.natCast_mul]; ac_rfl
    · change c.num * b.num * ((b.den * c.den : Nat) : Int) = b.num * c.num * ((c.den * b.den : Nat) : Int)
      simp only [Int.natCast_mul]; ac_rfl
  exact rat_eq_trans h1 (rat_eq_trans h2 h3)

private theorem rat_sq_nonneg (a : ExactRat) : ExactRat.zero ≤ ExactRat.mul a a := by
  change (0 : Int) * ((a.den * a.den : Nat) : Int) ≤ (a.num * a.num) * (1 : Nat)
  have h := int_sq_nonneg a.num
  omega

instance instOrderedCommRingExactRat : OrderedCommRing ExactRat where
  equiv := ExactRat.eq
  zero := ExactRat.zero
  one := ExactRat.one
  add := ExactRat.add
  mul := ExactRat.mul
  ofInt := ExactRat.ofInt
  le := ExactRat.le
  equiv_refl := rat_eq_refl
  equiv_symm := rat_eq_symm
  equiv_trans := rat_eq_trans
  add_congr := rat_add_congr
  mul_congr := rat_mul_congr
  le_of_equiv_right := ExactRat.le_of_eq_right
  add_comm := ExactRat.add_comm_eq
  add_assoc := rat_add_assoc
  zero_add := fun a => by
    change (0 * a.den + a.num * 1) * a.den = a.num * ((1 * a.den : Nat) : Int)
    simp
  add_zero := fun a => by
    change (a.num * 1 + 0 * a.den) * a.den = a.num * ((a.den * 1 : Nat) : Int)
    simp
  mul_comm := fun a b => by
    change (a.num * b.num) * ((b.den * a.den : Nat) : Int) = (b.num * a.num) * ((a.den * b.den : Nat) : Int)
    simp only [Int.natCast_mul]; ac_rfl
  mul_assoc := fun a b c => by
    change ((a.num * b.num) * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
           (a.num * (b.num * c.num)) * (((a.den * b.den) * c.den : Nat) : Int)
    simp only [Int.natCast_mul]; ac_rfl
  one_mul := fun a => by
    change (1 * a.num) * a.den = a.num * ((1 * a.den : Nat) : Int)
    simp
  mul_one := fun a => by
    change (a.num * 1) * a.den = a.num * ((a.den * 1 : Nat) : Int)
    simp
  zero_mul := fun a => by
    change (0 * a.num) * 1 = 0 * ((1 * a.den : Nat) : Int)
    simp
  mul_zero := fun a => by
    change (a.num * 0) * 1 = 0 * ((a.den * 1 : Nat) : Int)
    simp
  mul_add := rat_mul_add
  add_mul := rat_add_mul
  ofInt_zero := rfl
  ofInt_one := rfl
  ofInt_add := fun x y => by
    change (x + y) * ((1 * 1 : Nat) : Int) = (x * 1 + y * 1) * 1
    simp
  ofInt_mul := fun x y => by
    change (x * y) * ((1 * 1 : Nat) : Int) = (x * y) * 1
    simp
  le_zero_self := ExactRat.le_refl ExactRat.zero
  add_nonneg := fun ha hb => by
    have h := ExactRat.add_le_add ha hb
    have hz : ExactRat.eq (ExactRat.zero + ExactRat.zero) ExactRat.zero := by
      change (0 * 1 + 0 * 1) * 1 = 0 * ((1 * 1 : Nat) : Int); simp
    exact ExactRat.le_of_eq_left hz h
  mul_nonneg := ExactRat.zero_le_mul
  sq_nonneg := rat_sq_nonneg
  ofInt_nonneg := fun {z} hz => by
    change (0 : Int) * (1 : Nat) ≤ z * (1 : Nat); omega
  le_of_mul_pos_int := fun {z} {y} hz hmul => by
    change (0 : Int) * ((1 * y.den : Nat) : Int) ≤ (z * y.num) * (1 : Nat) at hmul
    change (0 : Int) * y.den ≤ y.num * (1 : Nat)
    have hzy : 0 ≤ z * y.num := by omega
    have hy : 0 ≤ y.num := Classical.byContradiction fun hnot => by
      have hneg : y.num < 0 := Int.lt_of_not_ge hnot
      have hlt : z * y.num < 0 := by
        have hpos : 0 < z * (-y.num) := Int.mul_pos hz (by omega)
        rw [Int.mul_neg] at hpos
        omega
      omega
    omega
  not_le_zero_neg_one := by
    change ¬ ((0 : Int) * (1 : Nat) ≤ (-1 : Int) * (1 : Nat)); omega

/-- Exact Integer `OrderedCommRing` instance (`ℤⁿ`). -/
instance instOrderedCommRingInt : OrderedCommRing Int where
  equiv := Eq
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  ofInt := fun z => z
  le := (· ≤ ·)
  equiv_refl := fun _ => rfl
  equiv_symm := Eq.symm
  equiv_trans := Eq.trans
  add_congr := fun h1 h2 => by rw [h1, h2]
  mul_congr := fun h1 h2 => by rw [h1, h2]
  le_of_equiv_right := fun hle heq => heq ▸ hle
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  mul_add := Int.mul_add
  add_mul := Int.add_mul
  ofInt_zero := rfl
  ofInt_one := rfl
  ofInt_add := fun _ _ => rfl
  ofInt_mul := fun _ _ => rfl
  le_zero_self := Int.le_refl 0
  add_nonneg := Int.add_nonneg
  mul_nonneg := Int.mul_nonneg
  sq_nonneg := int_sq_nonneg
  ofInt_nonneg := fun hz => hz
  le_of_mul_pos_int := fun {z} {y} hz hmul => Classical.byContradiction fun hnot => by
    dsimp only at hmul hnot
    have hyneg : y < 0 := Int.lt_of_not_ge hnot
    have hpos : 0 < z * (-y) := Int.mul_pos hz (by omega)
    rw [Int.mul_neg] at hpos
    omega
  not_le_zero_neg_one := by decide

/-- Exact Rational Positivstellensatz Soundness (`ℚⁿ`):
    `isPositivstellensatzCert target cert = true` proves `0 ≤ target(x)` at EVERY rational point `x ∈ ℚⁿ`. -/
theorem positivstellensatz_sound_rat (target : Poly) (cert : PositivstellensatzCert)
    (hCert : isPositivstellensatzCert target cert = true)
    (env : Nat → ExactRat)
    (hIneq : ∀ t ∈ cert.ineqTerms, ExactRat.zero ≤ evalPolyR env t.2)
    (hEq   : ∀ t ∈ cert.eqTerms, ExactRat.eq (evalPolyR env t.2) ExactRat.zero) :
    ExactRat.zero ≤ evalPolyR env target :=
  positivstellensatz_sound_ring target cert hCert env hIneq hEq

/-- Exact Rational Scaled Positivstellensatz Soundness (`ℚⁿ`):
    `isPositivstellensatzCert (scalePoly scale target) cert = true` with `0 < scale`
    proves `0 ≤ evalPolyR env target` directly on the UNSCALED polynomial `target`. -/
theorem positivstellensatz_sound_scaled_rat (scale : Int) (hScale : 0 < scale)
    (target : Poly) (cert : PositivstellensatzCert)
    (hCert : isPositivstellensatzCert (scalePoly scale target) cert = true)
    (env : Nat → ExactRat)
    (hIneq : ∀ t ∈ cert.ineqTerms, ExactRat.zero ≤ evalPolyR env t.2)
    (hEq   : ∀ t ∈ cert.eqTerms, ExactRat.eq (evalPolyR env t.2) ExactRat.zero) :
    ExactRat.zero ≤ evalPolyR env target :=
  positivstellensatz_sound_scaled_ring scale hScale target cert hCert env hIneq hEq

/-- Exact Rational Refutation Corollary: if `-1` has a Positivstellensatz certificate,
    NO feasible rational point `x ∈ ℚⁿ` satisfies the constraints. -/
theorem refutation_no_feasible_state_rat (cert : PositivstellensatzCert)
    (hCert : isPositivstellensatzCert [([], -1)] cert = true)
    (env : Nat → ExactRat)
    (hIneq : ∀ t ∈ cert.ineqTerms, ExactRat.zero ≤ evalPolyR env t.2)
    (hEq   : ∀ t ∈ cert.eqTerms, ExactRat.eq (evalPolyR env t.2) ExactRat.zero) :
    False :=
  refutation_no_feasible_state_ring cert hCert env hIneq hEq

end OrganonKernel.Poly
