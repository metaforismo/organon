/-
  OrganonKernel.ExactRat
  Exact rational arithmetic and closed rational intervals in pure Lean 4 Init.
  Zero external dependencies (Lean 4 Init only), exact rationals only.
-/

namespace OrganonKernel

/-- Exact rational number `num / den` with strictly positive denominator. -/
structure ExactRat where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving Repr

namespace ExactRat

def zero : ExactRat := ⟨0, 1, Nat.zero_lt_one⟩
def one  : ExactRat := ⟨1, 1, Nat.zero_lt_one⟩
def half : ExactRat := ⟨1, 2, by decide⟩
def ofInt (z : Int) : ExactRat := ⟨z, 1, Nat.zero_lt_one⟩

def add (a b : ExactRat) : ExactRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int),
   a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : ExactRat) : ExactRat :=
  ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : ExactRat) : ExactRat :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int),
   a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : ExactRat) : ExactRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

instance : Add ExactRat := ⟨add⟩
instance : Neg ExactRat := ⟨neg⟩
instance : Sub ExactRat := ⟨sub⟩
instance : Mul ExactRat := ⟨mul⟩

def eq (a b : ExactRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def le (a b : ExactRat) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def lt (a b : ExactRat) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

instance : LE ExactRat := ⟨le⟩
instance : LT ExactRat := ⟨lt⟩

instance (a b : ExactRat) : Decidable (eq a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

instance (a b : ExactRat) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance (a b : ExactRat) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

def min (a b : ExactRat) : ExactRat :=
  if a ≤ b then a else b

def max (a b : ExactRat) : ExactRat :=
  if a ≤ b then b else a

theorem den_pos_int (a : ExactRat) : (0 : Int) < (a.den : Int) :=
  Int.ofNat_pos.mpr a.den_pos

private theorem int_le_of_mul_le_mul_right {x y c : Int} (hc : 0 < c) (h : x * c ≤ y * c) :
    x ≤ y := by
  exact Classical.byContradiction fun hnot => by
    have hlt : y < x := Int.lt_of_not_ge hnot
    have hmul : y * c < x * c := Int.mul_lt_mul_of_pos_right hlt hc
    omega

private theorem int_lt_of_mul_lt_mul_right {x y c : Int} (hc : 0 < c) (h : x * c < y * c) :
    x < y := by
  exact Classical.byContradiction fun hnot => by
    have hle : y ≤ x := by omega
    have hmul : y * c ≤ x * c := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hc)
    omega

theorem le_refl (a : ExactRat) : a ≤ a := by
  change a.num * a.den ≤ a.num * a.den
  exact Int.le_refl _

theorem le_total (a b : ExactRat) : a ≤ b ∨ b ≤ a := by
  change a.num * b.den ≤ b.num * a.den ∨ b.num * a.den ≤ a.num * b.den
  omega

theorem not_le_of_lt {a b : ExactRat} (h : b < a) : ¬ (a ≤ b) := by
  change b.num * a.den < a.num * b.den at h
  change ¬ (a.num * b.den ≤ b.num * a.den)
  omega

theorem le_trans {a b c : ExactRat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  change a.num * b.den ≤ b.num * a.den at hab
  change b.num * c.den ≤ c.num * b.den at hbc
  change a.num * c.den ≤ c.num * a.den
  have hbd : (0 : Int) < b.den := den_pos_int b
  have hcd : (0 : Int) < c.den := den_pos_int c
  have had : (0 : Int) < a.den := den_pos_int a
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hcd)
  have h2 := Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt had)
  have e1 : a.num * c.den * b.den = a.num * b.den * c.den := Int.mul_right_comm _ _ _
  have e2 : b.num * a.den * c.den = b.num * c.den * a.den := Int.mul_right_comm _ _ _
  have e3 : c.num * b.den * a.den = c.num * a.den * b.den := Int.mul_right_comm _ _ _
  exact int_le_of_mul_le_mul_right hbd (by rw [e1, ← e3]; exact Int.le_trans h1 (by rw [e2]; exact h2))

theorem lt_of_le_of_lt {a b c : ExactRat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  change a.num * b.den ≤ b.num * a.den at hab
  change b.num * c.den < c.num * b.den at hbc
  change a.num * c.den < c.num * a.den
  have hbd : (0 : Int) < b.den := den_pos_int b
  have hcd : (0 : Int) < c.den := den_pos_int c
  have had : (0 : Int) < a.den := den_pos_int a
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hcd)
  have h2 := Int.mul_lt_mul_of_pos_right hbc had
  have e1 : a.num * c.den * b.den = a.num * b.den * c.den := Int.mul_right_comm _ _ _
  have e2 : b.num * a.den * c.den = b.num * c.den * a.den := Int.mul_right_comm _ _ _
  have e3 : c.num * b.den * a.den = c.num * a.den * b.den := Int.mul_right_comm _ _ _
  exact int_lt_of_mul_lt_mul_right hbd (by rw [e1, ← e3]; exact Int.lt_of_le_of_lt h1 (by rw [e2]; exact h2))

theorem le_of_eq_left {a b c : ExactRat} (hab : eq a b) (hac : a ≤ c) : b ≤ c := by
  change a.num * b.den = b.num * a.den at hab
  change a.num * c.den ≤ c.num * a.den at hac
  change b.num * c.den ≤ c.num * b.den
  have ha : (0 : Int) < a.den := den_pos_int a
  have hb : (0 : Int) < b.den := den_pos_int b
  have h1 := Int.mul_le_mul_of_nonneg_right hac (Int.le_of_lt hb)
  have hL : (b.num * c.den) * a.den = (a.num * c.den) * b.den := by
    calc (b.num * c.den) * a.den
        = (b.num * a.den) * c.den := Int.mul_right_comm _ _ _
      _ = (a.num * b.den) * c.den := by rw [← hab]
      _ = (a.num * c.den) * b.den := Int.mul_right_comm _ _ _
  have hR : (c.num * b.den) * a.den = (c.num * a.den) * b.den := Int.mul_right_comm _ _ _
  exact int_le_of_mul_le_mul_right ha (by rw [hL, hR]; exact h1)

theorem le_of_eq_right {a b c : ExactRat} (hab : a ≤ b) (hbc : eq b c) : a ≤ c := by
  change a.num * b.den ≤ b.num * a.den at hab
  change b.num * c.den = c.num * b.den at hbc
  change a.num * c.den ≤ c.num * a.den
  have hb : (0 : Int) < b.den := den_pos_int b
  have hc : (0 : Int) < c.den := den_pos_int c
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have hL : (a.num * c.den) * b.den = (a.num * b.den) * c.den := Int.mul_right_comm _ _ _
  have hR : (c.num * a.den) * b.den = (b.num * a.den) * c.den := by
    calc (c.num * a.den) * b.den
        = (c.num * b.den) * a.den := Int.mul_right_comm _ _ _
      _ = (b.num * c.den) * a.den := by rw [← hbc]
      _ = (b.num * a.den) * c.den := Int.mul_right_comm _ _ _
  exact int_le_of_mul_le_mul_right hb (by rw [hL, hR]; exact h1)

theorem add_le_add {a b c d : ExactRat} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  change a.num * b.den ≤ b.num * a.den at hab
  change c.num * d.den ≤ d.num * c.den at hcd
  change (a.num * c.den + c.num * a.den) * ((b.den * d.den : Nat) : Int) ≤
         (b.num * d.den + d.num * b.den) * ((a.den * c.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.add_mul]
  have hcd_pos : (0 : Int) < (c.den : Int) * (d.den : Int) :=
    Int.mul_pos (den_pos_int c) (den_pos_int d)
  have hab_pos : (0 : Int) < (a.den : Int) * (b.den : Int) :=
    Int.mul_pos (den_pos_int a) (den_pos_int b)
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hcd_pos)
  have h2 := Int.mul_le_mul_of_nonneg_right hcd (Int.le_of_lt hab_pos)
  have e1 : a.num * c.den * (b.den * d.den) = (a.num * b.den) * (c.den * d.den) := by
    rw [Int.mul_assoc, Int.mul_left_comm (c.den : Int), ← Int.mul_assoc]
  have e2 : b.num * d.den * (a.den * c.den) = (b.num * a.den) * (c.den * d.den) := by
    rw [Int.mul_assoc, Int.mul_left_comm (d.den : Int), ← Int.mul_assoc,
        Int.mul_comm (d.den : Int) (c.den : Int)]
  have e3 : c.num * a.den * (b.den * d.den) = (c.num * d.den) * (a.den * b.den) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (d.den : Int),
        Int.mul_left_comm (a.den : Int), ← Int.mul_assoc]
  have e4 : d.num * b.den * (a.den * c.den) = (d.num * c.den) * (a.den * b.den) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int),
        Int.mul_left_comm (b.den : Int), ← Int.mul_assoc,
        Int.mul_comm (b.den : Int) (a.den : Int)]
  rw [e1, e2, e3, e4]
  omega

theorem add_comm_eq (a b : ExactRat) : eq (a + b) (b + a) := by
  change (a.num * b.den + b.num * a.den) * ((b.den * a.den : Nat) : Int) =
         (b.num * a.den + a.num * b.den) * ((a.den * b.den : Nat) : Int)
  simp only [Int.natCast_mul]
  rw [Int.add_comm (a.num * b.den), Int.mul_comm (b.den : Int) (a.den : Int)]

theorem sub_add_sub_eq (x y z : ExactRat) : eq ((x - y) + (y - z)) (x - z) := by
  change ((x.num * y.den - y.num * x.den) * ((y.den * z.den : Nat) : Int) +
          (y.num * z.den - z.num * y.den) * ((x.den * y.den : Nat) : Int)) *
         ((x.den * z.den : Nat) : Int) =
         (x.num * z.den - z.num * x.den) * (((x.den * y.den) * (y.den * z.den) : Nat) : Int)
  simp only [Int.natCast_mul]
  have hmid : (y.num * x.den) * ((y.den : Int) * z.den) =
              (y.num * z.den) * ((x.den : Int) * y.den) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (y.den : Int) (z.den : Int),
        Int.mul_left_comm (x.den : Int) (z.den : Int)]
  have h1 : (x.num * y.den) * ((y.den : Int) * z.den) =
            (x.num * z.den) * ((y.den : Int) * y.den) := by
    rw [Int.mul_assoc, Int.mul_comm (y.den : Int) (z.den : Int),
        Int.mul_left_comm (y.den : Int) (z.den : Int), ← Int.mul_assoc]
  have h2 : (z.num * y.den) * ((x.den : Int) * y.den) =
            (z.num * x.den) * ((y.den : Int) * y.den) := by
    rw [Int.mul_assoc, Int.mul_left_comm (y.den : Int) (x.den : Int), ← Int.mul_assoc]
  have htel :
      (x.num * y.den - y.num * x.den) * ((y.den : Int) * z.den) +
      (y.num * z.den - z.num * y.den) * ((x.den : Int) * y.den) =
      (x.num * z.den - z.num * x.den) * ((y.den : Int) * y.den) := by
    rw [Int.sub_mul, Int.sub_mul, hmid, h1, h2]
    have hlin :
        ((x.num * z.den) * ((y.den : Int) * y.den) - (y.num * z.den) * ((x.den : Int) * y.den)) +
        ((y.num * z.den) * ((x.den : Int) * y.den) - (z.num * x.den) * ((y.den : Int) * y.den)) =
        (x.num * z.den) * ((y.den : Int) * y.den) - (z.num * x.den) * ((y.den : Int) * y.den) := by
      omega
    rw [hlin, ← Int.sub_mul]
  rw [htel, Int.mul_assoc]
  have hden : ((y.den : Int) * y.den) * ((x.den : Int) * z.den) =
              ((x.den : Int) * y.den) * ((y.den : Int) * z.den) := by
    rw [Int.mul_assoc, Int.mul_left_comm (y.den : Int) (x.den : Int),
        ← Int.mul_assoc, Int.mul_comm (y.den : Int) (x.den : Int), Int.mul_assoc]
  rw [hden]

/-- Exact distance predicate `|x - y| ≤ eps`. -/
def distLe (x y eps : ExactRat) : Prop :=
  (x - y ≤ eps) ∧ (y - x ≤ eps)

/-- Exact triangle inequality for composing scientific approximation error bounds. -/
theorem distLe_trans {x y z e₁ e₂ : ExactRat}
    (h1 : distLe x y e₁) (h2 : distLe y z e₂) :
    distLe x z (e₁ + e₂) := by
  constructor
  · exact le_of_eq_left (sub_add_sub_eq x y z) (add_le_add h1.1 h2.1)
  · have hsum := add_le_add h2.2 h1.2
    have hzx : z - x ≤ e₂ + e₁ := le_of_eq_left (sub_add_sub_eq z y x) hsum
    exact le_of_eq_right hzx (add_comm_eq e₂ e₁)

theorem min_le_left (a b : ExactRat) : min a b ≤ a := by
  unfold min
  by_cases h : a ≤ b
  · simp [h, le_refl]
  · simp only [h, ↓reduceIte]
    rcases le_total a b with h1 | h2
    · exact absurd h1 h
    · exact h2

theorem min_le_right (a b : ExactRat) : min a b ≤ b := by
  unfold min
  by_cases h : a ≤ b
  · simp [h]
  · simp [h, le_refl]

theorem left_le_max (a b : ExactRat) : a ≤ max a b := by
  unfold max
  by_cases h : a ≤ b
  · simp [h]
  · simp [h, le_refl]

theorem right_le_max (a b : ExactRat) : b ≤ max a b := by
  unfold max
  by_cases h : a ≤ b
  · simp [h, le_refl]
  · simp only [h, ↓reduceIte]
    rcases le_total a b with h1 | h2
    · exact absurd h1 h
    · exact h2

theorem mul_le_mul_of_nonneg_left {c a b : ExactRat}
    (hc : zero ≤ c) (hab : a ≤ b) : mul c a ≤ mul c b := by
  change (0 : Int) * c.den ≤ c.num * (1 : Nat) at hc
  have hc_num : 0 ≤ c.num := by omega
  change a.num * b.den ≤ b.num * a.den at hab
  change (c.num * a.num) * ((c.den * b.den : Nat) : Int) ≤
         (c.num * b.num) * ((c.den * a.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have hfac : 0 ≤ c.num * (c.den : Int) :=
    Int.mul_nonneg hc_num (Int.le_of_lt (den_pos_int c))
  have hmul := Int.mul_le_mul_of_nonneg_left hab hfac
  have eL : (c.num * a.num) * ((c.den : Int) * b.den) = (c.num * c.den) * (a.num * b.den) := by
    rw [Int.mul_assoc, Int.mul_left_comm a.num, ← Int.mul_assoc]
  have eR : (c.num * b.num) * ((c.den : Int) * a.den) = (c.num * c.den) * (b.num * a.den) := by
    rw [Int.mul_assoc, Int.mul_left_comm b.num, ← Int.mul_assoc]
  rw [eL, eR]
  exact hmul

theorem mul_le_mul_of_nonneg_right {a b c : ExactRat}
    (hab : a ≤ b) (hc : zero ≤ c) : mul a c ≤ mul b c := by
  change (0 : Int) * c.den ≤ c.num * (1 : Nat) at hc
  have hc_num : 0 ≤ c.num := by omega
  change a.num * b.den ≤ b.num * a.den at hab
  change (a.num * c.num) * ((b.den * c.den : Nat) : Int) ≤
         (b.num * c.num) * ((a.den * c.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have hfac : 0 ≤ c.num * (c.den : Int) :=
    Int.mul_nonneg hc_num (Int.le_of_lt (den_pos_int c))
  have hmul := Int.mul_le_mul_of_nonneg_right hab hfac
  have eL : (a.num * c.num) * ((b.den : Int) * c.den) = (a.num * b.den) * (c.num * c.den) := by
    rw [Int.mul_assoc, Int.mul_left_comm c.num, ← Int.mul_assoc]
  have eR : (b.num * c.num) * ((a.den : Int) * c.den) = (b.num * a.den) * (c.num * c.den) := by
    rw [Int.mul_assoc, Int.mul_left_comm c.num, ← Int.mul_assoc]
  rw [eL, eR]
  exact hmul

theorem mul_le_mul_of_nonpos_left {c a b : ExactRat}
    (hc : c ≤ zero) (hab : a ≤ b) : mul c b ≤ mul c a := by
  change c.num * (1 : Nat) ≤ (0 : Int) * c.den at hc
  have hneg : 0 ≤ (-c.num) * (c.den : Int) :=
    Int.mul_nonneg (by omega) (Int.le_of_lt (den_pos_int c))
  change a.num * b.den ≤ b.num * a.den at hab
  change (c.num * b.num) * ((c.den * a.den : Nat) : Int) ≤
         (c.num * a.num) * ((c.den * b.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have hmul := Int.mul_le_mul_of_nonneg_left hab hneg
  have hflip : (c.num * c.den) * (b.num * a.den) ≤ (c.num * c.den) * (a.num * b.den) := by
    rw [Int.neg_mul, Int.neg_mul, Int.neg_mul] at hmul
    omega
  have eL : (c.num * b.num) * ((c.den : Int) * a.den) = (c.num * c.den) * (b.num * a.den) := by
    rw [Int.mul_assoc, Int.mul_left_comm b.num, ← Int.mul_assoc]
  have eR : (c.num * a.num) * ((c.den : Int) * b.den) = (c.num * c.den) * (a.num * b.den) := by
    rw [Int.mul_assoc, Int.mul_left_comm a.num, ← Int.mul_assoc]
  rw [eL, eR]
  exact hflip

theorem mul_le_mul_of_nonpos_right {a b c : ExactRat}
    (hab : a ≤ b) (hc : c ≤ zero) : mul b c ≤ mul a c := by
  change c.num * (1 : Nat) ≤ (0 : Int) * c.den at hc
  have hneg : 0 ≤ (-c.num) * (c.den : Int) :=
    Int.mul_nonneg (by omega) (Int.le_of_lt (den_pos_int c))
  change a.num * b.den ≤ b.num * a.den at hab
  change (b.num * c.num) * ((a.den * c.den : Nat) : Int) ≤
         (a.num * c.num) * ((b.den * c.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have hmul := Int.mul_le_mul_of_nonneg_right hab hneg
  have hflip : (b.num * a.den) * (c.num * c.den) ≤ (a.num * b.den) * (c.num * c.den) := by
    rw [Int.neg_mul, Int.mul_neg, Int.mul_neg] at hmul
    omega
  have eL : (b.num * c.num) * ((a.den : Int) * c.den) = (b.num * a.den) * (c.num * c.den) := by
    rw [Int.mul_assoc, Int.mul_left_comm c.num, ← Int.mul_assoc]
  have eR : (a.num * c.num) * ((b.den : Int) * c.den) = (a.num * b.den) * (c.num * c.den) := by
    rw [Int.mul_assoc, Int.mul_left_comm c.num, ← Int.mul_assoc]
  rw [eL, eR]
  exact hflip

theorem zero_le_mul {a b : ExactRat} (ha : zero ≤ a) (hb : zero ≤ b) :
    zero ≤ mul a b := by
  change (0 : Int) * a.den ≤ a.num * (1 : Nat) at ha
  change (0 : Int) * b.den ≤ b.num * (1 : Nat) at hb
  change (0 : Int) * ((a.den * b.den : Nat) : Int) ≤ (a.num * b.num) * (1 : Nat)
  have h := Int.mul_nonneg (by omega : 0 ≤ a.num) (by omega : 0 ≤ b.num)
  omega

theorem mul_le_zero_of_nonneg_nonpos {a b : ExactRat}
    (ha : zero ≤ a) (hb : b ≤ zero) : mul a b ≤ zero := by
  change (0 : Int) * a.den ≤ a.num * (1 : Nat) at ha
  change b.num * (1 : Nat) ≤ (0 : Int) * b.den at hb
  change (a.num * b.num) * (1 : Nat) ≤ (0 : Int) * ((a.den * b.den : Nat) : Int)
  have h := Int.mul_nonneg (by omega : 0 ≤ a.num) (by omega : 0 ≤ -b.num)
  rw [Int.mul_neg] at h
  omega

theorem le_of_lt {a b : ExactRat} (h : a < b) : a ≤ b := by
  change a.num * b.den < b.num * a.den at h
  change a.num * b.den ≤ b.num * a.den
  omega

theorem lt_of_lt_of_le {a b c : ExactRat} (hab : a < b) (hbc : b ≤ c) : a < c := by
  change a.num * b.den < b.num * a.den at hab
  change b.num * c.den ≤ c.num * b.den at hbc
  change a.num * c.den < c.num * a.den
  have hbd : (0 : Int) < b.den := den_pos_int b
  have hcd : (0 : Int) < c.den := den_pos_int c
  have had : (0 : Int) < a.den := den_pos_int a
  have h1 := Int.mul_lt_mul_of_pos_right hab hcd
  have h2 := Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt had)
  have e1 : a.num * c.den * b.den = a.num * b.den * c.den := Int.mul_right_comm _ _ _
  have e2 : b.num * a.den * c.den = b.num * c.den * a.den := Int.mul_right_comm _ _ _
  have e3 : c.num * b.den * a.den = c.num * a.den * b.den := Int.mul_right_comm _ _ _
  exact int_lt_of_mul_lt_mul_right hbd (by rw [e1, ← e3]; exact Int.lt_of_lt_of_le h1 (by rw [e2]; exact h2))

theorem sub_le_sub {a b c d : ExactRat} (hab : a ≤ b) (hdc : d ≤ c) : a - c ≤ b - d := by
  change a.num * b.den ≤ b.num * a.den at hab
  change d.num * c.den ≤ c.num * d.den at hdc
  change (a.num * c.den - c.num * a.den) * ((b.den * d.den : Nat) : Int) ≤
         (b.num * d.den - d.num * b.den) * ((a.den * c.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.sub_mul]
  have hcd_pos : (0 : Int) < (c.den : Int) * (d.den : Int) :=
    Int.mul_pos (den_pos_int c) (den_pos_int d)
  have hab_pos : (0 : Int) < (a.den : Int) * (b.den : Int) :=
    Int.mul_pos (den_pos_int a) (den_pos_int b)
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hcd_pos)
  have h2 := Int.mul_le_mul_of_nonneg_right hdc (Int.le_of_lt hab_pos)
  have e1 : a.num * c.den * (b.den * d.den) = (a.num * b.den) * (c.den * d.den) := by
    rw [Int.mul_assoc, Int.mul_left_comm (c.den : Int), ← Int.mul_assoc]
  have e2 : b.num * d.den * (a.den * c.den) = (b.num * a.den) * (c.den * d.den) := by
    rw [Int.mul_assoc, Int.mul_left_comm (d.den : Int), ← Int.mul_assoc,
        Int.mul_comm (d.den : Int) (c.den : Int)]
  have e3 : c.num * a.den * (b.den * d.den) = (c.num * d.den) * (a.den * b.den) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (d.den : Int),
        Int.mul_left_comm (a.den : Int), ← Int.mul_assoc]
  have e4 : d.num * b.den * (a.den * c.den) = (d.num * c.den) * (a.den * b.den) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int),
        Int.mul_left_comm (b.den : Int), ← Int.mul_assoc,
        Int.mul_comm (b.den : Int) (a.den : Int)]
  rw [e1, e2, e3, e4]
  omega

theorem le_add_of_sub_le {a b c : ExactRat} (h : a - b ≤ c) : a ≤ b + c := by
  change (a.num * b.den - b.num * a.den) * c.den ≤ c.num * ((a.den * b.den : Nat) : Int) at h
  change a.num * ((b.den * c.den : Nat) : Int) ≤ (b.num * c.den + c.num * b.den) * a.den
  simp only [Int.natCast_mul, Int.sub_mul, Int.add_mul] at h ⊢
  have e1 : a.num * (b.den * c.den) = a.num * b.den * c.den := (Int.mul_assoc _ _ _).symm
  have e2 : b.num * c.den * a.den = b.num * a.den * c.den := Int.mul_right_comm _ _ _
  have e3 : c.num * b.den * a.den = c.num * (a.den * b.den) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int)]
  rw [e1, e2, e3]
  omega

theorem sub_le_of_le_add {a b c : ExactRat} (h : a ≤ b + c) : a - c ≤ b := by
  change a.num * ((b.den * c.den : Nat) : Int) ≤ (b.num * c.den + c.num * b.den) * a.den at h
  change (a.num * c.den - c.num * a.den) * b.den ≤ b.num * ((a.den * c.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.sub_mul, Int.add_mul] at h ⊢
  have e1 : a.num * c.den * b.den = a.num * (b.den * c.den) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int)]
  have e2 : c.num * a.den * b.den = c.num * b.den * a.den := Int.mul_right_comm _ _ _
  have e3 : b.num * (a.den * c.den) = b.num * c.den * a.den := by
    rw [Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  rw [e1, e2, e3]
  omega

/-- Exact absolute value on `ExactRat`. -/
def abs (a : ExactRat) : ExactRat :=
  if zero ≤ a then a else neg a

theorem zero_le_abs (a : ExactRat) : zero ≤ abs a := by
  unfold abs
  by_cases h : zero ≤ a
  · simp [h]
  · simp only [h, ↓reduceIte]
    change ¬ ((0 : Int) * a.den ≤ a.num * (1 : Nat)) at h
    change (0 : Int) * a.den ≤ (-a.num) * (1 : Nat)
    omega

theorem abs_le_of_bounds {a b : ExactRat} (hlo : neg b ≤ a) (hhi : a ≤ b) : abs a ≤ b := by
  unfold abs
  by_cases h : zero ≤ a
  · simp [h, hhi]
  · simp only [h, ↓reduceIte]
    change (-b.num) * a.den ≤ a.num * b.den at hlo
    change (-a.num) * b.den ≤ b.num * a.den
    rw [Int.neg_mul] at hlo ⊢
    omega

/-- Exact reciprocal for strictly positive rationals (`0 < a`). -/
def invPos (a : ExactRat) (ha : zero < a) : ExactRat :=
  ⟨(a.den : Int), a.num.toNat, by
    change (0 : Int) * a.den < a.num * (1 : Nat) at ha
    omega⟩

theorem invPos_antitone {a b : ExactRat} (ha : zero < a) (hb : zero < b) (hab : a ≤ b) :
    invPos b hb ≤ invPos a ha := by
  change (0 : Int) * a.den < a.num * (1 : Nat) at ha
  change (0 : Int) * b.den < b.num * (1 : Nat) at hb
  change a.num * b.den ≤ b.num * a.den at hab
  change (b.den : Int) * (a.num.toNat : Int) ≤ (a.den : Int) * (b.num.toNat : Int)
  have haNat : (a.num.toNat : Int) = a.num := Int.toNat_of_nonneg (by omega)
  have hbNat : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (by omega)
  rw [haNat, hbNat, Int.mul_comm (b.den : Int) a.num, Int.mul_comm (a.den : Int) b.num]
  exact hab

/-- Exact reciprocal for strictly negative rationals (`a < 0`). -/
def invNeg (a : ExactRat) (ha : a < zero) : ExactRat :=
  ⟨-(a.den : Int), (-a.num).toNat, by
    change a.num * (1 : Nat) < (0 : Int) * a.den at ha
    omega⟩

theorem invNeg_antitone {a b : ExactRat} (ha : a < zero) (hb : b < zero) (hab : a ≤ b) :
    invNeg b hb ≤ invNeg a ha := by
  change a.num * (1 : Nat) < (0 : Int) * a.den at ha
  change b.num * (1 : Nat) < (0 : Int) * b.den at hb
  change a.num * b.den ≤ b.num * a.den at hab
  change (-(b.den : Int)) * ((-a.num).toNat : Int) ≤ (-(a.den : Int)) * ((-b.num).toNat : Int)
  have haNat : ((-a.num).toNat : Int) = -a.num := Int.toNat_of_nonneg (by omega)
  have hbNat : ((-b.num).toNat : Int) = -b.num := Int.toNat_of_nonneg (by omega)
  rw [haNat, hbNat, Int.neg_mul_neg, Int.neg_mul_neg,
      Int.mul_comm (b.den : Int) a.num, Int.mul_comm (a.den : Int) b.num]
  exact hab

def divPos (x y : ExactRat) (hy : zero < y) : ExactRat := mul x (invPos y hy)
def divNeg (x y : ExactRat) (hy : y < zero) : ExactRat := mul x (invNeg y hy)

end ExactRat

/-- Closed exact rational interval `[lo, hi]` with proof of `lo ≤ hi`. -/
structure IntervalQ where
  lo : ExactRat
  hi : ExactRat
  valid : lo ≤ hi
  deriving Repr

namespace IntervalQ

def contains (I : IntervalQ) (x : ExactRat) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

def disjoint (A B : IntervalQ) : Prop :=
  A.hi < B.lo ∨ B.hi < A.lo

instance (A B : IntervalQ) : Decidable (disjoint A B) :=
  inferInstanceAs (Decidable (A.hi < B.lo ∨ B.hi < A.lo))

def subset (A B : IntervalQ) : Prop :=
  B.lo ≤ A.lo ∧ A.hi ≤ B.hi

instance (A B : IntervalQ) : Decidable (subset A B) :=
  inferInstanceAs (Decidable (B.lo ≤ A.lo ∧ A.hi ≤ B.hi))

theorem subset_contains {A B : IntervalQ} {x : ExactRat}
    (hSub : subset A B) (hx : A.contains x) : B.contains x :=
  ⟨ExactRat.le_trans hSub.1 hx.1, ExactRat.le_trans hx.2 hSub.2⟩

/-- Disjoint intervals share no rational point. -/
theorem not_both_contains {A B : IntervalQ} {x : ExactRat}
    (hDisj : disjoint A B) (hA : A.contains x) (hB : B.contains x) : False := by
  rcases hDisj with h1 | h2
  · exact ExactRat.not_le_of_lt (ExactRat.lt_of_le_of_lt hA.2 h1) hB.1
  · exact ExactRat.not_le_of_lt (ExactRat.lt_of_le_of_lt hB.2 h2) hA.1

end IntervalQ

end OrganonKernel
