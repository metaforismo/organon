/-
  OrganonKernel.Dimensions
  Compile-time dimensional analysis over the 7 SI base units (L, M, T, I, Θ, N, J).
  Zero external dependencies (Lean 4 Init only).
-/

namespace OrganonKernel

/-- Exponents of the 7 SI base dimensions: Length, Mass, Time, Electric Current,
    Thermodynamic Temperature, Amount of Substance, Luminous Intensity. -/
structure SIDim where
  L : Int := 0  -- Length (m)
  M : Int := 0  -- Mass (kg)
  T : Int := 0  -- Time (s)
  I : Int := 0  -- Electric current (A)
  Θ : Int := 0  -- Thermodynamic temperature (K)
  N : Int := 0  -- Amount of substance (mol)
  J : Int := 0  -- Luminous intensity (cd)
  deriving DecidableEq, Repr

namespace SIDim

def dimensionless : SIDim := {}
def length        : SIDim := { L := 1 }
def mass          : SIDim := { M := 1 }
def time          : SIDim := { T := 1 }
def current       : SIDim := { I := 1 }
def temperature   : SIDim := { Θ := 1 }
def amount        : SIDim := { N := 1 }
def luminosity    : SIDim := { J := 1 }
def area          : SIDim := { L := 2 }
def volume        : SIDim := { L := 3 }
def concentration : SIDim := { N := 1, L := -3 }
def reactionRate  : SIDim := { N := 1, L := -3, T := -1 }
def velocity      : SIDim := { L := 1, T := -1 }
def acceleration  : SIDim := { L := 1, T := -2 }
def force         : SIDim := { M := 1, L := 1, T := -2 }
def energy        : SIDim := { M := 1, L := 2, T := -2 }
def pressure      : SIDim := { M := 1, L := -1, T := -2 }
def diffusivity   : SIDim := { L := 2, T := -1 }
def frequency     : SIDim := { T := -1 }

def mul (a b : SIDim) : SIDim :=
  { L := a.L + b.L, M := a.M + b.M, T := a.T + b.T,
    I := a.I + b.I, Θ := a.Θ + b.Θ, N := a.N + b.N, J := a.J + b.J }

def div (a b : SIDim) : SIDim :=
  { L := a.L - b.L, M := a.M - b.M, T := a.T - b.T,
    I := a.I - b.I, Θ := a.Θ - b.Θ, N := a.N - b.N, J := a.J - b.J }

def pow (a : SIDim) (k : Int) : SIDim :=
  { L := a.L * k, M := a.M * k, T := a.T * k,
    I := a.I * k, Θ := a.Θ * k, N := a.N * k, J := a.J * k }

theorem mul_dimensionless_right (a : SIDim) : a.mul dimensionless = a := by
  cases a; simp [mul, dimensionless]

theorem div_self (a : SIDim) : a.div a = dimensionless := by
  cases a; simp [div, dimensionless]

end SIDim

/-- Dimensionally typed physical quantity: adding incompatible units is a compile error. -/
structure Qty (α : Type u) (d : SIDim) where
  val : α
  deriving Repr

namespace Qty

def add [Add α] {d : SIDim} (x y : Qty α d) : Qty α d := ⟨x.val + y.val⟩
def sub [Sub α] {d : SIDim} (x y : Qty α d) : Qty α d := ⟨x.val - y.val⟩
def mul [Mul α] {d₁ d₂ : SIDim} (x : Qty α d₁) (y : Qty α d₂) : Qty α (d₁.mul d₂) :=
  ⟨x.val * y.val⟩
def castDim {α : Type u} {d₁ d₂ : SIDim} (h : d₁ = d₂) (x : Qty α d₁) : Qty α d₂ :=
  h ▸ x

end Qty

end OrganonKernel
