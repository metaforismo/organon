/-
  OrganonDemos.PhysicsPicardODE
  Demo 2c — Physics/Biology (Certified Coupled Nonlinear ODE Trajectory + δ-Calibrated Falsification):
    Certifies a 3-step coupled nonlinear predator-prey / biochemical oscillator ODE:
      dx/dt = x - x·y
      dy/dt = x·y - y
    starting from box Y₀ = ([1/2, 1/2], [1/2, 1/2]) with step h = 1/10,
    using ZERO external oracles (`OrganonKernel.Dynamics.PicardNonlinear`) and
    dyadic/compact rational enclosures between steps.
    Then demonstrates δ-calibrated empirical falsification (δ = 1/100) when a measured
    confidence interval falls disjointly outside the certified trajectory enclosure.
-/

import OrganonKernel.Dynamics.PicardNonlinear
import OrganonKernel.Regime

namespace OrganonDemos.PhysicsPicardODE

open OrganonKernel
open OrganonKernel.Dynamics
open OrganonKernel.Dynamics.IntervalArith

def mkQ (n : Int) (d : Nat) (h : 0 < d := by decide) : ExactRat := ⟨n, d, h⟩

def mkI (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat)
    (h1 : 0 < d1 := by decide) (h2 : 0 < d2 := by decide)
    (hv : mkQ n1 d1 h1 ≤ mkQ n2 d2 h2 := by decide) : IntervalQ :=
  ⟨mkQ n1 d1 h1, mkQ n2 d2 h2, hv⟩

/-- Coupled nonlinear Lotka-Volterra vector field in `ℚ[x_0, x_1]`:
      f₀(x, y) = x - x·y
      f₁(x, y) = x·y - y -/
def lvRhs : List PolyQ :=
  [ [([(0, 1)], mkQ 1 1), ([(0, 1), (1, 1)], mkQ (-1) 1)]
  , [([(0, 1), (1, 1)], mkQ 1 1), ([(1, 1)], mkQ (-1) 1)]
  ]

def stepH : ExactRat := mkQ 1 10

/-- Step 1: t ∈ [0, 0.1], Y₀ = ([0.5, 0.5], [0.5, 0.5]). -/
def step1 : CoupledPicardStep :=
  { yStart     := [mkI 1 2 1 2,         mkI 1 2 1 2]
  , aprioriBox := [mkI 49 100 27 50,    mkI 23 50 51 100]
  , yEnd       := [mkI 13 25 27 50,     mkI 47 100 49 100]
  , h          := stepH
  , hh         := by decide }

/-- Step 2: t ∈ [0.1, 0.2], continuing from `step1.yEnd` with compact outward-rounded endpoints. -/
def step2 : CoupledPicardStep :=
  { yStart     := [mkI 13 25 27 50,     mkI 47 100 49 100]
  , aprioriBox := [mkI 51 100 29 50,    mkI 43 100 1 2]
  , yEnd       := [mkI 27 50 29 50,     mkI 11 25 12 25]
  , h          := stepH
  , hh         := by decide }

/-- Step 3: t ∈ [0.2, 0.3], continuing from `step2.yEnd` (denominator bounded at 100). -/
def step3 : CoupledPicardStep :=
  { yStart     := [mkI 27 50 29 50,     mkI 11 25 12 25]
  , aprioriBox := [mkI 53 100 63 100,   mkI 2 5 49 100]
  , yEnd       := [mkI 14 25 63 100,    mkI 41 100 12 25]
  , h          := stepH
  , hh         := by decide }

def lvTrajectory : List CoupledPicardStep := [step1, step2, step3]

/-- Machine-checked nonlinear coupled trajectory certification (zero external oracle, `by decide`). -/
theorem lv_trajectory_certified :
    isCoupledTrajectoryCert lvRhs lvTrajectory = true := by
  decide

/-- Extract soundness of every individual step directly from the trajectory theorem. -/
theorem lv_step1_certified : isCoupledStepCert lvRhs step1 = true :=
  coupledTrajectory_all_steps_sound lvRhs lvTrajectory lv_trajectory_certified step1 (by simp [lvTrajectory])

/-- At t = 0.3, the certified enclosure for x(0.3) is `[14/25, 63/100] = [0.56, 0.63]`.
    Suppose a calibrated lab sensor (risk δ = 1/100) measures x(0.3) ∈ [85/100, 90/100]. -/
def predictedXAt03 : IntervalQ := mkI 14 25 63 100
def observedXAt03  : IntervalQ := mkI 85 100 90 100

theorem trajectory_disjoint_from_observation :
    predictedXAt03.disjoint observedXAt03 := by
  decide

/-- End-to-end calibrated falsification theorem at δ = 0.01:
    under any probability space where the sensor misses the true state with prob ≤ 1/100,
    the joint event (model regime holds ∧ observed data disjoint from prediction) has prob ≤ 1/100. -/
theorem lv_calibrated_falsification
    {S Ω : Type} {R : Regime S}
    (P : ProbSpace Ω)
    (obs : S → ExactRat)
    (hSound : ∀ s, R.holds s → predictedXAt03.contains (obs s))
    (trueState : Ω → S)
    (measuredCI : Ω → IntervalQ)
    (hCal : P.prob (fun ω => ¬ (measuredCI ω).contains (obs (trueState ω))) ≤ mkQ 1 100) :
    P.prob (fun ω => R.holds (trueState ω) ∧ predictedXAt03.disjoint (measuredCI ω)) ≤ mkQ 1 100 :=
  calibrated_empirical_falsification P
    { observable := obs, bound := predictedXAt03, sound := hSound }
    trueState measuredCI (mkQ 1 100) hCal

end OrganonDemos.PhysicsPicardODE
