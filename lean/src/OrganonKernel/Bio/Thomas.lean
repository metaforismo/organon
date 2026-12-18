/-
  OrganonKernel.Bio.Thomas
  O(|E|) kernel checker for Thomas's Rules via Tarjan SCC rank + Harary 2-coloring:
    - `no_negative_directed_cycle`: certifies absence of negative feedback cycles (oscillations impossible)
    - `no_nonempty_cycle_of_dag`  : certifies DAG (neither oscillations nor multistationarity)
  Zero external dependencies (Lean 4 Init only).
-/

import OrganonKernel.Data.NatBST

namespace OrganonKernel.Bio

open OrganonKernel.Data

inductive EdgeSign where
  | pos
  | neg
  deriving DecidableEq, Repr

structure SignedEdge where
  src : Nat
  dst : Nat
  sign : EdgeSign
  deriving DecidableEq, Repr

/-- Cumulative parity sign of a directed path (`true` = positive / even negatives, `false` = negative). -/
def pathSign : List SignedEdge → Bool
  | [] => true
  | e :: es =>
    match e.sign with
    | .pos => pathSign es
    | .neg => !(pathSign es)

/-- Valid directed path in the signed interaction graph. -/
inductive ValidPath (edges : List SignedEdge) : Nat → Nat → List SignedEdge → Prop where
  | nil (u : Nat) : ValidPath edges u u []
  | cons {u v w : Nat} {e : SignedEdge} {es : List SignedEdge} :
      e ∈ edges → e.src = u → e.dst = v →
      ValidPath edges v w es → ValidPath edges u w (e :: es)

/-- Harary/SCC edge certificate predicate. -/
def edgeValidHarary (rank : Nat → Nat) (color : Nat → Bool) (e : SignedEdge) : Bool :=
  if rank e.src < rank e.dst then true
  else if rank e.src == rank e.dst then
    match e.sign with
    | .pos => color e.src == color e.dst
    | .neg => color e.src != color e.dst
  else false

def isNoNegCycleCert (edges : List SignedEdge)
    (rankTree : NatBST Nat) (colorTree : NatBST Bool) : Bool :=
  edges.all (edgeValidHarary (fun u => rankTree.getD u 0) (fun u => colorTree.getD u false))

private theorem path_rank_le {edges : List SignedEdge}
    {rank : Nat → Nat} {color : Nat → Bool}
    (hAll : ∀ e ∈ edges, edgeValidHarary rank color e = true)
    {u w : Nat} {p : List SignedEdge} (hp : ValidPath edges u w p) :
    rank u ≤ rank w := by
  induction hp with
  | nil _ => exact Nat.le_refl _
  | @cons u v w e es he hsrc hdst _ ih =>
    have hE := hAll e he
    unfold edgeValidHarary at hE
    rw [hsrc, hdst] at hE
    by_cases hlt : rank u < rank v
    · omega
    · simp only [hlt, ↓reduceIte] at hE
      by_cases heq : rank u == rank v
      · have heq' : rank u = rank v := beq_iff_eq.mp heq
        omega
      · simp [heq] at hE

private theorem path_color_balance {edges : List SignedEdge}
    {rank : Nat → Nat} {color : Nat → Bool}
    (hAll : ∀ e ∈ edges, edgeValidHarary rank color e = true)
    {u w : Nat} {p : List SignedEdge} (hp : ValidPath edges u w p)
    (hSame : rank u = rank w) :
    color w = (if pathSign p then color u else !(color u)) := by
  induction hp with
  | nil _ => simp [pathSign]
  | @cons u v w e es he hsrc hdst hrest ih =>
    have hE := hAll e he
    have hleRest := path_rank_le hAll hrest
    unfold edgeValidHarary at hE
    rw [hsrc, hdst] at hE
    have hNotLt : ¬ (rank u < rank v) := by omega
    simp only [hNotLt, ↓reduceIte] at hE
    have hEqUV : rank u = rank v := by
      by_cases heq : rank u == rank v
      · exact beq_iff_eq.mp heq
      · simp [heq] at hE
    have hEqVW : rank v = rank w := by omega
    have hIH := ih hEqVW
    simp only [beq_iff_eq.mpr hEqUV, ↓reduceIte] at hE
    cases hsign : e.sign with
    | pos =>
      simp only [hsign] at hE
      have hcol : color u = color v := beq_iff_eq.mp hE
      simp only [pathSign, hsign, hIH, hcol]
    | neg =>
      simp only [hsign] at hE
      have hcol : color u ≠ color v := by
        intro hc; simp [hc] at hE
      simp only [pathSign, hsign, hIH]
      cases hcu : color u <;> cases hcv : color v <;> cases hps : pathSign es <;> simp_all

/-- Thomas's 2nd Rule (Kernel-Verified):
    If `isNoNegCycleCert` passes `by decide`, EVERY directed cycle in the signed
    interaction graph is positive; sustained oscillations are structurally impossible
    for all parameterizations. -/
theorem no_negative_directed_cycle
    (edges : List SignedEdge) (rankTree : NatBST Nat) (colorTree : NatBST Bool)
    (hCert : isNoNegCycleCert edges rankTree colorTree = true)
    (u : Nat) (p : List SignedEdge) (hCycle : ValidPath edges u u p) :
    pathSign p = true := by
  unfold isNoNegCycleCert at hCert
  rw [List.all_eq_true] at hCert
  have hBal := path_color_balance hCert hCycle rfl
  cases hps : pathSign p
  · simp only [hps, Bool.false_eq_true, ↓reduceIte] at hBal
    cases hcu : colorTree.getD u false <;> simp [hcu] at hBal
  · rfl

/-- O(|E|) DAG certificate: excludes ALL non-empty cycles (no oscillations and no multistationarity). -/
def isDagCert (edges : List SignedEdge) (rankTree : NatBST Nat) : Bool :=
  edges.all fun e => decide (rankTree.getD e.src 0 < rankTree.getD e.dst 0)

theorem no_nonempty_cycle_of_dag
    (edges : List SignedEdge) (rankTree : NatBST Nat)
    (hCert : isDagCert edges rankTree = true)
    (u : Nat) (e : SignedEdge) (es : List SignedEdge)
    (hCycle : ValidPath edges u u (e :: es)) : False := by
  unfold isDagCert at hCert
  rw [List.all_eq_true] at hCert
  cases hCycle with
  | cons he hsrc hdst hrest =>
    have hStrict : rankTree.getD e.src 0 < rankTree.getD e.dst 0 :=
      of_decide_eq_true (hCert e he)
    rw [hsrc, hdst] at hStrict
    have hMono : ∀ e' ∈ edges,
        edgeValidHarary (fun x => rankTree.getD x 0) (fun _ => false) e' = true := by
      intro e' he'
      have hlt : rankTree.getD e'.src 0 < rankTree.getD e'.dst 0 :=
        of_decide_eq_true (hCert e' he')
      simp [edgeValidHarary, hlt]
    have hRestLe := path_rank_le hMono hrest
    omega

end OrganonKernel.Bio
