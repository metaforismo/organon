/-
  OrganonKernel.Data.NatBST
  Balanced binary search tree indexed by Nat using kernel-native `Nat.beq` / `Nat.blt`
  for fast O(log k) reduction inside Lean 4's kernel (zero Decidable overhead).
  Zero external dependencies (Lean 4 Init only).
-/

namespace OrganonKernel.Data

/-- Binary search tree indexed by `Nat`.
    In the Lean 4 kernel, `Array` reduces as `List` (O(N)); a balanced `NatBST`
    guarantees O(log k) lookup during `by decide` / `rfl` certificate checking. -/
inductive NatBST (α : Type) where
  | empty : NatBST α
  | node (key : Nat) (val : α) (left : NatBST α) (right : NatBST α) : NatBST α
  deriving Repr

namespace NatBST

/-- Kernel-fast `Option` lookup using native `Nat.beq` and `Nat.blt` (avoids Decidable overhead
    and enables zero-weight short-circuiting in sparse dot products). -/
def get? {α : Type} (t : NatBST α) (k : Nat) : Option α :=
  match t with
  | .empty => none
  | .node key val l r =>
    match Nat.beq k key with
    | true => some val
    | false =>
      match Nat.blt k key with
      | true => l.get? k
      | false => r.get? k

/-- Total lookup with default value when `k` is absent. -/
def getD {α : Type} (t : NatBST α) (k : Nat) (default : α) : α :=
  match t.get? k with
  | some v => v
  | none => default

/-- Total size (number of stored nodes). -/
def size {α : Type} : NatBST α → Nat
  | .empty => 0
  | .node _ _ l r => 1 + l.size + r.size

-- In-kernel contract self-check: guarantees left, root, right, and absent lookups
-- cannot silently regress (catches swapped-branch or comparison mutations at build time).
private theorem get?_contract_check :
    let t : NatBST Int :=
      .node 5 50 (.node 2 20 (.node 0 10 .empty .empty) .empty) (.node 8 80 .empty (.node 11 110 .empty .empty))
    t.get? 0 = some 10 ∧ t.get? 2 = some 20 ∧ t.get? 5 = some 50 ∧
    t.get? 8 = some 80 ∧ t.get? 11 = some 110 ∧ t.get? 7 = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end NatBST

end OrganonKernel.Data
