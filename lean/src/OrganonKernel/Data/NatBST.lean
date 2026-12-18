/-
  OrganonKernel.Data.NatBST
  Balanced binary search tree indexed by Nat for O(log k) kernel reduction.
  Zero external dependencies (Lean 4 Init only).
-/

namespace OrganonKernel.Data

/-- Binary search tree indexed by `Nat`.
    In the Lean 4 kernel, `Array` reduces as `List` (O(N)); a balanced `NatBST`
    guarantees O(log k) lookup during `by decide` certificate checking. -/
inductive NatBST (α : Type) where
  | empty : NatBST α
  | node (key : Nat) (val : α) (left : NatBST α) (right : NatBST α) : NatBST α
  deriving Repr

namespace NatBST

/-- Total lookup with default value when `k` is absent. -/
def getD {α : Type} (t : NatBST α) (k : Nat) (default : α) : α :=
  match t with
  | .empty => default
  | .node key val l r =>
    if k == key then val
    else if k < key then l.getD k default
    else r.getD k default

/-- Total size (number of stored nodes). -/
def size {α : Type} : NatBST α → Nat
  | .empty => 0
  | .node _ _ l r => 1 + l.size + r.size

end NatBST

end OrganonKernel.Data
