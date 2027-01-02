import Mathlib.Data.Nat.Basic

/-! The shared depth-indexed form of the pending-child list.
See PendingChildBalance2752.md. -/
namespace Alias29.U2752.LogCap
set_option autoImplicit false

/-- The pending frames from the root to the active frame. The interpretation
of a suspended frame supplies the physical state and the bank witnesses. -/
inductive PendingSpine (wait : Nat → Nat → Prop) : Nat → Nat → Prop where
  | root : PendingSpine wait 1 0
  | push {parent depth halfStep : Nat} :
      PendingSpine wait parent depth → wait parent halfStep →
      PendingSpine wait (2 * parent + halfStep % 2) (depth + 1)

namespace PendingSpine
variable {wait next : Nat → Nat → Prop} {active depth : Nat}

theorem bounds (path : PendingSpine wait active depth) :
    1 ≤ active ∧ depth ≤ active ∧ (depth = 0 ↔ active = 1) := by
  induction path with
  | root => omega
  | push _ _ ih => omega

theorem powerBounds (path : PendingSpine wait active depth) :
    2 ^ depth ≤ active ∧ active < 2 ^ (depth + 1) := by
  induction path with
  | root => decide
  | @push parent d halfStep _ _ ih =>
    obtain ⟨lo, hi⟩ := ih
    rw [pow_succ (2 : Nat) d, pow_succ (2 : Nat) (d + 1)]
    omega

theorem log2_child {parent side : Nat} (positive : 1 ≤ parent) (bit : side < 2) :
    (2 * parent + side).log2 = parent.log2 + 1 := by
  rw [Nat.log2_def, if_pos (by omega)]
  congr 2
  omega

theorem log2_eq (path : PendingSpine wait active depth) : active.log2 = depth := by
  induction path with
  | root => rfl
  | @push parent d halfStep path _ ih =>
    rw [log2_child path.bounds.1 (Nat.mod_lt _ (by decide)), ih]

theorem mapPast (path : PendingSpine wait active depth)
    (move : ∀ parent halfStep, parent < active → wait parent halfStep → next parent halfStep) :
    PendingSpine next active depth := by
  induction path with
  | root => exact .root
  | @push parent d halfStep path waiting ih =>
    have positive := path.bounds.1
    have before : parent < 2 * parent + halfStep % 2 := by omega
    exact .push (ih fun r k earlier => move r k (earlier.trans before))
      (move parent halfStep before waiting)

#print axioms bounds
#print axioms powerBounds
#print axioms log2_child
#print axioms log2_eq
#print axioms mapPast
end PendingSpine
end Alias29.U2752.LogCap
