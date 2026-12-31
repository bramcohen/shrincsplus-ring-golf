import Alias29AdjustedTree

namespace Alias29.Integer.Tree

theorem stage {a b : Nat → Nat} {t z : Tree}
    (h : (z.test b && t.test a) = true) : z.test b = true ∧ t.test a = true :=
  Bool.and_eq_true _ _ |>.mp h

theorem passL {f : Nat → Nat} {t : Tree} (h : t.test f = true) :
    t.left.test f = true := by
  cases t with
  | leaf => exact h
  | split => rw [test, Bool.and_eq_true] at h; exact h.1

theorem passR {f : Nat → Nat} {t : Tree} (h : t.test f = true) :
    t.right.test f = true := by
  cases t with
  | leaf => exact h
  | split => rw [test, Bool.and_eq_true] at h; exact h.2

#print axioms stage
#print axioms passL
#print axioms passR
end Alias29.Integer.Tree
