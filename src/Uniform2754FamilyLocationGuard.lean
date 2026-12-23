import Uniform2754FamilyLocationAddr

/-! UNTESTED. The executable location guard: masked site and tree word against an expected legal location, then the
node reader at the selected child (0 left, 1 right). On a legal location query it succeeds exactly when the address
fields are the expected ones and the selected child is the nominated node. -/
namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images Alias29.Images.FieldTree
noncomputable section
namespace Location

/-- UNTESTED. Masked site and tree check against `e`, then a read of child `side`. -/
def guard (q : Query) (e : Location) (side : Nat) (y : Node) : Bool :=
  querySite q == querySite e.query && (unpackWord q.2 1).toNat == e.tree && nodeAt q side y

/-- UNTESTED. Guard on the left child. -/
theorem guard_left {x e : Location} (hx : x.ok) (he : e.ok) (y : Node) :
    guard x.query e 0 y = true ↔
      ((x.kind = e.kind ∧ x.l = e.l ∧ x.idx = e.idx ∧ x.height = e.height ∧ x.n = e.n ∧ x.tree = e.tree) ∧
        x.a = y) := by
  rw [← addr_iff hx he, word1 he]
  simp only [guard, Bool.and_eq_true, beq_iff_eq, nodeAt_left]

/-- UNTESTED. Guard on the right child. -/
theorem guard_right {x e : Location} (hx : x.ok) (he : e.ok) (y : Node) :
    guard x.query e 1 y = true ↔
      ((x.kind = e.kind ∧ x.l = e.l ∧ x.idx = e.idx ∧ x.height = e.height ∧ x.n = e.n ∧ x.tree = e.tree) ∧
        x.b = y) := by
  rw [← addr_iff hx he, word1 he]
  simp only [guard, Bool.and_eq_true, beq_iff_eq, nodeAt_right]

#print axioms guard_left
#print axioms guard_right
end Location
end
end Alias29.Shortage.Keys.Family
