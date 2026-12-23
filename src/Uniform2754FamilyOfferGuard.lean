import Uniform2754FamilyOfferAddr

/-! UNTESTED. The executable offer guard: masked site and tree word against an expected legal offer, then both
children read with the offer flag bits 48 and 49. On a legal offer query it succeeds exactly when layer, tree and
leaf are the expected ones and the children are the nominated nodes. -/
namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images Alias29.Images.FieldTree
noncomputable section
namespace Offer

/-- UNTESTED. Address check against `e`, then both child reads. -/
def guard (q : Query) (e : Offer) (a b : Node) : Bool :=
  querySite q == querySite e.query && (unpackWord q.2 1).toNat == e.tree && nodeAt48 q 0 a && nodeAt48 q 1 b

/-- UNTESTED. The guard succeeds iff the address agrees and the children are `a` and `b`. -/
theorem guard_iff {x e : Offer} (hx : x.ok) (he : e.ok) (a b : Node) :
    guard x.query e a b = true ↔ ((x.l = e.l ∧ x.tree = e.tree ∧ x.leaf = e.leaf) ∧ x.a = a ∧ x.b = b) := by
  rw [← addr_iff hx he, word1 he]
  simp only [guard, Bool.and_eq_true, beq_iff_eq, nodeAt48_left hx, nodeAt48_right hx, and_assoc]

#print axioms guard_iff
end Offer
end
end Alias29.Shortage.Keys.Family
