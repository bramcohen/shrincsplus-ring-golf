import Uniform2754FamilyJointTag

/-! UNTESTED. One executable child reader for family locations and top offers: it picks the flag offset from the low
byte of the masked site (0: bits 40+i, 4: bits 48+i), rejects every other low byte and every index from 2 on, and
on a legal location or offer reads exactly the selected child. -/
namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images Alias29.Images.FieldTree
noncomputable section

/-- UNTESTED. Child `i` of a location or offer query against `y`. -/
def childAt (q : Query) (i : Nat) (y : Node) : Bool :=
  if i < 2 then
    if querySite q % 256 = 0 then nodeAt q i y
    else if querySite q % 256 = 4 then Offer.nodeAt48 q i y else false
  else false

/-- UNTESTED. Indices from 2 on are rejected. -/
theorem childAt_high (q : Query) {i : Nat} (hi : 2 ≤ i) (y : Node) : childAt q i y = false := by
  unfold childAt
  rw [if_neg (by omega)]

/-- UNTESTED. Other low bytes are rejected. -/
theorem childAt_other (q : Query) (i : Nat) (h0 : querySite q % 256 ≠ 0) (h4 : querySite q % 256 ≠ 4)
    (y : Node) : childAt q i y = false := by
  unfold childAt
  split <;> simp [h0, h4]

theorem childAt_location {x : Location} (hx : x.ok) {i : Nat} (hi : i < 2) (y : Node) :
    childAt x.query i y = nodeAt x.query i y := by
  unfold childAt
  rw [if_pos hi, if_pos (Location.querySite_lowByte hx)]

theorem childAt_offer {x : Offer} (hx : x.ok) {i : Nat} (hi : i < 2) (y : Node) :
    childAt x.query i y = Offer.nodeAt48 x.query i y := by
  unfold childAt
  rw [if_pos hi, Offer.querySite_lowByte hx]
  rfl

/-- UNTESTED. On a legal location, index 0 reads the left child. -/
theorem childAt_location_left {x : Location} (hx : x.ok) (y : Node) : childAt x.query 0 y = true ↔ x.a = y := by
  rw [childAt_location hx (by decide)]
  exact Location.nodeAt_left x y

/-- UNTESTED. On a legal location, index 1 reads the right child. -/
theorem childAt_location_right {x : Location} (hx : x.ok) (y : Node) : childAt x.query 1 y = true ↔ x.b = y := by
  rw [childAt_location hx (by decide)]
  exact Location.nodeAt_right x y

/-- UNTESTED. On a legal offer, index 0 reads the left child. -/
theorem childAt_offer_left {x : Offer} (hx : x.ok) (y : Node) : childAt x.query 0 y = true ↔ x.a = y := by
  rw [childAt_offer hx (by decide)]
  exact Offer.nodeAt48_left hx y

/-- UNTESTED. On a legal offer, index 1 reads the right child. -/
theorem childAt_offer_right {x : Offer} (hx : x.ok) (y : Node) : childAt x.query 1 y = true ↔ x.b = y := by
  rw [childAt_offer hx (by decide)]
  exact Offer.nodeAt48_right hx y

#print axioms childAt_high
#print axioms childAt_other
#print axioms childAt_location_left
#print axioms childAt_location_right
#print axioms childAt_offer_left
#print axioms childAt_offer_right
end
end Alias29.Shortage.Keys.Family
