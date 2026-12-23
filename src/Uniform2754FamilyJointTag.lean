import Uniform2754FamilyLocationRead
import Uniform2754FamilyOfferRead

/-! UNTESTED. A reader that sees both family locations and top offers can tell them apart from the low byte of the
masked site before choosing the flag offset (40 for locations, 48 for offers): it is 0 for a legal location and 4
for a legal offer. -/
namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images Alias29.Images.FieldTree
noncomputable section

/-- UNTESTED. Low byte of the masked site of a legal location. -/
theorem Location.querySite_lowByte {x : Location} (h : x.ok) : querySite x.query % 256 = 0 := by
  rw [Location.querySite_eq h]
  omega

/-- UNTESTED. Low byte of the masked site of a legal offer. -/
theorem Offer.querySite_lowByte {x : Offer} (h : x.ok) : querySite x.query % 256 = 4 := by
  rw [Offer.querySite_eq h]
  omega

/-- UNTESTED. A legal location and a legal offer never share a masked site. -/
theorem location_offer_apart {x : Location} {y : Offer} (hx : x.ok) (hy : y.ok) :
    querySite x.query ≠ querySite y.query := by
  intro e
  have a := Location.querySite_lowByte hx
  have b := Offer.querySite_lowByte hy
  rw [e] at a
  omega

#print axioms Location.querySite_lowByte
#print axioms Offer.querySite_lowByte
#print axioms location_offer_apart
end
end Alias29.Shortage.Keys.Family
