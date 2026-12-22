import Uniform2754LightFitRootPrefix
import Uniform2754LightRootFields

/-! UNTESTED. For the initial load the root row certificate of `threeFields raw hits amount` reads only the raw base entries and the folded
hits: the amount proof is irrelevant, and it equals the root certificate of any strip payload over the same root fields. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightRootRead Uniform2754.LightRowPlan Uniform2754.LightCost
open Uniform2754.LightWidthFactors

/-- UNTESTED. The root row of `threeFields` does not depend on the amount. -/
theorem fitsRow_three_root_amount (P : Packed) (q : Nat) (raw hits : Payload) (amount amount' : Nat → Fin 3 → Nat)
    (i : Fin 3) (c : Nat) :
    fitsRow P q (threeFields raw hits amount) 0 i c = fitsRow P q (threeFields raw hits amount') 0 i c := by
  apply fitsRow_root_eq
  intro n hn
  simp only [threeFields, if_pos hn]

/-- UNTESTED. The root row of `threeFields` is that of any strip payload over the same root fields. -/
theorem fitsRow_three_root_strips (P : Packed) (q : Nat) (raw hits : Payload) (amount : Nat → Fin 3 → Nat) (s : Strips)
    (i : Fin 3) (c : Nat) :
    fitsRow P q (threeFields raw hits amount) 0 i c = fitsRow P q (fromStrips q (rootFields raw hits) s) 0 i c := by
  apply fitsRow_root_eq
  intro n hn
  simp only [threeFields, fromStrips, if_pos hn]

#print axioms fitsRow_three_root_amount
#print axioms fitsRow_three_root_strips
end Uniform2754.LightNumericBill
