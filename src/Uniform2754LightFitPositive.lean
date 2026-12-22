import Uniform2754LightFitAmountMono

/-! UNTESTED. For `b > 0` (including `b = 7`) `fitsRow` reads the payload only at `v i (35+b)`: equal amounts give equal certificates,
from `fitsRow_of_amount_le` in both directions. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightRootRead Uniform2754.LightRowPlan Uniform2754.LightCost
open Uniform2754.LightWidthFactors

/-- UNTESTED. Equal amounts at `35+b` give the same `fitsRow` value. -/
theorem fitsRow_positive_eq (P : Packed) (q : Nat) (v w : Payload) (b : Nat) (hb : 0 < b) (i : Fin 3) (c : Nat)
    (h : v i (35+b) = w i (35+b)) : fitsRow P q v b i c = fitsRow P q w b i c := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hv
    exact fitsRow_of_amount_le P q w v b hb i c (Nat.le_of_eq h.symm) hv
  · intro hw
    exact fitsRow_of_amount_le P q v w b hb i c (Nat.le_of_eq h) hw

#print axioms fitsRow_positive_eq
end Uniform2754.LightNumericBill
