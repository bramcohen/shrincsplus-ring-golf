import Uniform2754LightClippedSum

/-! UNTESTED. For `1 < b < 7` the `bareCell` reads only the counts `d.counts b x`, the menu `d.menu b` and the lanes `d.lanes b`: no ordinary
labels, no wild count, no first labels. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. `bareCell` at stages two to six from equal counts at `x`, menu and lanes. -/
theorem bareCell_data_eq (q : Nat) (i : Fin 3) (k : Nat) (d d' : StripInputs) (b x : Nat) (hb : b < 7)
    (hc : d.counts b x = d'.counts b x) (hm : d.menu b = d'.menu b) (hl : d.lanes b = d'.lanes b) :
    bareCell q i k d b x = bareCell q i k d' b x := by
  unfold bareCell
  rw [if_neg (by omega), if_neg (by omega), hc, hm, hl]

/-- UNTESTED. The suffix sum at offset `m` over `n` cells from the same small data on `m <= x < m + n`. -/
theorem bareSum_data_eq (q : Nat) (i : Fin 3) (k : Nat) (d d' : StripInputs) (b m n : Nat) (hb : b < 7)
    (hm : d.menu b = d'.menu b) (hl : d.lanes b = d'.lanes b)
    (hc : ∀ j, j < n → d.counts b (m+j) = d'.counts b (m+j)) :
    sumTo (fun j => bareCell q i k d b (m+j)) n = sumTo (fun j => bareCell q i k d' b (m+j)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ, ih (fun j hj => hc j (by omega)),
      bareCell_data_eq q i k d d' b (m+n) hb (hc n (by omega)) hm hl]

#print axioms bareCell_data_eq
#print axioms bareSum_data_eq

end Uniform2754.LightNumericBill
