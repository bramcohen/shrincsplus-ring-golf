import Uniform2754LightClippedSum

/-! UNTESTED. At `b = 7` the `bareCell` reads only `d.first x`: two inputs agreeing on `first` over `m <= x < m + n` have the same suffix sum, so
the suffix can be taken from a per-strip table indexed by `x`, without evaluating ordinary labels or counts. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. `bareCell` at `b = 7` is `bareLast` of the first labels. -/
theorem bareCell_seven (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (x : Nat) :
    bareCell q i k d 7 x = bareLast q k x (d.first x) := by
  unfold bareCell
  rw [if_pos rfl]

/-- UNTESTED. Equal first labels at `x` give equal `bareCell` at `b = 7`. -/
theorem bareCell_seven_eq (q : Nat) (i : Fin 3) (k : Nat) (d d' : StripInputs) (x : Nat)
    (h : d.first x = d'.first x) : bareCell q i k d 7 x = bareCell q i k d' 7 x := by
  rw [bareCell_seven, bareCell_seven, h]

/-- UNTESTED. A suffix table indexed by `x` replaces the suffix sum when it agrees with `bareLast` of the first labels on the range. -/
theorem bareSum_seven_table (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (m n : Nat) (T : Nat → Nat)
    (h : ∀ j, j < n → bareLast q k (m+j) (d.first (m+j)) = T (m+j)) :
    sumTo (fun j => bareCell q i k d 7 (m+j)) n = sumTo (fun j => T (m+j)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ, ih (fun j hj => h j (by omega)), bareCell_seven, h n (by omega)]

#print axioms bareCell_seven
#print axioms bareCell_seven_eq
#print axioms bareSum_seven_table

end Uniform2754.LightNumericBill
