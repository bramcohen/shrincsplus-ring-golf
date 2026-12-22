import Uniform2754LightStripDigits
import Uniform2754LightFitStripSum

/-! UNTESTED. Stage seven `stripCell` reads only `ordinary 7 x`, `wild 7` and `first x`: no menu or count conditions. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. `stripCell` at `b = 7` from matching ordinary labels at `x`, wild count and first labels at `x`. -/
theorem stripCell_seven_eq (q : Nat) (i : Fin 3) (k : Nat) (d d' : StripInputs) (x : Nat)
    (ho : d.ordinary 7 x = d'.ordinary 7 x) (hw : d.wild 7 = d'.wild 7) (hf : d.first x = d'.first x) :
    stripCell q i k d 7 x = stripCell q i k d' 7 x := by
  unfold stripCell
  rw [if_pos rfl, if_pos rfl, ho, hw, hf]

/-- UNTESTED. The prefix of length `m` from the same data for `x < m`, for the clipped prefix bound. -/
theorem stripPrefix_seven_eq (q : Nat) (i : Fin 3) (k : Nat) (d d' : StripInputs) (m : Nat)
    (hw : d.wild 7 = d'.wild 7)
    (ho : ∀ x, x < m → d.ordinary 7 x = d'.ordinary 7 x) (hf : ∀ x, x < m → d.first x = d'.first x) :
    sumTo (stripCell q i k d 7) m = sumTo (stripCell q i k d' 7) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sumTo_succ, sumTo_succ, ih (fun x hx => ho x (by omega)) (fun x hx => hf x (by omega)),
      stripCell_seven_eq q i k d d' m (ho m (by omega)) hw (hf m (by omega))]

#print axioms stripCell_seven_eq
#print axioms stripPrefix_seven_eq

end Uniform2754.LightNumericBill
