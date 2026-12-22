import Uniform2754LightStripDigits
import Uniform2754LightFitStripSum

/-! UNTESTED. For `1 < b < 7` `stripCell` reads only `ordinary b x`, `wild b`, `counts b x`, `menu b` and `lanes b`. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. `stripCell` at stages two to six from matching data at `x`. -/
theorem stripCell_mid_eq (q : Nat) (i : Fin 3) (k : Nat) (d d' : StripInputs) (b x : Nat) (hb : b < 7)
    (ho : d.ordinary b x = d'.ordinary b x) (hw : d.wild b = d'.wild b) (hc : d.counts b x = d'.counts b x)
    (hm : d.menu b = d'.menu b) (hl : d.lanes b = d'.lanes b) :
    stripCell q i k d b x = stripCell q i k d' b x := by
  unfold stripCell
  rw [if_neg (by omega), if_neg (by omega), ho, hw, hc, hm, hl]

/-- UNTESTED. The prefix of length `m` from matching data at `x < m`, used with `m = min (q+1-k) (10-k)`. -/
theorem stripPrefix_mid_eq (q : Nat) (i : Fin 3) (k : Nat) (d d' : StripInputs) (b m : Nat) (hb : b < 7)
    (hw : d.wild b = d'.wild b) (hm : d.menu b = d'.menu b) (hl : d.lanes b = d'.lanes b)
    (ho : ∀ x, x < m → d.ordinary b x = d'.ordinary b x) (hc : ∀ x, x < m → d.counts b x = d'.counts b x) :
    sumTo (stripCell q i k d b) m = sumTo (stripCell q i k d' b) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sumTo_succ, sumTo_succ, ih (fun x hx => ho x (by omega)) (fun x hx => hc x (by omega)),
      stripCell_mid_eq q i k d d' b m hb (ho m (by omega)) hw (hc m (by omega)) hm hl]

#print axioms stripCell_mid_eq
#print axioms stripPrefix_mid_eq

end Uniform2754.LightNumericBill
