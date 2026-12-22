import Uniform2754LightFitAmountMono
import Uniform2754LightFitStripSum
import Uniform2754LightBillStrips

/-! UNTESTED. A positive stage row certificate for the strip payload `fromStrips q root s` from a scalar amount certificate: only the per-`k`
bounds of that stage and width and their summed total are needed, through `sumTo_le_of_ceiling` and `fitsRow_of_amount_le`. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightRootRead Uniform2754.LightRowPlan Uniform2754.LightCost
open Uniform2754.LightWidthFactors

/-- UNTESTED. The amount of the strip payload at stage `b >= 1` is the strip sum. -/
theorem fromStrips_amount (q : Nat) (root : Payload) (s : Strips) (b : Nat) (hb : 1 ≤ b) (i : Fin 3) :
    fromStrips q root s i (35+b) = sumTo (s b i) (q+1) := by
  unfold fromStrips
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

/-- UNTESTED. The certificate of a payload `w` whose amount is `bound` moves to the strip payload when each strip term is below its ceiling
and the ceilings sum to at most `bound`. -/
theorem fitsRow_of_strips (P : Packed) (q : Nat) (root : Payload) (s : Strips) (b : Nat) (hb : 1 ≤ b) (i : Fin 3) (c : Nat)
    (ceiling : Nat → Nat) (bound : Nat) (hk : ∀ k, k ≤ q → s b i k ≤ ceiling k)
    (hsum : sumTo ceiling (q+1) ≤ bound) (w : Payload) (hw : w i (35+b) = bound)
    (h : fitsRow P q w b i c = true) : fitsRow P q (fromStrips q root s) b i c = true := by
  apply fitsRow_of_amount_le P q _ w b hb i c _ h
  rw [fromStrips_amount q root s b hb, hw]
  exact sumTo_le_of_ceiling (s b i) ceiling q bound hk hsum

#print axioms fromStrips_amount
#print axioms fitsRow_of_strips
end Uniform2754.LightNumericBill
