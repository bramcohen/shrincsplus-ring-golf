import Uniform2754LightTraceSum
import Uniform2754LightFitStripSum

/-! UNTESTED. The stage one trace sum is bounded by a cap from separate `initialCell` ceilings at `x < q+1-k` and their sum. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. `traceSum` at `b = 1` is at most `cap` from termwise `initialCell` ceilings. -/
theorem traceSum_one_le (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (ceil : Nat → Nat) (cap : Nat)
    (hk : ∀ x, x < q+1-k → initialCell q i k d x ≤ ceil x)
    (hsum : sumTo ceil (q+1-k) ≤ cap) : traceSum q i k d 1 ≤ cap := by
  unfold traceSum
  rw [if_pos rfl]
  exact Nat.le_trans (sumTo_le_sumTo _ ceil _ hk) hsum

#print axioms traceSum_one_le

end Uniform2754.LightNumericBill
