import Uniform2754LightTraceSum
import Uniform2754LightFitStripSum

/-! UNTESTED. When the clipped prefix spans the whole sum, `q+1-k <= 10-k`, the suffix of `clippedSum` is empty: the trace sum for `b > 1` is the
prefix alone and no suffix witness is needed. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. With the prefix spanning the whole range, `traceSum` is the strip sum. -/
theorem traceSum_full_prefix (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (b : Nat) (hb : 1 < b)
    (hfull : q+1-k ≤ 10-k) : traceSum q i k d b = sumTo (stripCell q i k d b) (q+1-k) := by
  have hm : min (q+1-k) (10-k) = q+1-k := Nat.min_eq_left hfull
  have h1 : b ≠ 1 := by omega
  simp only [traceSum, clippedSum, if_neg h1, hb, if_true, hm, Nat.sub_self, sumTo, Nat.mul_zero, ite_self, Nat.add_zero]
  try rfl

/-- UNTESTED. The bound for the late strip checks without a suffix witness. -/
theorem traceSum_full_le (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (b : Nat) (hb : 1 < b)
    (hfull : q+1-k ≤ 10-k) (ceil : Nat → Nat) (cap : Nat)
    (hk : ∀ x, x < q+1-k → stripCell q i k d b x ≤ ceil x) (hsum : sumTo ceil (q+1-k) ≤ cap) :
    traceSum q i k d b ≤ cap := by
  rw [traceSum_full_prefix q i k d b hb hfull]
  exact Nat.le_trans (sumTo_le_sumTo _ ceil _ hk) hsum

#print axioms traceSum_full_prefix
#print axioms traceSum_full_le

end Uniform2754.LightNumericBill
