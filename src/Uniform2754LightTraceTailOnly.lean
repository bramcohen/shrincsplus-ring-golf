import Uniform2754LightTraceSum

/-! UNTESTED. For `10 <= k` and `b > 1` the ordinary prefix of `traceSum` is empty: only the wild count times the `bareCell` sum over `q+1-k`
cells remains, and it vanishes when the wild count is zero. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. The high `k` trace sum is the wild suffix alone. -/
theorem traceSum_tail_only (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (b : Nat) (hk : 10 ≤ k) (hb : 1 < b) :
    traceSum q i k d b =
      (if d.wild b = 0 then 0 else d.wild b * sumTo (fun j => bareCell q i k d b j) (q+1-k)) := by
  have h10 : 10 - k = 0 := by omega
  unfold traceSum clippedSum
  rw [if_neg (by omega)]
  simp only [h10, Nat.min_zero, hb, if_true, sumTo, Nat.zero_add, Nat.sub_zero]

/-- UNTESTED. With no wild count the high `k` trace sum is zero. -/
theorem traceSum_tail_zero (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (b : Nat) (hk : 10 ≤ k) (hb : 1 < b)
    (hw : d.wild b = 0) : traceSum q i k d b = 0 := by
  rw [traceSum_tail_only q i k d b hk hb, if_pos hw]

#print axioms traceSum_tail_only
#print axioms traceSum_tail_zero

end Uniform2754.LightNumericBill
