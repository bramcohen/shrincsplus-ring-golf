import Uniform2754LightTraceLateCap
import Uniform2754LightTraceInitialCap
import Uniform2754LightTraceTailOnly
import Uniform2754LightTraceWildCap

/-! UNTESTED. The per-`k` `traceSum` bound for positive stages from the three disjoint cases: `b = 1` (`traceSum_one_le`), `b > 1` with `k < 10`
(`traceSum_late_le`) and `b > 1` with `10 <= k` (`traceSum_tail_le`, the wild suffix alone). The empty cases need no obligations. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. For `10 <= k` and `b > 1`: `traceSum <= d.wild b * cap` from termwise `bareCell` ceilings, needed only for a nonzero wild count. -/
theorem traceSum_tail_le (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (b : Nat) (hk : 10 ≤ k) (hb : 1 < b)
    (ceil : Nat → Nat) (cap : Nat)
    (h1 : d.wild b ≠ 0 → ∀ j, j < q+1-k → bareCell q i k d b j ≤ ceil j)
    (h2 : d.wild b ≠ 0 → sumTo ceil (q+1-k) ≤ cap) : traceSum q i k d b ≤ d.wild b * cap := by
  rw [traceSum_tail_only q i k d b hk hb]
  by_cases z : d.wild b = 0
  · rw [if_pos z]
    exact Nat.zero_le _
  · rw [if_neg z]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (sumTo_le_sumTo _ ceil _ (h1 z)) (h2 z))

/-- UNTESTED. The three disjoint cases together give the per-`k` bound `bound` that `receiptFields_amount_le` asks for. -/
theorem traceSum_cases_le (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (b bound : Nat)
    (initial : b = 1 → traceSum q i k d b ≤ bound)
    (late : 1 < b → k < 10 → traceSum q i k d b ≤ bound)
    (tail : 1 < b → 10 ≤ k → traceSum q i k d b ≤ bound) (hb : 1 ≤ b) : traceSum q i k d b ≤ bound := by
  by_cases h1 : b = 1
  · exact initial h1
  · by_cases hk : k < 10
    · exact late (by omega) hk
    · exact tail (by omega) (by omega)

#print axioms traceSum_tail_le
#print axioms traceSum_cases_le

end Uniform2754.LightNumericBill
