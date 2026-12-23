import Uniform2754LightTraceFrontCap
import Uniform2754LightTraceWildCap
import Uniform2754LightTraceSum

/-! UNTESTED. The trace sum for `b > 1` bounded by the prefix cap plus the wild count times the suffix cap: `traceSum` is `clippedSum`, the
prefix is bounded by `clippedPrefix_le`, the wild suffix by `wildSuffix_le`, and the two are added once. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill

/-- UNTESTED. `traceSum q i k d b <= cap1 + d.wild b * cap2` for `b > 1`; no `bareCell` obligation arises when the wild count is zero. -/
theorem traceSum_late_le (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (b : Nat) (hb : 1 < b)
    (ceil1 : Nat → Nat) (cap1 : Nat) (ceil2 : Nat → Nat) (cap2 : Nat)
    (hk1 : ∀ x, x < min (q+1-k) (10-k) → stripCell q i k d b x ≤ ceil1 x)
    (hs1 : sumTo ceil1 (min (q+1-k) (10-k)) ≤ cap1)
    (hk2 : d.wild b ≠ 0 → ∀ j, j < (q+1-k) - min (q+1-k) (10-k) → bareCell q i k d b (min (q+1-k) (10-k) + j) ≤ ceil2 j)
    (hs2 : d.wild b ≠ 0 → sumTo ceil2 ((q+1-k) - min (q+1-k) (10-k)) ≤ cap2) :
    traceSum q i k d b ≤ cap1 + d.wild b * cap2 := by
  have h1 : b ≠ 1 := by omega
  have e : traceSum q i k d b = sumTo (stripCell q i k d b) (min (q+1-k) (10-k)) +
      (if d.wild b = 0 then 0 else d.wild b *
        sumTo (fun j => bareCell q i k d b (min (q+1-k) (10-k) + j)) ((q+1-k) - min (q+1-k) (10-k))) := by
    simp only [traceSum, clippedSum, if_neg h1, hb, if_true]
  rw [e]
  exact Nat.add_le_add (clippedPrefix_le q i k d b ceil1 cap1 hk1 hs1)
    (wildSuffix_le q i k d b (min (q+1-k) (10-k)) (q+1-k) ceil2 cap2 hk2 hs2)

#print axioms traceSum_late_le

end Uniform2754.LightNumericBill
