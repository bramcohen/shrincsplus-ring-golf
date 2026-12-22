import Uniform2754LightTraceLateCap
import Uniform2754LightWildSuffixShared

/-! UNTESTED. `traceSum_late_le` with different compact witnesses for the prefix and the suffix: the prefix is taken from `dP` (equal prefix sums), the
suffix from `dS` (matching small data, demanded only at a nonzero wild count), so the suffix fields stay independent of the ordinary labels and
nothing is demanded of the suffix at zero wild. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. The late trace sum bound from a prefix witness and a suffix witness. -/
theorem traceSum_compact_le (q : Nat) (i : Fin 3) (k : Nat) (d dP dS : StripInputs) (b : Nat) (hb : 1 < b) (hb7 : b ≤ 7)
    (ceil1 : Nat → Nat) (cap1 cap2 : Nat)
    (hpre : sumTo (stripCell q i k d b) (min (q+1-k) (10-k)) = sumTo (stripCell q i k dP b) (min (q+1-k) (10-k)))
    (hk1 : ∀ x, x < min (q+1-k) (10-k) → stripCell q i k dP b x ≤ ceil1 x)
    (hs1 : sumTo ceil1 (min (q+1-k) (10-k)) ≤ cap1)
    (hmid : d.wild b ≠ 0 → b < 7 → d.menu b = dS.menu b ∧ d.lanes b = dS.lanes b ∧
      ∀ j, j < (q+1-k) - min (q+1-k) (10-k) →
        d.counts b (min (q+1-k) (10-k) + j) = dS.counts b (min (q+1-k) (10-k) + j))
    (hlast : d.wild b ≠ 0 → b = 7 → ∀ j, j < (q+1-k) - min (q+1-k) (10-k) →
      d.first (min (q+1-k) (10-k) + j) = dS.first (min (q+1-k) (10-k) + j))
    (hcap : d.wild b ≠ 0 →
      sumTo (fun j => bareCell q i k dS b (min (q+1-k) (10-k) + j)) ((q+1-k) - min (q+1-k) (10-k)) ≤ cap2) :
    traceSum q i k d b ≤ cap1 + d.wild b * cap2 := by
  have h1 : b ≠ 1 := by omega
  have e : traceSum q i k d b = sumTo (stripCell q i k d b) (min (q+1-k) (10-k)) +
      (if d.wild b = 0 then 0 else d.wild b *
        sumTo (fun j => bareCell q i k d b (min (q+1-k) (10-k) + j)) ((q+1-k) - min (q+1-k) (10-k))) := by
    simp only [traceSum, clippedSum, if_neg h1, hb, if_true]
  rw [e, hpre]
  exact Nat.add_le_add (clippedPrefix_le q i k dP b ceil1 cap1 hk1 hs1)
    (wildSuffix_shared q i k d dS b (min (q+1-k) (10-k)) ((q+1-k) - min (q+1-k) (10-k)) cap2 hb hb7 hmid hlast hcap)

#print axioms traceSum_compact_le

end Uniform2754.LightNumericBill
