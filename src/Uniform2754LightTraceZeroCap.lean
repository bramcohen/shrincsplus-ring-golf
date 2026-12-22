import Uniform2754LightTraceCompactCap

/-! UNTESTED. The two cases of zero suffix cost, an empty suffix or a zero wild count, in the compact certificate consumer: only prefix data is
required. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. With a zero wild count or an empty suffix range, `traceSum` for `b > 1` is bounded by the prefix cap from the prefix witness alone. -/
theorem traceSum_zero_suffix_le (q : Nat) (i : Fin 3) (k : Nat) (d dP : StripInputs) (b : Nat) (hb : 1 < b)
    (ceil1 : Nat → Nat) (cap1 : Nat)
    (hzero : d.wild b = 0 ∨ (q+1-k) - min (q+1-k) (10-k) = 0)
    (hpre : sumTo (stripCell q i k d b) (min (q+1-k) (10-k)) = sumTo (stripCell q i k dP b) (min (q+1-k) (10-k)))
    (hk1 : ∀ x, x < min (q+1-k) (10-k) → stripCell q i k dP b x ≤ ceil1 x)
    (hs1 : sumTo ceil1 (min (q+1-k) (10-k)) ≤ cap1) : traceSum q i k d b ≤ cap1 := by
  have h1 : b ≠ 1 := by omega
  have e : traceSum q i k d b = sumTo (stripCell q i k d b) (min (q+1-k) (10-k)) +
      (if d.wild b = 0 then 0 else d.wild b *
        sumTo (fun j => bareCell q i k d b (min (q+1-k) (10-k) + j)) ((q+1-k) - min (q+1-k) (10-k))) := by
    simp only [traceSum, clippedSum, if_neg h1, hb, if_true]
  have z : (if d.wild b = 0 then 0 else d.wild b *
        sumTo (fun j => bareCell q i k d b (min (q+1-k) (10-k) + j)) ((q+1-k) - min (q+1-k) (10-k))) = 0 := by
    rcases hzero with hw | hn
    · rw [if_pos hw]
    · by_cases hw : d.wild b = 0
      · rw [if_pos hw]
      · rw [if_neg hw, hn]
        simp [sumTo]
  rw [e, z, Nat.add_zero, hpre]
  exact clippedPrefix_le q i k dP b ceil1 cap1 hk1 hs1

#print axioms traceSum_zero_suffix_le

end Uniform2754.LightNumericBill
