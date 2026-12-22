import Uniform2754LightWildPrefixData
import Uniform2754LightWildSuffixTable
import Uniform2754LightInitCounts

/-! UNTESTED. Transport of a suffix bound along the `bareCell` support results: the summed suffix at offset `m` over `n` cells is bounded from a
bound for other inputs with the same small data, the data being demanded only when the wild count is nonzero; the wild multiplier stays outside
the sum. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. At `b = 7` equal first labels on the range give equal suffix sums. -/
theorem bareSum_seven_eq (q : Nat) (i : Fin 3) (k : Nat) (d d' : StripInputs) (m n : Nat)
    (h : ∀ j, j < n → d.first (m+j) = d'.first (m+j)) :
    sumTo (fun j => bareCell q i k d 7 (m+j)) n = sumTo (fun j => bareCell q i k d' 7 (m+j)) n :=
  sumTo_congr_lt _ _ n fun j hj => bareCell_seven_eq q i k d d' (m+j) (h j hj)

/-- UNTESTED. The wild suffix of `d` is at most `d.wild b * cap` when a bound `cap` holds for `d'` and the small data match on the range. -/
theorem wildSuffix_shared (q : Nat) (i : Fin 3) (k : Nat) (d d' : StripInputs) (b m n cap : Nat) (hb : 1 < b) (hb7 : b ≤ 7)
    (hmid : d.wild b ≠ 0 → b < 7 → d.menu b = d'.menu b ∧ d.lanes b = d'.lanes b ∧
      ∀ j, j < n → d.counts b (m+j) = d'.counts b (m+j))
    (hlast : d.wild b ≠ 0 → b = 7 → ∀ j, j < n → d.first (m+j) = d'.first (m+j))
    (hcap : d.wild b ≠ 0 → sumTo (fun j => bareCell q i k d' b (m+j)) n ≤ cap) :
    (if d.wild b = 0 then 0 else d.wild b * sumTo (fun j => bareCell q i k d b (m+j)) n) ≤ d.wild b * cap := by
  by_cases z : d.wild b = 0
  · rw [if_pos z]
    exact Nat.zero_le _
  · rw [if_neg z]
    have e : sumTo (fun j => bareCell q i k d b (m+j)) n = sumTo (fun j => bareCell q i k d' b (m+j)) n := by
      by_cases h7 : b = 7
      · subst h7
        exact bareSum_seven_eq q i k d d' m n (hlast z rfl)
      · obtain ⟨hm, hl, hc⟩ := hmid z (by omega)
        exact bareSum_data_eq q i k d d' b m n (by omega) hm hl hc
    rw [e]
    exact Nat.mul_le_mul_left _ (hcap z)

#print axioms bareSum_seven_eq
#print axioms wildSuffix_shared

end Uniform2754.LightNumericBill
