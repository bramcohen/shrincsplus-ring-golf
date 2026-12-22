import Uniform2754LightTailCountNarrow

/-! UNTESTED. The wild suffix witness for the active nonfinal stages `1 < b < 7`, with the full counts equality replaced by agreement on the finite
`barePrefix` domain, through `bareSum_domain_eq`. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. `wildSuffix_shared` for stages two to six with finite domain count data. -/
theorem wildSuffix_domain (q : Nat) (i : Fin 3) (k : Nat) (d d' : StripInputs) (b m n cap : Nat) (hb : 1 < b) (hb7 : b < 7)
    (hm : d.wild b ≠ 0 → d.menu b = d'.menu b ∧ d.lanes b = d'.lanes b ∧
      ∀ j, j < n → ∀ y, y < q+1-k-(m+j) → ∀ c, c < (if y == 0 then 1 else 2) → ∀ z, z < q+1-k-(m+j)-y →
        ∀ e, e < (if z == 0 then 1 else 2) → ∀ n' f,
          d.counts b (m+j) y z c e n' f = d'.counts b (m+j) y z c e n' f)
    (hcap : d.wild b ≠ 0 → sumTo (fun j => bareCell q i k d' b (m+j)) n ≤ cap) :
    (if d.wild b = 0 then 0 else d.wild b * sumTo (fun j => bareCell q i k d b (m+j)) n) ≤ d.wild b * cap := by
  by_cases z : d.wild b = 0
  · rw [if_pos z]
    exact Nat.zero_le _
  · rw [if_neg z]
    obtain ⟨hmenu, hlanes, hc⟩ := hm z
    rw [bareSum_domain_eq q i k d d' b m n hb7 hmenu hlanes hc]
    exact Nat.mul_le_mul_left _ (hcap z)

#print axioms wildSuffix_domain

end Uniform2754.LightNumericBill
