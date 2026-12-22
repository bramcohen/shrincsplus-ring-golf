import Uniform2754LightLastBareCap
import Uniform2754LightLastZeroFee

/-! UNTESTED. `prefixSum` bounded through local product ceilings on the active labels: a zero combined label or a zero fee drops the fee
obligation entirely. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCountBill

/-- UNTESTED. `prefixSum <= cap` from local ceilings `P` of the terms on the label domain. A term needs a ceiling on its fee only where the combined
label and the fee are both nonzero. -/
theorem prefixSum_le_cap (q k x : Nat) (o : Labels) (r : Nat) (fee V F : Labels) (cap : Nat)
    (hlab : ∀ y z a c d, LastDomain q k x y z a c d → o y z a c d + r ≠ 0 → fee y z a c d ≠ 0 →
      o y z a c d + r ≤ V y z a c d ∧ fee y z a c d ≤ F y z a c d)
    (hcap : bareLast q k x (fun y z a c d => V y z a c d * F y z a c d) ≤ cap) : prefixSum q k x o r fee ≤ cap := by
  have step : prefixSum q k x o r fee ≤ bareLast q k x (fun y z a c d => V y z a c d * F y z a c d) := by
    unfold prefixSum bareLast
    apply Uniform2754.LightCost.sumTo_le_sumTo; intro y hy
    apply Uniform2754.LightCost.sumTo_le_sumTo; intro z hz
    apply Uniform2754.LightCost.sumTo_le_sumTo; intro a ha
    apply Uniform2754.LightCost.sumTo_le_sumTo; intro c hc
    apply Uniform2754.LightCost.sumTo_le_sumTo; intro d hd
    by_cases hv : o y z a c d + r = 0
    · exact Nat.le_trans (lastTerm_le_of_zero (o y z a c d + r) (fee y z a c d) 0 0 (Or.inl hv)) (Nat.zero_le _)
    · by_cases hf : fee y z a c d = 0
      · exact Nat.le_trans (lastTerm_le_of_zero (o y z a c d + r) (fee y z a c d) 0 0 (Or.inr hf)) (Nat.zero_le _)
      · obtain ⟨h1, h2⟩ := hlab y z a c d ⟨hy, hz, ha, hc, hd⟩ hv hf
        exact lastTerm_le_mul _ _ _ _ h1 h2
  exact Nat.le_trans step hcap

#print axioms prefixSum_le_cap
end Uniform2754.LightPriceDigits
