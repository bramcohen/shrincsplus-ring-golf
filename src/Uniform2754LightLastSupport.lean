import Uniform2754LightWildPrefix
import Uniform2754LightFitStripSum

/-! UNTESTED. The finite label domain used by `prefixSum` and `bareLast`, `y < q+1-k-x`, `z < q+1-k-x-y`, `a < 1 or 2`, `c < 1 or 2`, `d < 1 or 2`,
as a predicate, and monotonicity of both bounded sums over it. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCost Uniform2754.LightCountBill

/-- UNTESTED. The label tuples read by `prefixSum` and `bareLast`. -/
def LastDomain (q k x y z a c d : Nat) : Prop :=
  y < q+1-k-x ∧ z < q+1-k-x-y ∧ a < (if x == 0 then 1 else 2) ∧ c < (if y == 0 then 1 else 2) ∧ d < (if z == 0 then 1 else 2)

/-- UNTESTED. `prefixSum` is monotone on its label domain. -/
theorem prefixSum_le_of_domain (q k x : Nat) (o o' : Labels) (r r' : Nat) (fee fee' : Labels)
    (h : ∀ y z a c d, LastDomain q k x y z a c d →
      (let v := o y z a c d + r; if v == 0 then 0 else v * fee y z a c d) ≤
      (let v := o' y z a c d + r'; if v == 0 then 0 else v * fee' y z a c d)) :
    prefixSum q k x o r fee ≤ prefixSum q k x o' r' fee' := by
  unfold prefixSum
  apply sumTo_le_sumTo; intro y hy
  apply sumTo_le_sumTo; intro z hz
  apply sumTo_le_sumTo; intro a ha
  apply sumTo_le_sumTo; intro c hc
  apply sumTo_le_sumTo; intro d hd
  exact h y z a c d ⟨hy, hz, ha, hc, hd⟩

/-- UNTESTED. `bareLast` is monotone on its label domain. -/
theorem bareLast_le_of_domain (q k x : Nat) (fee fee' : Labels)
    (h : ∀ y z a c d, LastDomain q k x y z a c d → fee y z a c d ≤ fee' y z a c d) :
    bareLast q k x fee ≤ bareLast q k x fee' := by
  unfold bareLast
  apply sumTo_le_sumTo; intro y hy
  apply sumTo_le_sumTo; intro z hz
  apply sumTo_le_sumTo; intro a ha
  apply sumTo_le_sumTo; intro c hc
  apply sumTo_le_sumTo; intro d hd
  exact h y z a c d ⟨hy, hz, ha, hc, hd⟩

#print axioms prefixSum_le_of_domain
#print axioms bareLast_le_of_domain
end Uniform2754.LightPriceDigits
