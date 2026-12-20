import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Positivity

/-! A rebate can choose any one released lane per block. It need not
predict the most expensive final release in the block. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
variable {I B : Type} [DecidableEq I] [DecidableEq B]

theorem rebate_bound (R payback : Finset I) (blocks : Finset B) (group : I → B)
    (fee : I → ℚ) (best : B → ℚ) (sub : payback ⊆ R)
    (nn : ∀ i ∈ R, 0 ≤ fee i) (large : ∀ b ∈ blocks, 1 ≤ best b)
    (valid : ∀ i ∈ payback, group i ∈ blocks)
    (inj : Set.InjOn group ↑payback) (dominates : ∀ i ∈ payback, fee i ≤ best (group i)) :
    (∏ i ∈ R, fee i) / (∏ b ∈ blocks, best b) ≤ ∏ i ∈ R \ payback, fee i := by
  have pos : 0 < ∏ b ∈ blocks, best b :=
    prod_pos fun b hb => lt_of_lt_of_le zero_lt_one (large b hb)
  rw [div_le_iff₀ pos,←prod_sdiff sub]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i hi => nn i (mem_sdiff.mp hi).1)
  have image_sub : payback.image group ⊆ blocks := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact valid i hi
  refine le_trans ?_ (prod_le_prod_of_subset_of_one_le image_sub (fun b hb => zero_le_one.trans (large b (image_sub hb))) (fun b hb _ => large b hb))
  rw [prod_image inj]
  exact prod_le_prod (fun i hi => nn i (sub hi)) dominates

#print axioms rebate_bound
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
