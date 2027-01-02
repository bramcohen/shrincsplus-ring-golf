import Uniform2752LargeFirstReadHeadParts

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

theorem assign_nonneg (e : X → X → ℚ) (nn : ∀ x y, 0 ≤ e x y) (S U : Finset X) :
    0 ≤ assignCost e S U :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => nn _ _

theorem assign_split (e : X → X → ℚ) (nn : ∀ x y, 0 ≤ e x y)
    (S U A B : Finset X) (cover : U ⊆ A ∪ B) :
    assignCost e S U ≤ ∑ W ∈ S.powerset,
      assignCost e W A * assignCost e (S \ W) B := by
  have map : ∀ f ∈ injections S U, partOf A f ∈ S.powerset :=
    fun _ _ => mem_powerset.mpr (filter_subset _ _)
  unfold assignCost
  rw [← sum_fiberwise_of_maps_to map]
  refine sum_le_sum fun W hw => ?_
  have sub := mem_powerset.mp hw
  let J := (injections S U).filter fun f => partOf A f = W
  have image : J.image (headParts sub) ⊆ injections W A ×ˢ injections (S \ W) B := by
    intro a ha
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
    exact parts_mem sub cover (mem_filter.mp hf).1 (mem_filter.mp hf).2
  rw [sum_mul]
  simp only [mul_sum]
  rw [← sum_product']
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg image fun a _ _ =>
    mul_nonneg (prod_nonneg fun _ _ => nn _ _) (prod_nonneg fun _ _ => nn _ _))
  rw [sum_image (parts_inj sub).injOn]
  exact le_of_eq (sum_congr rfl fun f _ => parts_prod sub f e)

#print axioms assign_split
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
