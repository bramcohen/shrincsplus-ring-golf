import Uniform2752LargeFirstReadHeadSplit

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

theorem assign_embed {k n : ℕ} (e : X → X → ℚ) (nn : ∀ x y, 0 ≤ e x y)
    (S U : Finset X) (v : Fin n ≃ ↥S) (src : Fin k → X)
    (cover : U ⊆ univ.image src) :
    assignCost e S U ≤ ∑ g : Fin n ↪ Fin k, ∏ j, e (src (g j)) (v j).val := by
  let encode := fun (g : Fin n ↪ Fin k) (y : ↥S) => src (g (v.symm y))
  let val := fun f : ↥S → X => ∏ y, e (f y) y.val
  have sub : injections S U ⊆ univ.image encode := by
    intro f hf
    obtain ⟨inj,mem⟩ := (mem_filter.mp hf).2
    have hit (j : Fin n) : ∃ a, src a = f (v j) := by
      obtain ⟨a,_,eq⟩ := mem_image.mp (cover (mem (v j)))
      exact ⟨a,eq⟩
    choose g eq using hit
    have gi : Function.Injective g := by
      intro i j h
      exact v.injective (inj ((eq i).symm.trans ((congrArg src h).trans (eq j))))
    refine mem_image.mpr ⟨⟨g,gi⟩,mem_univ _,?_⟩
    funext y
    exact (eq (v.symm y)).trans (congrArg f (v.apply_symm_apply y))
  have pos (f : ↥S → X) : 0 ≤ val f := prod_nonneg fun _ _ => nn _ _
  unfold assignCost
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub fun f _ _ => pos f) ?_
  refine (sum_image_le_of_nonneg (fun f _ => pos f)).trans ?_
  refine le_of_eq (sum_congr rfl fun g _ => ?_)
  unfold val
  rw [← Equiv.prod_comp v]
  simp [encode]

#print axioms assign_embed
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
