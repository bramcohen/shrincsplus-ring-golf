import HeavyHeadInjection2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

open _root_.Short2755.Primary.RootGame.Alias29.Contacts.RootElim

namespace Head

def weight (v : Root X) (P : X → ℚ) (m : Finset X) := v.coeff m * ∏ x ∈ m, P x

theorem weight_nn (v : Root X) {P : X → ℚ} (hp : ∀ x, 0 ≤ P x) (m : Finset X) :
    0 ≤ weight v P m := mul_nonneg (v.hc m) (prod_nonneg fun x _ => hp x)

theorem inject_sum (v : Root X) (R S m : Finset X) :
    (∑ f ∈ (matchings R).filter (fun f => residual R f = S) with tails f ⊆ m,
      edges v.edge R f) ≤
      ∑ g ∈ Model.injections m (R \ S), ∏ y ∈ R \ S, (model v).edge (g y) y := by
  let I := ((matchings R).filter fun f => residual R f = S).filter fun f => tails f ⊆ m
  have sub : I.image (extend R) ⊆ Model.injections m (R \ S) := by
    intro g hg
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    obtain ⟨h,t⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_univ _,fixed (mem_filter.mp h).1 (mem_filter.mp h).2 t⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun g _ _ =>
    prod_nonneg fun y _ => Model.edge_nonneg (hyp v) (g y) y))
  rw [sum_image (extend_inj R).injOn]
  exact le_of_eq (sum_congr rfl fun f hf =>
    edge_eq v f (mem_filter.mp (mem_filter.mp hf).1).2)

theorem inject_bound (v : Root X) (R S : Finset X) (P : X → ℚ) (hp : ∀ x, 0 ≤ P x) :
    (∑ f ∈ matchings R with residual R f = S,
        acquire v.coeff P (tails f) * edges v.edge R f) ≤
      ∑ m ∈ (model v).Mon 0, weight v P m *
        ∑ g ∈ Model.injections m (R \ S), ∏ y ∈ R \ S, (model v).edge (g y) y := by
  simp only [acquire,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  change _ ≤ ∑ m ∈ univ.filter (fun m => v.coeff m ≠ 0), _
  conv_rhs => rw [sum_filter]
  refine sum_le_sum fun m _ => ?_
  by_cases h : v.coeff m = 0
  · simp [h]
  rw [if_pos h,← sum_filter,← mul_sum]
  exact mul_le_mul_of_nonneg_left (inject_sum v R S m) (weight_nn v hp m)

theorem joint (v : Root X) (P a d u : X → ℚ) (D : Finset X)
    (hp : ∀ x, 0 ≤ P x) (a1 : ∀ x, 1 ≤ a x) (d0 : ∀ y, 0 ≤ d y)
    (cap : ∀ m ∈ (model v).Mon 0, ∀ y,
      ∑ x ∈ m ∩ D, (model v).reduced a y (some x) ≤ d y)
    (pay : ∀ W, ∑ m ∈ (model v).Mon 0,
      weight v P m * (∏ x ∈ m, a x) * (model v).residual a (m \ D) W ≤
        v.H * ∏ y ∈ W, u y) :
    jointHeads v P (fun y => u y + d y) := by
  intro R S _
  exact (inject_bound v R S P hp).trans
    (Model.donors (v := (0 : Fin 1)) (D := D) (hyp v) a1 (weight_nn v hp) d0
      (fun m hm y _ => cap m hm y) (fun W _ => pay W))

end Head

#print axioms Head.weight_nn
#print axioms Head.inject_sum
#print axioms Head.inject_bound
#print axioms Head.joint
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
