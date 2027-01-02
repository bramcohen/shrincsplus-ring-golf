import HeavyJointHeads2752
import Uniform2752InteriorBandDonors

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

open _root_.Short2755.Primary.RootGame.Alias29.Contacts.RootElim

namespace Head
def extend (R : Finset X) (f : R → Option X) (y : X) :=
  if hy : y ∈ R then f ⟨y,hy⟩ else none

theorem extend_inj (R : Finset X) : Function.Injective (extend R) := by
  intro f g eq
  funext y
  simpa only [extend,dif_pos y.property] using congrFun eq y.val

theorem fixed {R S m : Finset X} {f : R → Option X}
    (hm : f ∈ matchings R) (hs : residual R f = S) (ht : tails f ⊆ m) :
    Model.Fixed m (R \ S) (extend R f) := by
  subst S
  refine ⟨?_,?_,?_⟩
  · intro y
    by_cases h : y ∈ R <;> simp [extend,residual,h]
  · intro y x hx
    unfold extend at hx
    split at hx
    · next hy => exact ht (mem_filter.mpr ⟨mem_univ _,⟨y,hy⟩,hx⟩)
    · contradiction
  · intro y z x hy hz
    unfold extend at hy hz
    split at hy <;> try contradiction
    split at hz <;> try contradiction
    exact congrArg Subtype.val ((mem_filter.mp hm).2 _ _ x hy hz)

def model (v : Root X) : Model X (Fin 1) where
  root _ := some 0
  Y := ∅
  Mon _ := univ.filter fun m => v.coeff m ≠ 0
  κ _ := v.coeff
  δ := v.edge
  a _ := 1
  B := 1

theorem hyp (v : Root X) :
    (model v).Hyp (fun _ => ∑ m, v.coeff m) (fun _ => 1) where
  B0 := zero_lt_one
  κ0 _ := v.hc
  δ0 := v.hd
  a0 _ := zero_le_one
  Y0 := by simp [model]
  mon := by intro t _ _ _ _; rw [Subsingleton.elim t 0]; rfl
  sel := by
    intro t J _
    simp only [model,div_one,prod_const_one,mul_one]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun m _ _ => v.hc m)

theorem edge_eq (v : Root X) {R S : Finset X} (f : R → Option X)
    (hs : residual R f = S) :
    edges v.edge R f = ∏ y ∈ R \ S, (model v).edge (extend R f y) y := by
  have full : edges v.edge R f = ∏ y ∈ R, (model v).edge (extend R f y) y := by
    rw [← prod_attach]
    refine prod_congr rfl fun y _ => ?_
    simp only [extend,dif_pos y.property]
    cases f y <;> simp [choice,Model.edge,model]
  rw [full]
  symm
  refine prod_subset sdiff_subset fun y hy hn => ?_
  have h : y ∈ S := by simpa [hy] using hn
  rw [← hs] at h
  rw [extend,dif_pos hy,(mem_filter.mp h).2 hy]
  rfl

end Head

#print axioms Head.extend_inj
#print axioms Head.fixed
#print axioms Head.hyp
#print axioms Head.edge_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
