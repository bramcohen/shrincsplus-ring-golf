import Uniform2754HighSourceTail
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Reentry.Uniform2754.HighSource
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
variable {I : Type} [DecidableEq I]

theorem orderedCombine (A B : Finset I) (sep : Disjoint A B) (r : I → ℚ) (f : ℕ) :
    orderedCost (A ∪ B) r f =
    ∑ i ∈ range (f+1), (f.choose i:ℚ) * orderedCost A r i * orderedCost B r (f-i) := by
  have key (X : Finset I) (hx : X ∈ (A ∪ B).powersetCard f) :
      (X ∩ A).card ∈ range (f+1) := by
    rw [mem_range, Nat.lt_succ_iff,←(mem_powersetCard.mp hx).2]
    exact card_le_card inter_subset_left
  unfold orderedCost subsetCost
  rw [←sum_fiberwise_of_maps_to key,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  have h : (f.choose i:ℚ) * i.factorial * (f-i).factorial = f.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
  rw [←h]
  let V := (A ∪ B).powersetCard f
  have eq : (∑ X ∈ V with (X ∩ A).card = i, ∏ a ∈ X, r a) =
      (∑ X ∈ A.powersetCard i, ∏ a ∈ X, r a) * ∑ Y ∈ B.powersetCard (f-i), ∏ a ∈ Y, r a := by
    rw [sum_mul_sum,←sum_product']
    refine sum_bij' (fun S _ => (S ∩ A,S ∩ B)) (fun z _ => z.1 ∪ z.2) ?_ ?_ ?_ ?_ ?_
    · intro S hs
      obtain ⟨u,v⟩ := mem_filter.mp hs
      obtain ⟨sub,card⟩ := mem_powersetCard.mp u
      have h := card_union_of_disjoint (sep.mono (inter_subset_right (s₁:=S)) (inter_subset_right (s₁:=S)))
      rw [←inter_union_distrib_left,inter_eq_left.mpr sub,v,card] at h
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,v⟩,
        mem_powersetCard.mpr ⟨inter_subset_right,by change (S ∩ B).card=f-i;omega⟩⟩
    · rintro ⟨X,Y⟩ hz
      obtain ⟨hx,hy⟩ := mem_product.mp hz
      obtain ⟨u,s⟩ := mem_powersetCard.mp hx
      obtain ⟨v,t⟩ := mem_powersetCard.mp hy
      have eq : (X ∪ Y) ∩ A = X := by
        rw [union_inter_distrib_right,inter_eq_left.mpr u,disjoint_iff_inter_eq_empty.mp
          (sep.symm.mono_left v),union_empty]
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset_union u v,?_⟩,?_⟩
      · rw [card_union_of_disjoint (sep.mono u v),s,t,Nat.add_sub_of_le le]
      · rw [eq,s]
    · intro S hs
      exact (inter_union_distrib_left S A B).symm.trans
        (inter_eq_left.mpr (mem_powersetCard.mp (mem_filter.mp hs).1).1)
    · rintro ⟨X,Y⟩ hz
      have u : X ⊆ A := (mem_powersetCard.mp (mem_product.mp hz).1).1
      have v : Y ⊆ B := (mem_powersetCard.mp (mem_product.mp hz).2).1
      apply Prod.ext <;> simp only [union_inter_distrib_right,inter_eq_left.mpr u,inter_eq_left.mpr v,
        disjoint_iff_inter_eq_empty.mp (sep.symm.mono_left v),
        disjoint_iff_inter_eq_empty.mp (sep.mono_left u),union_empty,empty_union]
    intro S hs
    rw [←prod_union (sep.mono inter_subset_right inter_subset_right),
      ←inter_union_distrib_left,inter_eq_left.mpr (mem_powersetCard.mp (mem_filter.mp hs).1).1]
  rw [eq]
  ring
#print axioms orderedCombine
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
