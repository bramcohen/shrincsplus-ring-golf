import Uniform2754HighSourceTail
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
noncomputable section
open Finset Reentry.Uniform2754.HighSource
open scoped Classical
set_option maxHeartbeats 3200000
variable {I : Type} [DecidableEq I]
theorem pairSum (A : Finset I) (r : I → ℚ) (m i : ℕ) :
    (∑ X ∈ A.powersetCard m, (∏ a ∈ X, r a) * subsetCost (A \ X) r i) =
    ((m+i).choose m:ℚ) * subsetCost A r (m+i) := by
  unfold subsetCost
  rw [mul_sum]
  have h (U : Finset I) (hu : U ∈ A.powersetCard (m+i)) :
      ((m+i).choose m:ℚ) * (∏ a ∈ U, r a) = ∑ _ ∈ U.powersetCard m, ∏ a ∈ U,r a := by
    rw [sum_const,nsmul_eq_mul,card_powersetCard,(mem_powersetCard.mp hu).2]
  rw [sum_congr rfl h]
  simp_rw [mul_sum]
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun z _ => ⟨z.1 ∪ z.2,z.1⟩) (fun z _ => ⟨z.2,z.1 \ z.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨X,Y⟩ hz
    obtain ⟨hx,hy⟩ := mem_sigma.mp hz
    obtain ⟨u,s⟩ := mem_powersetCard.mp hx
    obtain ⟨v,t⟩ := mem_powersetCard.mp hy
    have d : Disjoint X Y := disjoint_left.mpr fun a x y => (mem_sdiff.mp (v y)).2 x
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨union_subset u (v.trans sdiff_subset),
      (card_union_of_disjoint d).trans (by rw [s,t])⟩,mem_powersetCard.mpr ⟨subset_union_left,s⟩⟩
  · rintro ⟨U,X⟩ hz
    obtain ⟨hu,hx⟩ := mem_sigma.mp hz
    obtain ⟨u,s⟩ := mem_powersetCard.mp hu
    obtain ⟨v,t⟩ := mem_powersetCard.mp hx
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨v.trans u,t⟩,
      mem_powersetCard.mpr ⟨sdiff_subset_sdiff u (Subset.refl _),
        (card_sdiff_of_subset v).trans (by rw [s,t,Nat.add_sub_cancel_left])⟩⟩
  · rintro ⟨X,Y⟩ hz
    have v : Y ⊆ A \ X := (mem_powersetCard.mp (mem_sigma.mp hz).2).1
    have eq : (X ∪ Y) \ X = Y := by
      ext a
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,fun y => ⟨Or.inr y,(mem_sdiff.mp (v y)).2⟩⟩
    simp only [eq]
  · rintro ⟨U,X⟩ hz
    have v : X ⊆ U := (mem_powersetCard.mp (mem_sigma.mp hz).2).1
    simp only [union_sdiff_of_subset v]
  rintro ⟨X,Y⟩ hz
  have v : Y ⊆ A \ X := (mem_powersetCard.mp (mem_sigma.mp hz).2).1
  have d : Disjoint X Y := disjoint_left.mpr fun a x y => (mem_sdiff.mp (v y)).2 x
  exact (prod_union d).symm
end
noncomputable section
open Finset Reentry.Uniform2754.HighSource
open scoped Classical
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
end
noncomputable section
open Finset Reentry.Uniform2754.HighSource
open scoped Classical
set_option maxHeartbeats 3200000
variable {I : Type} [DecidableEq I]

theorem pairOrder (A : Finset I) (r : I → ℚ) (m i : ℕ) :
    (m.factorial:ℚ) * (∑ X ∈ A.powersetCard m,
      (∏ a ∈ X, r a) * orderedCost (A \ X) r i) = orderedCost A r (m+i) := by
  have card : ((m+i).choose m:ℚ) * m.factorial * i.factorial = (m+i).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ m+i by omega)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  unfold orderedCost
  rw [←card]
  simp_rw [mul_left_comm (∏ a ∈ _, r a) (i.factorial:ℚ)]
  rw [←mul_sum,pairSum]
  ring

def activeCost (A B : Finset I) (r : I → ℚ) (m f : ℕ) :=
  ∑ i ∈ range (f+1), (f.choose i:ℚ) * orderedCost A r (m+i) * orderedCost B r (f-i)

theorem pricedOrder (A B : Finset I) (sep : Disjoint A B) (r : I → ℚ) (m f : ℕ) :
    (m.factorial:ℚ) * (∑ X ∈ A.powersetCard m,
      (∏ a ∈ X, r a) * orderedCost ((A \ X) ∪ B) r f) = activeCost A B r m f := by
  have eq (X : Finset I) := orderedCombine (A \ X) B (sep.mono_left sdiff_subset) r f
  simp_rw [eq,mul_sum]
  rw [sum_comm]
  unfold activeCost
  refine sum_congr rfl fun i _ => ?_
  rw [←pairOrder]
  simp_rw [mul_sum,sum_mul]
  refine sum_congr rfl fun X _ => ?_
  ring
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
