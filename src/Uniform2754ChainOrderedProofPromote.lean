import Uniform2754HighSourceTail
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Reentry.Uniform2754.HighSource
open scoped Classical
noncomputable section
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
#print axioms pairSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
