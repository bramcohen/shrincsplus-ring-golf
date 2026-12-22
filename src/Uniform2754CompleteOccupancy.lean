import Uniform2754CompleteOmit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Projected
open Finset
set_option maxHeartbeats 800000
variable {α : Type} [DecidableEq α]

/-- Charge all occupied sets containing the prescribed markers, once each. -/
theorem occupied (U T : Finset α) (sub : T ⊆ U) (L : ℕ) (F : ℕ → ℚ) :
    ∑ A ∈ U.powerset with T ⊆ A, F A.card / (L : ℚ)^A.card =
      contraction U.card T.card L F := by
  have maps : ∀ A ∈ U.powerset.filter (fun A => T ⊆ A), A.card ∈ Icc T.card U.card := by
    intro A ha
    obtain ⟨hu,ht⟩ := mem_filter.mp ha
    exact mem_Icc.mpr ⟨card_le_card ht,card_le_card (mem_powerset.mp hu)⟩
  rw [← sum_fiberwise_of_maps_to maps,contraction]
  refine sum_congr rfl fun h hh => ?_
  have hr := (mem_Icc.mp hh).1
  have sets : ∑ A ∈ (U.powerset.filter (fun A => T ⊆ A)).filter (fun A => A.card = h),
      F A.card / (L : ℚ)^A.card =
      ∑ _ ∈ (U \ T).powersetCard (h-T.card), F h / (L : ℚ)^h := by
    refine sum_bij' (fun A _ => A \ T) (fun B _ => T ∪ B) ?_ ?_ ?_ ?_ ?_
    · intro A ha
      obtain ⟨ha1,eq⟩ := mem_filter.mp ha
      obtain ⟨hu,ht⟩ := mem_filter.mp ha1
      exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (mem_powerset.mp hu) (Subset.refl _),
        by rw [card_sdiff_of_subset ht,eq]⟩
    · intro B hb
      obtain ⟨hu,he⟩ := mem_powersetCard.mp hb
      have d : Disjoint T B := disjoint_left.mpr fun i ht hi => (mem_sdiff.mp (hu hi)).2 ht
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
        (union_subset sub (hu.trans sdiff_subset)),subset_union_left⟩,
        by rw [card_union_of_disjoint d,he,Nat.add_sub_of_le hr]⟩
    · intro A ha
      exact union_sdiff_of_subset (mem_filter.mp (mem_filter.mp ha).1).2
    · intro B hb
      have hu := (mem_powersetCard.mp hb).1
      ext i
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,fun hi => ⟨Or.inr hi,(mem_sdiff.mp (hu hi)).2⟩⟩
    · intro A ha
      rw [(mem_filter.mp ha).2]
  rw [sets,sum_const,nsmul_eq_mul,card_powersetCard,card_sdiff_of_subset sub,
    ← Nat.cast_mul,placements U.card hr,Nat.cast_mul]
  have hp : (h.factorial : ℚ) ≠ 0 := by positivity
  simp only [div_eq_mul_inv]
  ring_nf
  field_simp

/-- Exchange the two finite sums before using the occupancy count.
The constant term remains even when there are no marked owners. -/
theorem collect (U M : Finset α) (sub : M ⊆ U) (L : ℕ) (F : ℕ → ℚ)
    (W : Finset α → ℚ) :
    ∑ A ∈ U.powerset, (1 + ∑ T ∈ marked (M ∩ A), W T) * (F A.card / (L : ℚ)^A.card) =
      contraction U.card 0 L F +
      ∑ T ∈ marked M, W T * contraction U.card T.card L F := by
  have split (A : Finset α) :
      marked (M ∩ A) = (marked M).filter (fun T => T ⊆ A) := by
    ext T
    simp only [marked,mem_filter,mem_powerset,subset_inter_iff]
    tauto
  have base : ∑ A ∈ U.powerset, F A.card / (L : ℚ)^A.card =
      contraction U.card 0 L F := by
    simpa using occupied U ∅ (empty_subset _) L F
  simp_rw [split, sum_filter, add_mul, one_mul, sum_mul, ite_mul, zero_mul]
  rw [sum_add_distrib,base,sum_comm (s := U.powerset)]
  apply congrArg (_ + ·)
  refine sum_congr rfl fun T ht => ?_
  have h := (mem_powerset.mp (mem_filter.mp ht).1).trans sub
  rw [← occupied U T h L F, mul_sum, sum_filter]

#print axioms occupied
#print axioms collect
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Projected
