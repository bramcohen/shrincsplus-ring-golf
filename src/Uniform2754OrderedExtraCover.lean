import Uniform2754OrderedExtraMean
namespace Uniform2754.PriceBridge.OrderedReserve.Conditional
open Finset
open scoped Classical
noncomputable section

variable {I X : Type} [DecidableEq I] [Fintype I]


theorem extraCard (U : I → Finset X) (T : Finset X) :
    ((Fintype.piFinset (extra T U)).card:ℚ) =
      (Fintype.piFinset U).card * (T.card:ℚ) := by
  simpa only [sum_const,nsmul_eq_mul,mul_one,card_product,Nat.cast_mul]
    using (extraSum T U (fun _ => 1)).symm

theorem extraCover {J : Type} (K : Finset J) (T : Finset X) (D : J → Finset X)
    (U : I → Finset X) (F : (Option I → X) → ℚ) (nn : ∀ a,0 ≤ F a)
    (weight : J → ℚ) (positive : ∀ j∈K,0≤weight j)
    (cover : ∀ x∈T,∃ j∈K,x∈D j)
    (mass : ∀ j∈K,((D j).card:ℚ) ≤ T.card * weight j) :
    mean (extra T U) F ≤ ∑ j∈K,weight j * mean (extra (D j) U) F := by
  by_cases zero : (Fintype.piFinset (extra T U)).card = 0
  · rw [mean,zero,Nat.cast_zero,div_zero]
    exact sum_nonneg fun j hj => mul_nonneg (positive j hj)
      (div_nonneg (sum_nonneg fun _ _ => nn _) (Nat.cast_nonneg _))
  have pos := Nat.cast_pos (α:=ℚ) |>.mpr (Nat.pos_of_ne_zero zero)
  rw [mean,div_le_iff₀ pos,sum_mul]
  let V := fun j => Fintype.piFinset (extra (D j) U)
  calc
    _ ≤ ∑ a∈Fintype.piFinset (extra T U), ∑ j∈K, if a∈V j then F a else 0 := by
      apply sum_le_sum
      intro a ha
      have old := Fintype.mem_piFinset.mp ha
      obtain ⟨j,hj,mem⟩ := cover (a none) (old none)
      have inc : a∈V j := by
        apply Fintype.mem_piFinset.mpr
        rintro (_|i)
        · exact mem
        exact old (some i)
      exact le_trans (le_of_eq (if_pos inc).symm)
        (single_le_sum (f:=fun r => if a∈V r then F a else 0)
          (fun _ _ => by split;exact nn _;exact le_rfl) hj)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro j hj
      rw [←sum_filter]
      refine le_trans (b:=∑ a∈V j,F a)
        (sum_le_sum_of_subset_of_nonneg (fun a ha => (mem_filter.mp ha).2)
          (fun a _ _ => nn a)) ?_
      by_cases empty : (V j).card=0
      · have eq := card_eq_zero.mp empty
        change _ ≤ weight j * ((∑ a∈V j,F a) / (V j).card) * _
        rw [eq,sum_empty,zero_div,mul_zero,zero_mul]
      have ne : ((V j).card:ℚ)≠0 := Nat.cast_ne_zero.mpr empty
      have eq : (∑ a∈V j,F a) = mean (extra (D j) U) F * (V j).card :=
        (div_mul_cancel₀ _ ne).symm
      rw [eq,mul_comm (weight j),mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (sum_nonneg fun _ _ => nn _) (Nat.cast_nonneg _))
      unfold V
      rw [extraCard,extraCard,mul_comm (weight j),mul_assoc]
      exact mul_le_mul_of_nonneg_left (mass j hj) (Nat.cast_nonneg _)
#print axioms extraCover
end
end Uniform2754.PriceBridge.OrderedReserve.Conditional
