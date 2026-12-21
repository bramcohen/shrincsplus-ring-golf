import Uniform2754OrderedExtraMean
namespace Uniform2754.PriceBridge.OrderedReserve.Conditional
open Finset
open scoped Classical
noncomputable section

variable {I X : Type} [DecidableEq I] [Fintype I]



theorem meanCover {J : Type} (K : Finset J) (U : I → Finset X) (V : J → I → Finset X)
    (F : (I → X) → ℚ) (nn : ∀ a,0 ≤ F a) (weight : J → ℚ)
    (cover : ∀ a∈Fintype.piFinset U,∃ j∈K,a∈Fintype.piFinset (V j))
    (mass : ∀ j∈K,((Fintype.piFinset (V j)).card:ℚ) =
      (Fintype.piFinset U).card * weight j)
    (one : (Fintype.piFinset U).Nonempty) :
    mean U F ≤ ∑ j∈K,weight j * mean (V j) F := by
  have pos : (0:ℚ) < (Fintype.piFinset U).card := Nat.cast_pos.mpr (card_pos.mpr one)
  rw [mean,div_le_iff₀ pos,sum_mul]
  let D := fun j => Fintype.piFinset (V j)
  calc
    _ ≤ ∑ a∈Fintype.piFinset U, ∑ j∈K, if a∈D j then F a else 0 := by
      apply sum_le_sum
      intro a ha
      obtain ⟨j,hj,inc⟩ := cover a ha
      exact le_trans (le_of_eq (if_pos inc).symm)
        (single_le_sum (f:=fun r => if a∈D r then F a else 0)
          (fun _ _ => by split;exact nn _;exact le_rfl) hj)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro j hj
      rw [←sum_filter]
      refine le_trans (b:=∑ a∈D j,F a)
        (sum_le_sum_of_subset_of_nonneg (fun a ha => (mem_filter.mp ha).2)
          (fun a _ _ => nn a)) ?_
      rw [mul_comm (weight j),mul_assoc,mul_comm (weight j),←mass j hj]
      by_cases empty : (D j).card=0
      · have eq := card_eq_zero.mp empty
        change _ ≤ _ * ((D j).card:ℚ)
        rw [empty,Nat.cast_zero,mul_zero,eq,sum_empty]
      exact le_of_eq (div_mul_cancel₀ (∑ a∈D j,F a) (Nat.cast_ne_zero.mpr empty)).symm

theorem boxCard {J : Type} (U : I → Finset X) (V : I → J → Finset X)
    (weight : I → J → ℚ) (z : I → J)
    (mass : ∀ i,((V i (z i)).card:ℚ) = (U i).card * weight i (z i)) :
    ((Fintype.piFinset (fun i => V i (z i))).card:ℚ) =
      (Fintype.piFinset U).card * ∏ i,weight i (z i) := by
  rw [Fintype.card_piFinset,Fintype.card_piFinset,Nat.cast_prod,Nat.cast_prod,←prod_mul_distrib]
  exact prod_congr rfl fun i _ => mass i
#print axioms meanCover
#print axioms boxCard
end
end Uniform2754.PriceBridge.OrderedReserve.Conditional
