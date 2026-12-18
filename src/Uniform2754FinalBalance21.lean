import Uniform2754FinalRows21
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
open Contacts Batch Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

/-- Signed difference in unscaled millionths, without clipping savings. -/
def outsideDelta (j : Fin 44) : ℚ :=
  tableCost (remaining j) * 10^6 - remainderUnits j.val / 100

theorem outsideReference :
    (∑ j ∈ outsideFour, remainderUnits j.val / 100) = 223761/100 := by
  rw [← Finset.sum_div, ← unitSum]
  congr 1
  apply sum_subset (subset_univ _)
  intro j _ hj
  simp [outsideFour] at hj
  have h : j.val = 28 ∨ j.val = 29 ∨ j.val = 30 ∨ j.val = 31 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> rfl

theorem outsideSigned :
    tableCost otherLayers * 10^6 = 223761/100 + ∑ j ∈ outsideFour, outsideDelta j := by
  have h : (∑ j ∈ outsideFour, tableCost (remaining j)) = tableCost otherLayers := by
    rw [remainingSum]
    apply sum_subset (subset_univ _)
    intro j _ hj
    apply coveredZero
    simp [outsideFour] at hj
    unfold covers
    omega
  unfold outsideDelta
  rw [sum_sub_distrib, ← sum_mul, h, outsideReference, add_sub_cancel]

theorem pooledSigned :
    smallBill deepRate ≤ (467218678/10^5)/10^6 ↔
      (∑ i : Fin 26, retainedAt i) + (∑ j ∈ outsideFour, outsideDelta j) ≤
        243457678/10^5 := by
  rw [actual_split, retained_exact, le_div_iff₀ (by norm_num : (0:ℚ) < 10^6),
    add_mul, div_mul_cancel₀ _ (by norm_num), outsideSigned]
  constructor <;> intro h <;> linarith only [h]
#print axioms outsideSigned
#print axioms pooledSigned
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
