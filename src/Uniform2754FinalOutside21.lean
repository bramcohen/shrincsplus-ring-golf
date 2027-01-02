import Uniform2754FinalLoads21
import Uniform2754OrdinaryHistoryOther
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
open Contacts Batch Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

def outsideFour := (univ : Finset (Fin 44)).filter (fun j => j.val < 28 ∨ 31 < j.val)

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

#print axioms outsideReference
#print axioms outsideSigned
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
