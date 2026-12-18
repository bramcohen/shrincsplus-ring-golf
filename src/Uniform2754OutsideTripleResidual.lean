import Uniform2754OrdinaryHistorySplitThree
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

/-- One physical event per outcome, even when several ordered triples witness it. -/
def physicalThree (j : Fin 44) : Rates := fun k i =>
  if i.val+1 ≤ 2 then 0 else
    if inRange j then occurrenceCost (shape j.val 3) k (i.val+1) else 0

def actualThree : ℚ := ∑ j : Fin 44, tableCost (physicalThree j)

theorem actualRow (j : Fin 44) :
    tableCost (remaining j) = tableCost (physicalThree j) + tableCost (residual j) := by
  rw [←tablePlus]
  apply congrArg tableCost
  funext k i
  by_cases h : i.val+1 ≤ 2
  · simp only [remaining,physicalThree,residual,if_pos h,add_zero]
  by_cases z : inRange j
  · have nc : ¬covers j := by unfold covers; unfold inRange at z; omega
    simp only [remaining,physicalThree,residual,if_neg h,if_pos z,if_neg nc,deepSplit]
  simp only [physicalThree,residual,if_neg h,if_neg z,zero_add]

theorem actualSplit : tableCost otherLayers = actualThree + totalResidual := by
  rw [remainingSum,actualThree,totalResidual,←sum_add_distrib]
  exact sum_congr rfl (fun j _ => actualRow j)

theorem actualLe : actualThree ≤ totalOrdered := by
  have h := wholePrice
  rw [actualSplit] at h
  exact le_of_add_le_add_right h

theorem orderedExcess : totalOrdered + totalResidual - tableCost otherLayers =
    totalOrdered - actualThree := by
  rw [actualSplit,add_sub_add_right_eq_sub]

#print axioms actualSplit
#print axioms actualLe
#print axioms orderedExcess
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
