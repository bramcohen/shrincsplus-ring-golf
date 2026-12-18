import Uniform2754OrdinaryHistoryOmitRoll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
open Contacts Batch Finset Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 13000

def commonTotal := tableCost (fun t _ => Load.unitCap t)

def listTotal := ((List.finRange 3).map fun t =>
  ((List.finRange 28).map fun i => Load.commonPrice t i * Load.unitCap t).sum).sum

theorem listCommon : commonTotal = listTotal := by
  unfold commonTotal tableCost listTotal
  rw [←List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [←List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]

theorem commonUpper : commonTotal ≤ 1574*10^30 := by
  rw [listCommon]
  decide +kernel

def errorRate (k : ℕ) (z : ℚ) : Rates := fun t _ => Load.unitCap t * (4*surcharge 7 k z)

theorem errorCost (k : ℕ) (z : ℚ) :
    tableCost (errorRate k z) = commonTotal * (4*surcharge 7 k z) := by
  unfold errorRate commonTotal tableCost
  simp only [sum_mul,mul_assoc]

theorem error26 : tableCost (errorRate 26 1664) ≤ (123:ℚ)/1000/10^6 := by
  rw [errorCost,surcharge]
  have p : 0 ≤ err 26 1664 := errPos (by norm_num)
  apply (mul_le_mul_of_nonneg_right commonUpper (by positivity)).trans
  norm_num
  linarith [err26]

theorem error27 : tableCost (errorRate 27 3456) ≤ (1:ℚ)/19000/10^6 := by
  rw [errorCost,surcharge]
  have p : 0 ≤ err 27 3456 := errPos (by norm_num)
  apply (mul_le_mul_of_nonneg_right commonUpper (by positivity)).trans
  norm_num
  linarith [err27]

#print axioms commonUpper
#print axioms error26
#print axioms error27
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
