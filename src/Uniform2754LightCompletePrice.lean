import Uniform2754ChainPhysicalInvoiceSplit

/-! UNTESTED. A long row between loads four and nine costs zero.
Thus the combined panel and the two existing ledgers agree exactly. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

theorem completeRows_actual :
    totalCost otherRows = (outsideMinor + outsideLong) * 10^6 := by
  rw [totalCost, ← arrange, outsideMinor, outsideLong, ← sum_add_distrib]
  refine congrArg (fun x : ℚ => x * 10^6) (sum_congr rfl ?_)
  intro j _
  rw [← tablePlus]
  apply congrArg tableCost
  funext k i
  by_cases h : inRange j
  · simp only [served, insideRow, otherRows, h, true_and]
    by_cases lo : 4 ≤ i.val+1
    · rw [if_pos lo, if_pos lo]
      by_cases large : 10 ≤ i.val+1
      · rw [if_pos large]
      rw [if_neg large, longZero j h _ k (by omega)]
    simp only [if_neg lo, if_neg (show ¬10 ≤ i.val+1 by omega), add_zero]
  simp only [served, insideRow, h, false_and, if_false, add_zero]

#print axioms completeRows_actual
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
