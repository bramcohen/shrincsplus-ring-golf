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

open _root_.Alias29.Digest (Ticket)

/-- Every minor witness uses at least four places and leaves one more
unoccupied. Its age also rules out the earliest columns. -/
theorem minor_inactive (j : Fin 44) (hj : inRange j) (k : Fin 3) (i : Fin 28)
    (off : ¬ (5 ≤ i.val+1 ∧ 8 < k.val+j.val+(i.val+1))) :
    occurrenceCost (minor j.val) k (i.val+1) = 0 := by
  have no (a : Bucket (i.val+1)) (r : Ticket) : ¬minor j.val k (i.val+1) a r := by
    intro e
    obtain ⟨m, lo, hi, h⟩ := minorWitness e
    have strict := Major.strictShape h (by omega) (hj.2.trans (by decide)) i.isLt
    have age := shapeAge h
    exact off (by omega)
  simp [occurrenceCost, Masks.ind, no, avgConst]

#print axioms minor_inactive
#print axioms completeRows_actual
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
