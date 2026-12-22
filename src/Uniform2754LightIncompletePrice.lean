import Uniform2754ChainPhysicalInvoiceSplit

/-! UNTESTED. The gap ledger includes load three. Its residual is
nonpositive there and both complete terms vanish. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

theorem served_gapRows (j : Fin 44) : served gapRows j = insideRow gapAt 3 j := by
  funext k i
  by_cases h : inRange j
  · simp only [served, gapRows, insideRow, h, true_and]
    by_cases lo : 4 ≤ i.val+1
    · rw [if_pos lo, if_pos (show 3 ≤ i.val+1 by omega)]
    have tiny := interiorTiny (t := j.val) (n := i.val+1)
      (h.2.trans (by decide)) (by omega) k
    rw [restSplit, minorZero _ _ k (by omega), longZero j h _ k (by omega),
      zero_add, zero_add] at tiny
    have zero := le_antisymm tiny (paidNonneg _ _ _)
    simp only [if_neg lo, zero, ite_self]
  simp only [served, insideRow, h, false_and, if_false]

theorem gapRows_actual : totalCost gapRows = outsideGap * 10^6 := by
  rw [totalCost, ← arrange, outsideGap]
  simp_rw [served_gapRows]

#print axioms gapRows_actual
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
