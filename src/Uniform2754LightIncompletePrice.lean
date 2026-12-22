import Uniform2754IncompleteD1Cells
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

theorem gap_below_threshold (i : Fin 28) (j : Fin 44) (k : Fin 3)
    (small : i.val+1 < Major.threshold k.val j.val) :
    gapRows j k i = 0 := by
  have zero := Major.zero (k := k) (j := j.val) (n := i.val+1) small
  rw [deepSplit, restSplit] at zero
  unfold gapRows
  refine le_antisymm ?_ (paidNonneg _ _ _)
  linarith only [zero, paidNonneg (shape j.val 3) k (i.val+1),
    paidNonneg (minor j.val) k (i.val+1), paidNonneg (long j.val) k (i.val+1)]

/-- Only physically possible cells require a numerical certificate.
The D1 ledger already proves the sum of the integer allowances. -/
theorem gap_of_active_cells
    (pay : ∀ (i : Fin 28) (j : Fin 44) (k : Fin 3), inRange j → 4 ≤ i.val+1 →
      Major.threshold k.val j.val ≤ i.val+1 →
      Load.commonPrice k i * gapRows j k i * 10^6 ≤
        (_root_.Uniform2754.D1.cells i j k : ℚ) / 10^8) :
    totalCost gapRows ≤ 50813 / 100 := by
  refine _root_.Uniform2754.D1.totalCells
    (fun i j k => Load.commonPrice k i * served gapRows j k i) ?_
  intro i j k
  unfold served
  split
  · rename_i h
    by_cases live : Major.threshold k.val j.val ≤ i.val+1
    · exact pay i j k h.1 h.2 live
    rw [gap_below_threshold i j k (Nat.lt_of_not_ge live), mul_zero, zero_mul]
    positivity
  · rw [mul_zero, zero_mul]
    positivity

#print axioms gap_of_active_cells
#print axioms gapRows_actual
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
