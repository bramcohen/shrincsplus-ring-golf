import Uniform2754LightInvoiceCells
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

/-- The two components can use distinct certificates. No long
price is needed below load ten, and no minor price below five. -/
theorem complete_of_cells (u v : CellUnits)
    (shortPay : ∀ (i : Fin 28) (j : Fin 44) (k : Fin 3), inRange j → 5 ≤ i.val+1 →
      8 < k.val+j.val+(i.val+1) →
      10^6 * Load.commonPrice k i * occurrenceCost (minor j.val) k (i.val+1) ≤
        (u i j k : ℚ) / 10^12)
    (longPay : ∀ (i : Fin 28) (j : Fin 44) (k : Fin 3), inRange j → 10 ≤ i.val+1 →
      10^6 * Load.commonPrice k i * occurrenceCost (long j.val) k (i.val+1) ≤
        (v i j k : ℚ) / 10^12)
    (room : unitTotal u + unitTotal v ≤ 376549258 * 10^6) :
    totalCost otherRows ≤ (Prices.targets exactRows).complete := by
  refine (totalCost_of_cells otherRows (fun i j k => u i j k + v i j k) ?_).trans ?_
  · intro i j k hj _
    rw [otherRows, mul_add, Nat.cast_add, add_div]
    apply add_le_add
    · by_cases h : 5 ≤ i.val+1 ∧ 8 < k.val+j.val+(i.val+1)
      · exact shortPay i j k hj h.1 h.2
      rw [minor_inactive j hj k i h, mul_zero]
      positivity
    · by_cases h : 10 ≤ i.val+1
      · exact longPay i j k hj h
      rw [longZero j hj _ k (by omega), mul_zero]
      positivity
  · have total : unitTotal (fun i j k => u i j k + v i j k) = unitTotal u + unitTotal v := by
      simp only [unitTotal, sum_add_distrib]
    rw [total, div_le_iff₀ (by norm_num : (0 : ℚ) < 10^12)]
    have limit : ((unitTotal u + unitTotal v : ℕ) : ℚ) ≤ 376549258 * 10^6 := by
      exact_mod_cast room
    exact limit.trans (by unfold Prices.targets; norm_num)

#print axioms complete_of_cells
#print axioms minor_inactive
#print axioms completeRows_actual
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
