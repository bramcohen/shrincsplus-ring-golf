import Uniform2754OutsideTripleResidualGate
import Uniform2754OutsideTripleResidualScreen
import Uniform2754FinalOccurrence21
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

theorem paidNonneg (A : Occurrence) (k : Fin 3) (n : ℕ) :
    0 ≤ occurrenceCost A k n := by
  unfold occurrenceCost avg
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro a _
  apply mul_nonneg (Load.capPos _) (div_nonneg _ (Nat.cast_nonneg _))
  apply sum_nonneg
  intro r _
  exact ite_nonneg zero_le_one le_rfl

theorem screenBill : 50000 / 10^6 ≤ smallBill (occurrenceCost screen) := by
  let f (k : Fin 3) (i : Fin 28) := Load.commonPrice k i * occurrenceCost screen k (i.val+1)
  have nn (k : Fin 3) (i : Fin 28) : 0 ≤ f k i := by
    exact mul_nonneg (by unfold Load.commonPrice Load.common; positivity) (paidNonneg ..)
  have a : f 0 9 ≤ ∑ i, f 0 i := single_le_sum (fun i _ => nn 0 i) (mem_univ _)
  have b : ∑ i, f 0 i ≤ ∑ k, ∑ i, f k i :=
    single_le_sum (fun k _ => sum_nonneg (fun i _ => nn k i)) (mem_univ 0)
  exact screenTooLarge.trans (a.trans b)

theorem rawGuard (k : Fin 3) (n : ℕ) :
    deepRate k n ≤ Load.unitCap k * guardOnly n := by
  refine le_trans ?_ (upperGuard k n)
  rw [regularSplit,nonsimple]
  exact le_trans (le_add_of_nonneg_left (paidNonneg ..)) (le_add_of_nonneg_right (paidNonneg ..))

def guardRate (floor : Fin 3 → ℕ) : Rates := fun k i =>
  if floor k ≤ i.val+1 then Load.unitCap k * guardOnly (i.val+1) else 0

theorem guardTotal : smallBill deepRate ≤ tableCost (guardRate (fun _ => 3)) := by
  apply tableMono
  intro k i
  unfold guardRate
  split
  · exact rawGuard k _
  · rename_i h; change ¬ 3 ≤ i.val+1 at h; rw [tiny k (i.val+1) (by omega)]

theorem edgeGuard : tableCost (edgeRow 0) ≤ tableCost (guardRate (fun k => minLoad k.val 0)) := by
  apply tableMono
  intro k i
  unfold edgeRow guardRate
  by_cases h : minLoad k.val 0 ≤ i.val+1
  · have lo : 3 ≤ minLoad k.val 0 := by fin_cases k <;> decide
    rw [if_pos h,if_pos (show edge 0 ∧ 3 ≤ i.val+1 from ⟨Or.inl rfl,lo.trans h⟩)]
    refine le_trans ?_ (rawGuard k _)
    unfold deepRate
    exact single_le_sum (fun (j : Fin 44) _ => paidNonneg (deepAt j.val) k (i.val+1)) (mem_univ (0 : Fin 44))
  rw [if_neg h]
  change (if edge 0 ∧ 3 ≤ i.val+1 then occurrenceCost (deepAt 0) k (i.val+1) else 0) ≤ 0
  simp [floorZero i.isLt (show i.val+1 < minLoad k.val 0 by omega)]

theorem residualGuard : totalResidual ≤ tableCost (guardRate (fun _ => 3)) := by
  have p : 0 ≤ actualThree := by
    apply sum_nonneg
    intro j _
    unfold tableCost
    apply sum_nonneg
    intro k _
    apply sum_nonneg
    intro i _
    refine mul_nonneg (by unfold Load.commonPrice Load.common; positivity) ?_
    unfold physicalThree
    split_ifs <;> first | exact le_rfl | exact paidNonneg ..
  have f : 0 ≤ tableCost actualFour := by
    unfold tableCost
    apply sum_nonneg
    intro k _
    apply sum_nonneg
    intro i _
    refine mul_nonneg (by unfold Load.commonPrice Load.common; positivity) ?_
    unfold actualFour
    split
    · exact le_rfl
    exact sum_nonneg (fun _ _ => paidNonneg ..)
  have h := guardTotal
  rw [actual_split, actualSplit] at h
  exact le_trans (le_add_of_nonneg_left p) ((le_add_of_nonneg_left f).trans h)

theorem residualGuardNumeric : totalResidual * 10^6 ≤ 256046 * 10^29 := by
  exact (mul_le_mul_of_nonneg_right residualGuard (by norm_num : (0:ℚ) ≤ 10^6)).trans
    (by decide +kernel)

theorem edgeGuardNumeric : tableCost (edgeRow 0) * 10^6 ≤ 43851 * 10^27 := by
  exact (mul_le_mul_of_nonneg_right edgeGuard (by norm_num : (0:ℚ) ≤ 10^6)).trans
    (by decide +kernel)

#print axioms screenBill
#print axioms residualGuardNumeric
#print axioms edgeGuardNumeric
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
