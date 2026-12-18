import Uniform2754ChainLateProofTicks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

def cell (j : Fin 44) (k : Fin 3) (i : Fin 28) :=
  Load.commonPrice k i * occurrenceCost (deepAt j.val) k (i.val+1) * 10^6 * 2^20

theorem small (j : Fin 44) (h : 32 ≤ j.val) (k : Fin 3) (i : Fin 28) (hi : i.val+1 < 3) :
    cell j k i = 0 := by
  have e : Major.threshold k.val j.val = 3 := by unfold Major.threshold; split <;> omega
  unfold cell
  rw [Major.zero (by omega : i.val+1 < Major.threshold k.val j.val)]
  simp

theorem bill (row : ∀ j : Fin 44, 32 ≤ j.val → ∀ k (i : Fin 28), 3 ≤ i.val+1 →
    cell j k i ≤ ticks j k i) :
    Edge.late * 10^6 ≤ 864437447 / 2^20 := by
  rw [le_div_iff₀ (by norm_num : (0:ℚ) < 2^20)]
  have total := congrArg (fun z : ℕ => (z:ℚ)) ticksSum
  push_cast at total
  rw [←total]
  unfold Edge.late
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro j _
  by_cases h : 32 ≤ j.val
  · simp only [h,if_true,smallBill,tableCost,sum_mul]
    refine sum_le_sum fun k _ => sum_le_sum fun i _ => ?_
    change cell j k i ≤ _
    by_cases hi : 3 ≤ i.val+1
    · exact row j h k i hi
    rw [small j h k i (by omega)]
    positivity
  simp [h]

theorem fit (X : Quote) (row : ∀ j : Fin 44, 32 ≤ j.val → ∀ k (i : Fin 28), 3 ≤ i.val+1 →
    cell j k i ≤ ticks j k i) : Edge.late * 10^6 ≤ (Prices.targets X).late :=
  (bill row).trans (by unfold Prices.targets; norm_num)
#print axioms fit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
