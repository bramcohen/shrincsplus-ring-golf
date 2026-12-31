import Alias29ContactsPartition
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 11500
abbrev RawRates := Fin 3 → ℕ → ℚ
def nonsimple (k : Fin 3) (n : ℕ) :=
  occurrenceCost shallow k n + ∑ j : Fin 44, occurrenceCost (deepAt j.val) k n
theorem rateSplit (k : Fin 3) (n : ℕ) :
    avg (fun a : Bucket n => additional k a) = nonsimple k n := by
  unfold additional nonsimple occurrenceCost
  simp_rw [splitMissing,avgPlus,avgSeries,mul_add,mul_sum,avgPlus,avgSeries]
theorem regularSplit (k : Fin 3) (n : ℕ) :
    avg (External.regular k n) = nonsimple k n + occurrenceCost directHit k n := by
  rw [←rateSplit,occurrenceCost,←avgPlus]
  exact congrArg avg (funext (fun a => allRegular k a))

def smallBill (p : RawRates) := tableCost (fun k i => p k (i.val+1))
def largeBill (p : RawRates) :=
  ∑ k : Fin 3, (npos k:ℚ) * Load.unscaled (fun n => if 28<n then p k n else 0) k
theorem smallSplit : tableCost repairRate = smallBill nonsimple := by
  apply congrArg tableCost
  funext k i
  exact rateSplit k (i.val+1)
theorem largeSplit : actualHeavy.pooledCost =
    largeBill (fun k n => nonsimple k n + occurrenceCost directHit k n) := by
  unfold Load.Charges.pooledCost largeBill
  apply sum_congr rfl
  intro k _
  apply congrArg (fun f => (npos k:ℚ)*Load.unscaled f k)
  funext n
  change avg (above k n) = _
  by_cases h : 28<n
  · rw [if_pos h,show above k n = External.regular k n from funext (fun _ => if_pos h)]
    exact regularSplit k n
  rw [if_neg h,show above k n = fun _ => 0 from funext (fun _ => if_neg h),avgConst]

theorem largeMonotone {x y : RawRates} (h : ∀ k n, 28<n → n≤98 → x k n ≤ y k n) :
    largeBill x ≤ largeBill y := by
  apply sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (by unfold Load.common;positivity)
  dsimp only
  split
  · exact h k _ (by assumption) (mem_range.mp hi)
  exact le_rfl
#print axioms largeSplit
#print axioms smallSplit
end
end Short2755.Primary.RootGame.Alias29.Reentry

-- rss41003
