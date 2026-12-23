import Uniform2754LightCompleteFour

/-! UNTESTED. The complete cap applies to the whole invoice. Load
four contributes zero, freeing its 949 ticks for other loads. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
namespace CompleteInvoice

def rowTicks (u : Ticks) : ℕ := ∑ j, ∑ k, ∑ m, u j k m

theorem row_of_cells (i : Fin 25) (u : Ticks)
    (cell : ∀ j, inRange j → ∀ k m, Sizes.possible j.val ((interiorLoad i).val+1) k m →
      charge i j k m ≤ (u j k m : ℚ)/2^20) :
    cost otherRows (interiorLoad i) ≤ (rowTicks u : ℚ)/2^20 := by
  unfold rowTicks
  push_cast
  simp only [cost, sum_div, sum_mul]
  refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  unfold served
  split
  · rename_i hj
    have inside : interior j.val := ⟨hj.1.1, hj.1.2.trans (by decide)⟩
    rw [otherRows, Sizes.all, mul_sum, sum_mul]
    refine sum_le_sum fun m _ => ?_
    by_cases hm : Sizes.possible j.val ((interiorLoad i).val+1) k m
    · rw [mul_comm _ (10^6 : ℚ), ← mul_assoc]
      exact cell j hj.1 k m hm
    rw [Sizes.absent inside (interiorLoad i).isLt hm, mul_zero, zero_mul]
    positivity
  rw [mul_zero, zero_mul]
  exact sum_nonneg fun _ _ => by positivity

theorem complete_pooled (u : Fin 25 → Ticks)
    (cells : ∀ i : Fin 25, 0 < i.val → ∀ j, inRange j → ∀ k m,
      Sizes.possible j.val ((interiorLoad i).val+1) k m →
      charge i j k m ≤ (u i j k m : ℚ)/2^20)
    (room : (∑ i : Fin 25, if i = 0 then 0 else rowTicks (u i)) ≤ ∑ i, completeTicks i) :
    totalCost otherRows ≤ (Prices.targets exactRows).complete := by
  rw [interiorCost]
  refine le_trans ?_ completeBudget
  unfold completeCap
  rw [← sum_div]
  have bound : ((∑ i : Fin 25, if i = 0 then 0 else rowTicks (u i) : ℕ) : ℚ) ≤
      ((∑ i, completeTicks i : ℕ) : ℚ) := Nat.cast_le.mpr room
  rw [Nat.cast_sum, Nat.cast_sum] at bound
  refine le_trans ?_ (div_le_div_of_nonneg_right bound (by positivity))
  rw [sum_div]
  refine sum_le_sum fun i _ => ?_
  by_cases h : i = 0
  · subst i
    rw [if_pos rfl]
    simpa [rowTicks] using row_of_cells 0 _ paid_four.cell
  · rw [if_neg h]
    have ne : i.val ≠ 0 := fun eq => h (Fin.ext eq)
    exact row_of_cells i (u i) (cells i (by omega))

#print axioms complete_pooled
end CompleteInvoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
