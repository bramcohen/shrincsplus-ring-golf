import Uniform2754CompleteInvoice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.CompleteInvoice
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

abbrev Losses := Fin 44 → Fin 3 → Fin 8 → ℚ

/-- Price retained cells in ticks. Pool the rational truncation losses
before charging the integer reserve once for the whole load. -/
structure Pooled (i : Fin 25) (ticks : Ticks) (loss : Losses) (reserve : ℕ) : Prop where
  cell : ∀ j, inRange j → ∀ k m, Sizes.possible j.val ((interiorLoad i).val+1) k m →
    charge i j k m ≤ (ticks j k m : ℚ)/2^20 + loss j k m
  nn : ∀ j k m, 0 ≤ loss j k m
  debit : (∑ j, ∑ k, ∑ m, loss j k m) ≤ (reserve : ℚ)/2^20
  total : (∑ j, ∑ k, ∑ m, ticks j k m) + reserve ≤ completeTicks i

theorem pooledRow {i : Fin 25} {ticks : Ticks} {loss : Losses} {reserve : ℕ}
    (h : Pooled i ticks loss reserve) :
    cost otherRows (interiorLoad i) ≤ completeCap i := by
  have total : (((∑ j, ∑ k, ∑ m, ticks j k m : ℕ) : ℚ) + reserve)/2^20 ≤ completeCap i := by
    unfold completeCap
    exact div_le_div_of_nonneg_right (by exact_mod_cast h.total) (by positivity)
  rw [add_div] at total
  refine le_trans ?_ ((add_le_add_right h.debit _).trans total)
  push_cast
  simp only [cost,sum_div,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  unfold served
  split
  · rename_i hj
    have inside : interior j.val := ⟨hj.1.1,hj.1.2.trans (by decide)⟩
    rw [otherRows,Sizes.all,mul_sum,sum_mul]
    apply sum_le_sum
    intro m _
    by_cases hm : Sizes.possible j.val ((interiorLoad i).val+1) k m
    · rw [mul_comm _ (10^6 : ℚ), ← mul_assoc]
      exact h.cell j hj.1 k m hm
    rw [Sizes.absent inside (interiorLoad i).isLt hm,mul_zero,zero_mul]
    exact add_nonneg (by positivity) (h.nn j k m)
  rw [mul_zero,zero_mul]
  exact sum_nonneg fun m _ => add_nonneg (by positivity) (h.nn j k m)

theorem completePooled (four : Paid 0 (fun _ _ _ => 0))
    (rows : ∀ i : Fin 25, 0 < i.val → ∃ ticks loss reserve, Pooled i ticks loss reserve) :
    totalCost otherRows ≤ (Prices.targets exactRows).complete := by
  rw [interiorCost]
  refine (sum_le_sum fun i _ => ?_).trans completeBudget
  by_cases pos : 0 < i.val
  · obtain ⟨_,_,_,h⟩ := rows i pos
    exact pooledRow h
  have eq : i = 0 := Fin.ext (Nat.eq_zero_of_not_pos pos)
  subst i
  exact row four

#print axioms completePooled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.CompleteInvoice
