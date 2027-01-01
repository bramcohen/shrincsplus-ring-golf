import HeavyCloseAdvance2752
import HeavyReplayLoss2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
variable {n : ℕ}

def run (r : Row) (cut : ℕ) : ℕ → Layer × ℚ
  | 0 => (initial r,0)
  | t+1 =>
    let a := run r cut t
    let x := a.2 + value pendingWeight (dropLayer cut a.1)
    (advance r t (keepLayer cut a.1),
      if x = 0 then 0 else (⌈growth r t * x⌉ : ℤ) + (roundingAllowance r.lanes : ℚ))

def lossAt (r : Row) (cut t : ℕ) := value pendingWeight (dropLayer cut (run r cut t).1)

theorem run_pay (r : Row) (cut t : ℕ) :
    growth r t * ((run r cut t).2 + lossAt r cut t) ≤ (run r cut (t+1)).2 := by
  simp only [run,lossAt]
  split
  · next h => rw [h,mul_zero]
  · exact (Int.le_ceil _).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem run_ok (r : Row) (cut t : ℕ) : AllCounts r (run r cut t).1 := by
  induction t with
  | zero => exact reduced_ok r cut 0
  | succ t ih =>
    exact advance_ok (l:=keepLayer cut (run r cut t).1)
      (fun v hv => ih v (List.mem_filter.mp hv).1) t

theorem run_next (r : Row) (cut t : ℕ) (ht : t ≤ r.last) (A : Finset (Cell n)) :
    value (onSet r A t) (run r cut t).1 ≤
      value (onSet r A (t+1)) (run r cut (t+1)).1 + (replayBudget r cut).B t * lossAt r cut t := by
  have h := run_ok r cut t
  rw [value_split _ cut]
  apply add_le_add
  · rw [set_step r A ht]
    exact advance_bound (l:=keepLayer cut (run r cut t).1)
      (fun v hv => h v (List.mem_filter.mp hv).1) t _ (set_nn _ _ _)
  · exact drop_le _ (dropLayer cut (run r cut t).1) _ (fun v hv =>
      set_capacity (replayBudget r cut) (step_growth r) A (by omega) v.1 (h v (List.mem_filter.mp hv).1))

theorem run_dual (r : Row) (cut : ℕ) (A : Finset (Cell n)) :
    value (onSet r A 0) (initial r) ≤
      (∑ z ∈ A, retainedCell r (run r cut (r.last+1)).1 z) + 2 * (run r cut (r.last+1)).2 := by
  let b := replayBudget r cut
  have go (t : ℕ) (ht : t ≤ r.last+1) :
      value (onSet r A 0) (initial r) ≤
        value (onSet r A t) (run r cut t).1 + b.B t * (run r cut t).2 := by
    induction t with
    | zero => simp [run]
    | succ t ih =>
      have le : t ≤ r.last := by omega
      refine (ih le.step).trans ?_
      refine (add_le_add (run_next r cut t le A) le_rfl).trans ?_
      rw [add_assoc,← mul_add,add_comm (lossAt r cut t),b.back t le,mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (run_pay r cut t) (b.nn _ ht))
  simpa only [set_end,b.finish] using go (r.last+1) le_rfl

#print axioms run_pay
#print axioms run_ok
#print axioms run_next
#print axioms run_dual
end ClosePool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
