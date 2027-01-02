import HeavyStreamCut2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Stream

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
variable {n : ℕ}

abbrev Snapshot := Layer × ℚ

def tick (r : Row) (cut t : ℕ) (p : Snapshot) : Snapshot :=
  (advance r t (keep cut t p.1),grow r t (p.2 + value pendingWeight (omitLayer cut t p.1)))

def run (r : Row) (cut : ℕ) : ℕ → Snapshot
  | 0 => (initial r,0)
  | t+1 => tick r cut t (run r cut t)

def lossAt (r : Row) (cut t : ℕ) := value pendingWeight (omitLayer cut t (run r cut t).1)

theorem run_pay (r : Row) (cut t : ℕ) :
    growth r t * ((run r cut t).2 + lossAt r cut t) ≤ (run r cut (t+1)).2 :=
  grow_le r t _

theorem run_ok (r : Row) (cut t : ℕ) : AllCounts r (run r cut t).1 := by
  induction t with
  | zero => exact reduced_ok r cut 0
  | succ t ih => exact advance_ok (keep_ok cut t ih) t

theorem run_next (r : Row) (cut t : ℕ) (ht : t ≤ r.last) (A : Finset (Cell n)) :
    value (onSet r A t) (run r cut t).1 ≤
      value (onSet r A (t+1)) (run r cut (t+1)).1 + (replayBudget r cut).B t * lossAt r cut t := by
  have h := run_ok r cut t
  rw [split_value _ cut t]
  apply add_le_add
  · rw [set_step r A ht]
    exact advance_bound (keep_ok cut t h) t _ (set_nn _ _ _)
  exact drop_le _ (omitLayer cut t (run r cut t).1) _ (fun v hv =>
    set_capacity (replayBudget r cut) (step_growth r) A (by omega) v.1
      (omit_ok cut t h v hv))

#print axioms run_pay
#print axioms run_ok
#print axioms run_next
end ClosePool.Stream
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
