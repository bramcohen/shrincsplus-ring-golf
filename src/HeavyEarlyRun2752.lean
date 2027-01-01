import HeavyEarlyCredit2752
import HeavyStreamLoss2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Early

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
open Stream (Snapshot tick)
variable {n : ℕ}

def run (r : Row) (cut : ℕ) : ℕ → Snapshot
  | 0 => (initial r,0)
  | 1 => tick r cut 0 (initial r,0)
  | t+2 => if t%4 = 2 ∧ t < r.last then pair r cut t (run r cut t)
    else tick r cut (t+1) (run r cut (t+1))

theorem run_credit (r : Row) (cut : ℕ) (A : Finset (Cell n)) (d : ℕ)
    (le : d ≤ r.last+1) : credit r cut d A (run r cut d) := by
  have start : credit r cut 0 A (initial r,0) :=
    ⟨reduced_ok r cut 0,by simp⟩
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 => exact start
    | 1 => exact single start (Nat.zero_le _)
    | t+2 =>
      rw [run]
      split
      · rename_i e
        exact double (ih t (by omega) (by omega)) e.2 e.1
      exact single (ih (t+1) (by omega) (by omega)) (by omega)

theorem run_dual (r : Row) (cut : ℕ) (A : Finset (Cell n)) :
    value (onSet r A 0) (initial r) ≤
      (∑ z ∈ A, retainedCell r (run r cut (r.last+1)).1 z) + 2 * (run r cut (r.last+1)).2 := by
  simpa only [set_end,(replayBudget r cut).finish] using
    (run_credit r cut A (r.last+1) le_rfl).2

#print axioms run_credit
#print axioms run_dual
end ClosePool.Early
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
