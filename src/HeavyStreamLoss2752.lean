import HeavyStreamRun2752
import HeavyCensusLookup2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Stream

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
variable {n : ℕ}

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


variable {j : ℕ}
def paid (r : Row) (cut : ℕ) (z : Cell n) : ℚ :=
  CensusIndex.read (CensusIndex.index r (run r cut (r.last+1)).1) (jointKey z)

theorem paid_eq (r : Row) (cut : ℕ) (z : Cell n) :
    paid r cut z = retainedCell r (run r cut (r.last+1)).1 z := by
  rw [paid,CensusIndex.index,CensusIndex.fold_read]
  simp [CensusIndex.read,Std.TreeMap.getD_emptyc]

def loss (r : Row) (cut : ℕ) := (run r cut (r.last+1)).2

theorem run_loss (k : Fin 3) (hn : 0 < n) (hj : j < 44) (lo : 12 ≤ j) (cut : ℕ) :
    let r := rowFor k n j
    let Y := paid (n:=n) r cut
    (∑ z : Cell n, (max (Y z) (2^256 * mass k hn hj z.val) - Y z)) ≤ 2 * loss r cut := by
  apply envelope_loss (fun z : Cell n => mass k hn hj z.val) (paid (rowFor k n j) cut)
    (loss (rowFor k n j) cut)
  intro A
  simp only [paid_eq,loss]
  exact (set_initial k hn hj lo A).trans (run_dual _ cut A)


#print axioms run_dual
#print axioms paid_eq
#print axioms run_loss
end ClosePool.Stream
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
