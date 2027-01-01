import HeavyCloseDual2752
import HeavyCensusLookup2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
variable {n j : ℕ}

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

#print axioms paid_eq
#print axioms run_loss
end ClosePool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
