import HeavyRankOracle2752
import HeavyReplayLoss2752
import HeavyCensusTree2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace CensusIndex
open _root_.Uniform2752.Heavy.Final
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice

set_option maxHeartbeats 1300000

section
def pass (r : Row) (cut : ℕ) : ℕ → Layer × ℚ
  | 0 => (initial r,0)
  | t+1 =>
    let a := pass r cut t
    let x := a.2 + value pendingWeight (dropLayer cut a.1)
    (collect ((keepLayer cut a.1).flatMap (edges LastRank.oracle r t)),
      if x = 0 then 0 else (⌈growth r t * x⌉ : ℤ) + (roundingAllowance r.lanes : ℚ))

theorem pass_eq (r : Row) (cut t : ℕ) :
    pass r cut t = (reduced r cut t,replayLoss r cut t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pass,ih,LastRank.oracle_eq,reduced,replayLoss]
    rfl
end

variable {n : ℕ}

theorem indicator (r : Row) (s : State) (w : ℕ) (z : Cell n) :
    ((if fits r s (jointKey z) then w else 0 : ℕ) : ℚ) =
      (w:ℚ) * centerEnd r z.val s := by
  by_cases a : min r.lanes s.center = z.val.1
  · by_cases b : compatible r s z.val.2.recent z.val.2.high z.val.2.mid = true <;>
      simp [centerEnd,terminal,fits,jointKey,a,b]
  · simp [centerEnd,fits,jointKey,a,Ne.symm a]

theorem fold_read (r : Row) (l : Layer) (t : Table) (z : Cell n) :
    (read (l.foldl (addEntry r) t) (jointKey z) : ℚ) =
      (read t (jointKey z) : ℚ) + retainedCell r l z := by
  induction l generalizing t with
  | nil => simp [retainedCell,value]
  | cons v l ih =>
    rw [List.foldl_cons,ih,entry_read,Nat.cast_add,indicator,add_assoc]
    simp only [retainedCell,value_cons]

def index (r : Row) (l : Layer) := l.foldl (addEntry r) (∅ : Table)

def census (r : Row) (cut : ℕ) (z : Cell n) : ℚ :=
  read (index r (pass r cut (r.last+1)).1) (jointKey z)

theorem census_eq (r : Row) (cut : ℕ) :
    census (n:=n) r cut = paidCell (n:=n) r cut := by
  funext z
  rw [census,pass_eq,index,fold_read]
  simp [read,Std.TreeMap.getD_emptyc,paidCell]

end CensusIndex
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
