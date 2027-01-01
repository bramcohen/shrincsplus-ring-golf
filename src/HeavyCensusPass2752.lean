import HeavyRankOracle2752
import HeavyReplayLoss2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace CensusIndex
open _root_.Uniform2752.Heavy.Final
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice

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

#print axioms pass_eq
end CensusIndex
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
