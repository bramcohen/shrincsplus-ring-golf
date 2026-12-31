import Uniform2752FinalPSchedule
import Uniform2752FinalPPostedGame
import Alias29ColumnStopped
import Uniform2754FinalStrong
import Uniform2754FinalLocal
import Uniform2754FinalOmit
import Alias29ColumnJoint
import Alias29ColumnKeyLaws
import Uniform2754FinalPostedGame
import Uniform2754FinalBudget
import Uniform2754FinalScan
import Uniform2754FinalClean
import Alias29CostLiteral
import Uniform2754PolicyCore
import Alias29Settled
import Uniform2754Margin
import Uniform2754Host
import Uniform2754OrdinaryHistoryBucket
import Uniform2754OrdinaryHistoryOmitWhole
import Uniform2754OrdinaryComputed
import Uniform2754OrdinaryHistoryProbeLedger
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Final2754
open Final2754P.Interval
variable {Msg K C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
 (P : _root_.Alias29.U2754.DigestP.Point)
 (keys : ProbComp K) (fail : K → Failures) (coin : K → Law C)
 (v : K → C → Wide.Scan2754P.Input P) (adv : K → C → Adv Salt Msg Answer) (n : K → C → ℕ)
 (Q : ℕ) (amount gap : K → ℝ≥0∞) (actual : ℝ≥0∞)
def mainCost (k : K) (h : strong (fail k)) (L : ℕ) (w : Row) :=
 (coin k).ev fun i =>
  Strong2754P.quote (Q-2) (postedMasked P (v k i) (fail k) h).game (adv k i) L w
def rareCost (k : K) (h : usable (fail k)) (w : Row) :=
 (coin k).ev fun i =>
  Strong2754P.quote (Q-2) (Wide.Scan2754P.game P (Wide.data h) (v k i)) (adv k i) (2^40) w +
   (1-(Wide.Scan2754P.tries P h (v k i).t)^(n k i))
structure Comparison : Prop where
 main : ∀ L, Stopped.permitted (Q-2) L → ∀ w k (h : strong (fail k)),
  amount k ≤ ENNReal.ofReal (mainCost P fail coin v adv Q k h L w:ℝ) + gap k
 rare : ∀ w k, ¬strong (fail k) → ∀ h : usable (fail k),
  amount k ≤ ENNReal.ofReal (rareCost P fail coin v adv n Q k h w:ℝ) + gap k
 other : ∀ k, ¬usable (fail k) → amount k ≤ 1
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
