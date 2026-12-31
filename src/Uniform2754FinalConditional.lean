import Uniform2754FinalUsable
import Uniform2754FinalBudget
import Uniform2754FinalRetry
import Uniform2754FinalClean
import Alias29CostLiteral
import Uniform2754Policy
import Alias29Settled
import Uniform2754Margin
import Uniform2754Host
import Uniform2754OrdinaryHistoryBucket
import Uniform2754OrdinaryHistoryOmitWhole
import Uniform2754OrdinaryComputed
namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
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
open Final2754 Reentry.Ledger2754
variable {K I J Msg : Type} [Fintype I] [Fintype J] [DecidableEq Msg] [Fintype Msg]
  (keys : ProbComp K) (fail : K → Failures) (u : K → Input) (adv : K → Adv Salt Msg Answer)
  (Q : ℕ) (n : K → ℕ) (main : K → ℝ≥0∞) (actual : ℝ≥0∞)

def payment (k : K) :=
  if h : usable (fail k) then
    if strong (fail k) then main k else charge h (u k) (adv k) (Q-2) (n k)
  else 1

local notation "P" => payment fail u adv Q n main
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
