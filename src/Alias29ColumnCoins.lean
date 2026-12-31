import Alias29ColumnRandom
import Alias29ColumnEager
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000
variable {α : Type}
def execute (h : Hash) (tp : Coins) : OracleComp World α → ℕ → α :=
 OracleComp.construct (fun a _ => a) fun q _ next i =>
  match q, next with
  | .inl n, next => next (coin tp i n) (i+1)
  | .inr q, next => next (h q) i
end
end Short2755.Primary.RootGame.Alias29.External.Projection
