import HonestCostTransfer
import Uniform2754CompletenessLostKeyRun
import HonestOracleEager
import HonestSuccessIff
import Alias29Cycles
open OracleComp OracleComp.EvalDist ShrincsGolf
open scoped BigOperators
namespace Alias29.Contest
open Alias29.Cycles (cutoff)
namespace CostBound
variable {α : Type} {p : OracleComp HashSpec (RunResult α)}
 (model : CostBound p BUDGET_SIGN)
variable (lost : OracleComp HashSpec Bool)
noncomputable def joint (lost : OracleComp HashSpec Bool)
  (p : OracleComp HashSpec (RunResult α)) : OracleComp HashSpec (Bool × RunResult α) := do
 let l ← lost
 let r ← p
 pure (l, r)
end CostBound
end Alias29.Contest
namespace ShrincsGolf.Submission
open Alias29.Contest
end ShrincsGolf.Submission
