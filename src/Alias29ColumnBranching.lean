import Alias29ColumnPool
import Alias29ColumnAverage
import Alias29ColumnForest
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Alias29.Images.FieldTree.Sr Final Alias29.Contest
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7200
set_option exponentiation.threshold 10000
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
  {U : Type} (side : Snapshot D → ProbComp U)
def extended : ProbComp (Snapshot D × U) :=
  poolKeys sites roots cb >>= fun k => side k >>= fun s => pure (k,s)
def seed (k : Snapshot D × U) := seedOf k.1

theorem extPrior : 𝒮[extended sites roots cb side >>= seed] = 𝒮[original D] := by
  rw [←prior sites roots cb]
  simp only [extended,seed,bind_assoc,pure_bind]
  apply evalSPMF_bind_congr'
  intro k
  exact R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _

theorem extBalance (reward : Pay D) (nn : ∀ i z v, 0 ≤ reward i z v) :
    expectedValue (extended sites roots cb side)
      (Experiment.actual seed (search (factory sites roots cb)).plan reward) =
      expectedValue (poolKeys sites roots cb) (due reward) := by
  rw [←balance sites roots cb reward nn,extended,expectedValue_bind]
  apply congrArg (expectedValue _)
  funext k
  simp only [expectedValue_bind,expectedValue_pure]
  exact expectedValue_const (mx:=side k) (by simp)
    (Experiment.actual seedOf (search (factory sites roots cb)).plan reward k)
#print axioms extBalance
end
end Alias29.Shortage.Replay
