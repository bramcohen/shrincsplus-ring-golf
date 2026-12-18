import Alias29ColumnPosterior
import Alias29ColumnDice
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Final Alias29.Contest
open _root_.Alias29.Digest (Answer)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 150000
set_option maxRecDepth 1800
set_option exponentiation.threshold 10000
attribute [local irreducible] siteBook book tr FieldTree.Sr.htShape Tree.topLeaves msg frame
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
variable (dec : Snapshot D → BitVec 256 → Option Answer)

theorem posteriorEV (f : Snapshot D → ℝ≥0∞) :
    expectedValue (poolKeys sites roots cb) f =
    expectedValue (poolKeys sites roots cb) (fun x =>
      expectedValue (SF (dec x)) (fun fib => expectedValue (ST (dec x)) (fun T => f (renewed x fib T)))) := by
  have e := sameEV (posterior sites roots cb (fun x => (pure x : ProbComp (Snapshot D))) dec) f
  simpa only [expectedValue_bind,expectedValue_pure,bind_pure] using e

#print axioms posteriorEV
end
end Alias29.Shortage.Replay
