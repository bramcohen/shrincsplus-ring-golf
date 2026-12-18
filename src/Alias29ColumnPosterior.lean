import Alias29ColumnPatchRule
import Alias29ColumnFresh
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection
open Final Alias29.Contest
open _root_.Alias29.Digest (Answer)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 185000
set_option maxRecDepth 1800
set_option exponentiation.threshold 10000
attribute [local irreducible] siteBook book tr FieldTree.Sr.htShape Tree.topLeaves msg frame
attribute [local irreducible] prepared policyAt weave mergeH
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
theorem patchedHash (complete : Extends D) (x : Snapshot D) (fib : FibTab) (T : DigTab)
    (v : Sites → Ans) (a : Ans) :
    let p := search (factory sites roots cb)
    table (p.patched (renewed x fib T).1 v a) = mergeH (table (p.patched x.1 v a)) fib T := by
  intro p
  change table ((search (factory sites roots cb)).patched
      (reset x.1 (mergeH (table x.1.2) fib T)) v a) = _
  unfold reset
  rw [renewPatch,all_weave complete,splice_merge]
#print axioms patchedHash
end
end Alias29.Shortage.Replay
