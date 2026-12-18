import Alias29ColumnPatchRule
import Alias29ColumnSaltRestamp
import Alias29ColumnSaltRenewRoot
import Alias29ColumnRetable
namespace Alias29.Shortage.Replay.Salted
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
attribute [local irreducible] siteBook book tr FieldTree.Sr.htShape Tree.topLeaves msg saltFrame
attribute [local irreducible] prepared policyAt weave mergeH
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
attribute [local irreducible] factory Search.patched
theorem renewPatch (sk : SecretKey) (x : D → Ans) (g : Hash) (v : Sites → Ans) (a : Ans) :
    (search (factory sites roots cb)).patched (sk,weave x g) v a =
    weave ((search (factory sites roots cb)).patched (sk,x) v a) g := by
  have pa := paired sites sk x g v
  rw [weaveLeft sites sk x g v] at pa
  rw [patch_at,patch_at,rawPatch,rawPatch,weaveLeft sites sk x g v]
  exact renewRoot roots (Tree.publicTree sk) (Tree.stableTree D sk) _ _ a pa
#print axioms renewPatch
end
end Alias29.Shortage.Replay.Salted
