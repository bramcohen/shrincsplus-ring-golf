import Alias29ColumnSaltRenew
import Alias29ColumnPol
namespace Alias29.Shortage.Replay.Salted
open ShrincsGolf Alias29.Images OracleComp OracleSpec
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open Final Alias29.Contest
open scoped Classical
noncomputable section
set_option maxHeartbeats 62000
set_option maxRecDepth 1100
set_option exponentiation.threshold 10000
attribute [local irreducible] siteBook book tr FieldTree.Sr.htShape Tree.topLeaves msg saltFrame
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
attribute [local irreducible] Top.policy prepared
attribute [local irreducible] policyAt weave
theorem renewPolicy (sk : SecretKey) (x : D → Ans) (g : Hash) :
    policyAt sites roots cb (sk,weave x g) = policyAt sites roots cb (sk,x) := by
  rw [policy_eq,policy_eq]
  exact congrArg (fun p : Top.Plan Sites => Top.policy p) (sameColumns sites sk x g).2
#print axioms renewPolicy
end
end Alias29.Shortage.Replay.Salted
