import Alias29ColumnRestampDef
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection (frame msg)
open Final Alias29.Contest
open scoped Classical
noncomputable section
set_option maxHeartbeats 62000
set_option maxRecDepth 1100
set_option exponentiation.threshold 10000
attribute [local irreducible] siteBook book tr FieldTree.Sr.htShape Tree.topLeaves msg frame
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
attribute [local irreducible] Top.policy prepared
theorem policy_eq (z : Seed D) :
    policyAt sites roots cb z = Top.policy ((prepared sites z.1).plan z.2) := rfl

#print axioms policy_eq
end
end Alias29.Shortage.Replay
