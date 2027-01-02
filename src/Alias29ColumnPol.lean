import Alias29ColumnRenew
import Alias29ColumnPool
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection (frame msg)
open Final Alias29.Contest
open scoped Classical
noncomputable section
set_option exponentiation.threshold 10000
set_option maxHeartbeats 62000
set_option maxRecDepth 1100
section
attribute [local irreducible] siteBook book tr FieldTree.Sr.htShape Tree.topLeaves msg frame
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
def reset (z : Seed D) (g : Hash) : Seed D := (z.1,weave z.2 g)
def restamp (x : Snapshot D) (g : Hash) : Snapshot D := (reset x.1 g,x.2)

#print axioms restamp
end

attribute [local irreducible] siteBook book tr FieldTree.Sr.htShape Tree.topLeaves msg frame
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
attribute [local irreducible] Top.policy prepared
theorem policy_eq (z : Seed D) :
    policyAt sites roots cb z = Top.policy ((prepared sites z.1).plan z.2) := rfl

#print axioms policy_eq
end
end Alias29.Shortage.Replay
