import Alias29ColumnSaltRenew
import Alias29ColumnPool
namespace Alias29.Shortage.Replay.Salted
open ShrincsGolf Alias29.Images OracleComp OracleSpec
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open Final Alias29.Contest
open scoped Classical
noncomputable section
set_option maxHeartbeats 640000
set_option maxRecDepth 7300
set_option exponentiation.threshold 10000
attribute [local irreducible] siteBook book tr FieldTree.Sr.htShape Tree.topLeaves msg saltFrame
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
theorem renewRoot (tree : OracleComp HashSpec Pk.Top) (st : Stable tree D)
    (x : D → Ans) (g : Hash) (a : Ans)
    (pa : pair tree (weave x g) = pair tree x) :
    (placement tree roots st).install (weave x g) (fun _ => a) =
    weave ((placement tree roots st).install x (fun _ => a)) g := by
  apply install_weave (placement tree roots st) x g _ _ (fun _ => a)
  · apply Function.Embedding.ext
    intro u
    apply Subtype.ext
    change address tree (weave x g) = address tree x
    unfold address
    rw [pa,table_weave _ _ _ (plainMerge _),table_weave _ _ _ (plainRepeat _ 0 (Nat.zero_le 1))]
  · intro i
    exact plainRepeat _ 1 le_rfl
#print axioms renewRoot
end
end Alias29.Shortage.Replay.Salted
