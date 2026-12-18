import Alias29ColumnDueRaw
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
set_option maxHeartbeats 30000
set_option maxRecDepth 420
set_option exponentiation.threshold 10000
attribute [local irreducible] siteBook book tr FieldTree.Sr.htShape Tree.topLeaves msg frame
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
variable (dec : Snapshot D → BitVec 256 → Option Answer)

variable (a : Player) (Q : Nat) (x : Snapshot D) (fib : FibTab) (T : DigTab)
variable (loss : Pay D) (pos : ∀ z v y, 0 ≤ loss z v y)
attribute [local irreducible] table weave mergeH
theorem renewedTail (sk : SecretKey) (u : D → Ans) (c : Cell) (o : Option Entry) :
    (renewed ((sk,u),c,o) fib T).2.2 = o := by
  unfold renewed restamp
  rfl
theorem renewedKey (sk : SecretKey) (u : D → Ans) (c : Cell) (o : Option Entry) :
    (renewed ((sk,u),c,o) fib T).1.1 = sk := by
  unfold renewed restamp reset
  rfl
#print axioms renewedTail
#print axioms renewedKey
end
end Alias29.Shortage.Replay
