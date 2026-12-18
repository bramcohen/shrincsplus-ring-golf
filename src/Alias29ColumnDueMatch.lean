import Alias29ColumnDueEq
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
attribute [local irreducible] renewed search factory dice table rawFee expenseAt remaining mergeH Search.patched
theorem matched (complete : Extends D) (v : Sites → Ans) (y : Ans) :
    table ((search (factory sites roots cb)).patched (renewed x fib T).1 v y) =
      liveHash sites roots cb x fib T v y := by
  unfold liveHash
  exact patchedHash sites roots cb complete x fib T v y
#print axioms matched
end
end Alias29.Shortage.Replay
