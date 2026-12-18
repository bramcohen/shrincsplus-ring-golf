import Alias29ColumnDueMatch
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

variable (a : Player) (Q : Nat) (x : Snapshot D) (fib : FibTab) (T : DigTab)
variable (loss : Pay D) (pos : ∀ z v y, 0 ≤ loss z v y)
attribute [local irreducible] renewed liveHash search factory dice table rawFee expenseAt remaining
include pos in
theorem due_le (complete : Extends D) :
    let p := search (factory sites roots cb)
    due (remaining (machinePrograms candidate) a Q D p.order loss) (renewed x fib T) ≤
    expectedValue (dice a x.1.1) (expense sites roots cb a Q x fib T loss) := by
  intro p
  unfold due expense
  obtain ⟨⟨sk,u⟩,c,o⟩ := x
  simp only [renewedTail,renewedKey]
  have g := at_le a Q loss pos p (renewed ((sk,u),c,o) fib T).1 (liveHash sites roots cb ((sk,u),c,o) fib T) o
    (matched sites roots cb ((sk,u),c,o) fib T complete)
  rw [renewedKey] at g
  exact g
#print axioms due_le
end
end Alias29.Shortage.Replay
