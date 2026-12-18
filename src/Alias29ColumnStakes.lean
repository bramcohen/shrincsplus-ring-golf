import Alias29ColumnDue
import Alias29ColumnRevive
import Alias29ColumnBranching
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

variable (a : Player) (Q : Nat) (loss : Pay D) (pos : ∀ z v y, 0 ≤ loss z v y)
abbrev Side := FibTab × Coins
def sideDraw (x : Snapshot D) : ProbComp Side :=
  SF (dec x) >>= fun fib => dice a x.1.1 >>= fun tp => pure (fib,tp)
def stake (x : Snapshot D × Side) :=
  expectedValue (ST (dec x.1)) fun T => expense sites roots cb a Q x.1 x.2.1 T loss x.2.2

attribute [local irreducible] dice SF poolKeys expense search factory
include pos in
theorem stakes (complete : Extends D) :
    let p := search (factory sites roots cb)
    expectedValue (poolKeys sites roots cb)
        (due (remaining (machinePrograms candidate) a Q D p.order loss)) ≤
      expectedValue (extended sites roots cb (sideDraw dec a)) (stake sites roots cb dec a Q loss) := by
  intro p
  rw [posteriorEV sites roots cb dec]
  simp only [extended,sideDraw,stake,expectedValue_bind,expectedValue_pure]
  apply expectedValue_mono
  intro x
  apply expectedValue_mono
  intro fib
  rw [swapEV (dice a x.1.1) (ST (dec x))]
  apply expectedValue_mono
  intro T
  exact due_le sites roots cb a Q x fib T loss pos complete
#print axioms stakes
end
end Alias29.Shortage.Replay
