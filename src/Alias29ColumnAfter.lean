import Alias29ColumnPosterior
import Alias29ColumnDice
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
def liveHash (v : Sites → Ans) (y : Ans) :=
  mergeH (table ((search (factory sites roots cb)).patched x.1 v y)) fib T

attribute [local irreducible] mergeH table search factory renewed routed withKey dice
theorem routeAt (p : Search D) (sk : SecretKey) (t : D → Ans) (v : Sites → Ans) (y : Ans)
    (h : Hash) (e : table (p.patched (sk,t) v y) = h) :
    ENNReal.ofReal (routed (machinePrograms candidate) a Q D p.order (sk,t) v y : ℝ) =
    expectedValue (dice a sk) (fun tp => ind (succeeds a sk Q h tp)) := by
  subst h
  unfold routed table Search.patched
  exact diceEV a sk Q _
#print axioms routeAt
end
end Alias29.Shortage.Replay
