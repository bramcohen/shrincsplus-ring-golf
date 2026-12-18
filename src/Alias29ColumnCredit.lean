import Alias29ColumnAfter
import Alias29ColumnRebate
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
variable (p : Search D) (loss : Pay D) (pos : ∀ z v y, 0 ≤ loss z v y)
def weight (z : Seed D) (h : Hash) (v : Sites → Ans) (y : Ans) (tp : Coins) :=
  ind (succeeds a z.1 Q h tp) * rebate (loss z v y)
attribute [local irreducible] dice routed withKey table
include pos in
theorem weight_le (z : Seed D) (h : Hash) (v : Sites → Ans) (y : Ans)
    (e : table (p.patched z v y) = h) :
    ENNReal.ofReal (remaining (machinePrograms candidate) a Q D p.order loss z v y : ℝ) ≤
    expectedValue (dice a z.1) (weight a Q loss z h v y) := by
  rcases z with ⟨sk,t⟩
  refine discounted _ (fun tp => ind (succeeds a sk Q h tp)) _ _
    ?_ ?_ (pos _ _ _) (routeAt a Q p sk t v y h e)
  · unfold routed withKey
    exact (chance_ok _ _).1
  · unfold routed withKey
    exact (chance_ok _ _).2.1
#print axioms weight_le
end
end Alias29.Shortage.Replay
