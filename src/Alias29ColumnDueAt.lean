import Alias29ColumnCredit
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
def optionPay (f : (Sites → Ans) → Ans → Coins → ℝ≥0∞) (o : Option Entry) (tp : Coins) :=
  match o with
  | none => (0:ℝ≥0∞)
  | some (v,y) => f v y tp
theorem optionPay_le (d : ProbComp Coins) (r : (Sites → Ans) → Ans → ℚ)
    (f : (Sites → Ans) → Ans → Coins → ℝ≥0∞) (o : Option Entry)
    (h : ∀ v y, ENNReal.ofReal (r v y : ℝ) ≤ expectedValue d (f v y)) :
    rawFee r o ≤ expectedValue d (optionPay f o) := by
  cases o with
  | none => exact bot_le
  | some pair => exact h pair.1 pair.2

def expenseAt (z : Seed D) (h : (Sites → Ans) → Ans → Hash) (o : Option Entry) :=
  optionPay (fun v y => weight a Q loss z (h v y) v y) o
attribute [local irreducible] dice table weight routed
include pos in
theorem at_le (p : Search D) (z : Seed D) (h : (Sites → Ans) → Ans → Hash) (o : Option Entry)
    (e : ∀ v y, table (p.patched z v y) = h v y) :
    rawFee (remaining (machinePrograms candidate) a Q D p.order loss z) o ≤
    expectedValue (dice a z.1) (expenseAt a Q loss z h o) := by
  exact optionPay_le (dice a z.1) _ (fun v y => weight a Q loss z (h v y) v y) o
    (fun v y => weight_le a Q p loss pos z (h v y) v y (e v y))
#print axioms at_le
end
end Alias29.Shortage.Replay
