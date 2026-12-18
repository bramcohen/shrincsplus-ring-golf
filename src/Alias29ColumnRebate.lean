import Alias29ColumnDice
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Alias29.Contest
open _root_.Alias29.Digest (Answer)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 150000
set_option maxRecDepth 1800
set_option exponentiation.threshold 10000

def rebate (b : ℚ) := ENNReal.ofReal ((max 0 (1-b):ℚ):ℝ)

theorem discounted {A : Type} (d : ProbComp A) (f : A → ℝ≥0∞) (p b : ℚ)
    (lo : 0 ≤ p) (hi : p ≤ 1) (pos : 0 ≤ b)
    (h : ENNReal.ofReal (p:ℝ) = expectedValue d f) :
    ENNReal.ofReal ((max 0 (p-b):ℚ):ℝ) ≤ expectedValue d (fun t => f t * rebate b) := by
  rw [expectedValue_mul_const,← h,rebate,← ENNReal.ofReal_mul (by exact_mod_cast lo)]
  apply ENNReal.ofReal_le_ofReal
  have e : max 0 (p-b) ≤ p * max 0 (1-b) := by
    apply max_le (by exact mul_nonneg lo (le_max_left _ _))
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right 0 (1-b)) lo)
    linarith only [mul_le_mul_of_nonneg_right hi pos]
  exact_mod_cast e

theorem swapEV {A B : Type} (p : ProbComp A) (q : ProbComp B) (f : A → B → ℝ≥0∞) :
    expectedValue p (fun a => expectedValue q (f a)) =
    expectedValue q (fun b => expectedValue p (fun a => f a b)) := by
  have e := sameEV (evalSPMF_bind_bind_swap p q (fun x y => pure (x,y))) (fun z => f z.1 z.2)
  simpa only [expectedValue_bind,expectedValue_pure] using e
#print axioms discounted
#print axioms swapEV
end
end Alias29.Shortage.Replay
