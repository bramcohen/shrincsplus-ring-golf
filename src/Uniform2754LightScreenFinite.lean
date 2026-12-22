import Uniform2754LightScreenAggregate

/-! UNTESTED. The stake is at most one, so its average is finite.

With a nonnegative `loss` the rebate `rebate (loss z v y)` is at most one (`rebate_le_one`), a probability indicator is at most one, so every `weight` is at most one (`weight_le_one_of_pos`), every
`expense` (a weight at a recorded entry, or zero) is at most one (`expense_le_one`), the stake, an average of expenses, is at most one (`stake_le_one`), and so is its average over the extended keys
(`stake_avg_le_one`, hence `stake_avg_ne_top`). The only hypothesis is `pos`, the one of `stakes`: nothing about `Charged`, no exceptional set and no gap term is used. -/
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
set_option maxHeartbeats 400000
set_option maxRecDepth 3600
set_option exponentiation.threshold 10000

variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
variable (dec : Snapshot D → BitVec 256 → Option Answer)
variable (a : Player) (Q : Nat) (loss : Pay D) (pos : ∀ z v y, 0 ≤ loss z v y)

/-- UNTESTED. A rebate of a nonnegative amount is at most one. -/
theorem rebate_le_one (b : ℚ) (hb : 0 ≤ b) : rebate b ≤ 1 := by
  unfold rebate
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have h : max 0 (1 - b) ≤ 1 := max_le zero_le_one (by linarith)
  exact_mod_cast h

include pos in
/-- UNTESTED. Every weight is at most one. -/
theorem weight_le_one_of_pos (z : Seed D) (h : Hash) (v : Sites → Ans) (y : Ans) (tp : Coins) :
    weight a Q loss z h v y tp ≤ 1 := by
  unfold weight
  exact mul_le_one' (ind_le_one _) (rebate_le_one _ (pos z v y))

include pos in
/-- UNTESTED. Every expense is at most one. -/
theorem expense_le_one (x : Snapshot D) (fib : FibTab) (T : DigTab) (tp : Coins) :
    expense sites roots cb a Q x fib T loss tp ≤ 1 := by
  unfold expense expenseAt optionPay
  split
  · exact zero_le_one
  · exact weight_le_one_of_pos a Q loss pos _ _ _ _ _

include pos in
/-- UNTESTED. Every stake is at most one. -/
theorem stake_le_one (x : Snapshot D × Side) : stake sites roots cb dec a Q loss x ≤ 1 := by
  unfold stake
  calc _ ≤ expectedValue (ST (dec x.1)) (fun _ => (1 : ℝ≥0∞)) :=
        expectedValue_mono _ fun T => expense_le_one sites roots cb a Q loss pos _ _ _ _
    _ = 1 := expectedValue_const (by simp) _

include pos in
/-- UNTESTED. The average stake over the extended keys is at most one. -/
theorem stake_avg_le_one :
    expectedValue (extended sites roots cb (sideDraw dec a)) (stake sites roots cb dec a Q loss) ≤ 1 := by
  calc _ ≤ expectedValue (extended sites roots cb (sideDraw dec a)) (fun _ => (1 : ℝ≥0∞)) :=
        expectedValue_mono _ fun x => stake_le_one sites roots cb dec a Q loss pos x
    _ = 1 := expectedValue_const (by simp) _

include pos in
/-- UNTESTED. The average stake over the extended keys is finite. -/
theorem stake_avg_ne_top :
    expectedValue (extended sites roots cb (sideDraw dec a)) (stake sites roots cb dec a Q loss) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (stake_avg_le_one sites roots cb dec a Q loss pos)

#print axioms stake_le_one
#print axioms stake_avg_ne_top
end
end Alias29.Shortage.Replay
