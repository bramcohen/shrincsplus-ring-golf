import Uniform2754LightScreenWin
import Alias29ColumnAudit

/-! UNTESTED. The gated win expression through `remaining` (`max 0 (routed - loss)`): with a nonnegative loss, the extended real value of `remaining` is at most the
expected gated win indicator. Only an upper bound, never an equality: clipping and expectation are not interchanged, and the loss is kept where it is used. -/
namespace Short2755.Primary.RootGame.Alias29.External.Experiment
open Windows RateAudit Finset Counter92 ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 17000
set_option exponentiation.threshold 10000
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.Contest _root_.Alias29.Images ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Projection

variable (player : Player) (Q : ℕ) (D : Finset Query)

/-- UNTESTED. Clipping at zero does not change the extended real value of a rational. -/
theorem ofReal_max_zero (x : ℚ) : ENNReal.ofReal ((max 0 x : ℚ) : ℝ) = ENNReal.ofReal (x : ℝ) := by
  by_cases h : 0 ≤ x
  · rw [max_eq_right h]
  · rw [max_eq_left (not_le.mp h).le, Rat.cast_zero, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos]
    exact_mod_cast (not_le.mp h).le

/-- UNTESTED. The remaining payoff after a nonnegative loss is at most the expected gated win indicator of `routed_eq_dice`. -/
theorem remaining_le_dice (order : Order D) (loss : Pay D) (hl : ∀ z v y, 0 ≤ loss z v y)
    (z : Seed D) (v : Sites → Ans) (y : Ans) :
    ENNReal.ofReal ((remaining (machinePrograms candidate) player Q D order loss z v y : ℚ) : ℝ) ≤
      expectedValue (dice player z.1) (fun tp => ind (succeeds player z.1 Q
        (extend D ∅ ((order.root z.1).install ((order.left z.1).install z.2 v) (fun _ => y))) tp)) := by
  rw [← routed_eq_dice player Q D order z v y]
  unfold remaining
  rw [ofReal_max_zero]
  apply ENNReal.ofReal_le_ofReal
  have : routed (machinePrograms candidate) player Q D order z v y - loss z v y ≤
      routed (machinePrograms candidate) player Q D order z v y := sub_le_self _ (hl z v y)
  exact_mod_cast this

#print axioms remaining_le_dice
end
end Short2755.Primary.RootGame.Alias29.External.Experiment
