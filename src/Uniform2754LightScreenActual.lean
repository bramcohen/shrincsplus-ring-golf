import Uniform2754LightScreenProject
import Alias29ColumnKernel

/-! UNTESTED. Monotonicity of `Experiment.actual` in the reward, from `Column.projected_mono`. Nothing is assumed between unrelated distributions: `lower` and `sampleCell`
keep their own laws, and only the reward changes, pointwise. The coupling of `actual` to the stopped comparison is NOT proved here and stays a named premise. -/
namespace Short2755.Primary.RootGame.Alias29.External.Experiment
open Windows RateAudit Finset Counter92 ShrincsGolfCandidate.CodeW
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Alt131.Bucket
open _root_.Alias29.Shortage (Ans)

variable {I K : Type} {Q : ℕ} (lower : K → ProbComp I)
  (plan : I → Column.Top.Plan Sites) (reward reward' : I → (Sites → Ans) → Ans → ℚ)

/-- UNTESTED. A pointwise larger reward gives a larger payoff. -/
theorem payoff_mono (h : ∀ i x y, reward i x y ≤ reward' i x y) (i : I) (c : Cell (Q := Q)) :
    payoff plan reward i c ≤ payoff plan reward' i c :=
  Column.projected_mono _ _ _ (h i) _ _ _

/-- UNTESTED. A pointwise larger reward gives a larger actual value, for every key. -/
theorem actual_mono (h : ∀ i x y, reward i x y ≤ reward' i x y) (k : K) :
    actual (Q := Q) lower plan reward k ≤ actual (Q := Q) lower plan reward' k := by
  unfold actual
  apply expectedValue_mono
  intro i
  apply expectedValue_mono
  intro c
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast payoff_mono plan reward reward' h i c)

#print axioms actual_mono
end
end Short2755.Primary.RootGame.Alias29.External.Experiment
