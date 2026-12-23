import Uniform2754FinalAveraged
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail Alt131.Bucket


namespace Final2754

/-- UNTESTED. `horizon` with the fixed loss `F` as a parameter, any `F ≤ 2/2^127`. -/
theorem horizon_fixed (F : ℚ) (hF : F ≤ 2/2^127) (Q : ℕ) (h : 3 ≤ Q) :
    F + biasFactor*(Refined.reducedTier*allowanceAt (Q-2) + 1/2^160 +
      ((Q-2:ℕ):ℚ)*perAction) ≤ Q*(1/2^127) := by
  have e := pay_limit (Q-2) (by omega)
  rw [Nat.cast_sub (by omega : 2 ≤ Q)] at e ⊢
  linarith only [e,hF]

variable {K : Type} (keys : ProbComp K) (fail : K → Failures)
    (pay : K → ℝ≥0∞) (Q : ℕ)

/-- UNTESTED. `mixed_horizon` with the fixed loss `F` as a nonnegative parameter, `F ≤ 2/2^127`, in place of `1/2^132`. -/
theorem mixed_horizon_fixed (F : ℚ) (F0 : 0 ≤ F) (hF : F ≤ 2/2^127)
    (low : 3 ≤ Q) (law : Laws keys fail)
    (main : ∀ k, strong (fail k) → pay k ≤ ENNReal.ofReal (allowanceAt (Q-2):ℝ))
    (weak : ∀ k, ¬strong (fail k) → usable (fail k) →
      pay k ≤ ENNReal.ofReal ((3*allowanceAt (Q-2):ℚ):ℝ))
    (bad : ∀ k, ¬usable (fail k) → pay k ≤ 1)
    (actual : ℝ≥0∞)
    (bridge : actual ≤ ENNReal.ofReal (F:ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      (expectedValue keys pay + ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  have a := allowancePos (Q-2)
  have b : 0 ≤ biasFactor := by decide +kernel
  have r : 0 ≤ Refined.reducedTier := by decide +kernel
  have e : 0 ≤ perAction := by decide +kernel
  have Fr : (0:ℝ) ≤ (F:ℝ) := Rat.cast_nonneg.mpr F0
  have t := Refined.blend keys fail law pay _ a main weak bad
  refine bridge.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add t le_rfl) (by exact bot_le))).trans ?_)
  have z := ENNReal.ofReal_le_ofReal (Rat.cast_le (K:=ℝ) |>.mpr (horizon_fixed F hF Q low))
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_add,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (Rat.cast_nonneg.mpr b),
    ENNReal.ofReal_add (by positivity) (by positivity)] at z
  simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using z

#print axioms horizon_fixed
#print axioms mixed_horizon_fixed
end Final2754
end
end Short2755.Primary.RootGame.Alias29.External
