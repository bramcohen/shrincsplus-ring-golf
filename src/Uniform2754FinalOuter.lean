import Alias29ExternalTotal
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

def perAction : ℚ := 17*(1/2^128)^2+4/2^272

theorem action_room (q : ℕ) : (q:ℚ)*perAction ≤ (tier-Refined.reducedTier)*allowanceAt q := by
  have h := lossCapFits q
  have c : perAction ≤ (223/10^9:ℚ)/2^127 := by decide +kernel
  unfold extraRoom lossCap at h
  exact (mul_le_mul_of_nonneg_left c (Nat.cast_nonneg q)).trans (le_of_add_le_add_left h)

theorem pay_limit (q : ℕ) (low : 1 ≤ q) :
    biasFactor*(Refined.reducedTier*allowanceAt q + 1/2^160 + q*perAction) ≤
      q*(1/2^127) := by
  have h := tierPad q low
  have a := allowancePos q
  have t : 0 ≤ tier := by decide +kernel
  have r : 0 ≤ residualBudget := by decide +kernel
  have b : 0 ≤ biasFactor := by decide +kernel
  have p := padPositive q 0 le_rfl
  apply le_trans _ h
  apply le_trans _ (le_mul_of_one_le_left (by positivity) (by decide +kernel))
  apply le_trans _ (le_add_of_nonneg_left p)
  apply mul_le_mul_of_nonneg_left _ b
  linarith only [action_room q,r]

theorem horizon (Q : ℕ) (h : 3 ≤ Q) :
    1/2^132 + biasFactor*(Refined.reducedTier*allowanceAt (Q-2) + 1/2^160 +
      ((Q-2:ℕ):ℚ)*perAction) ≤ Q*(1/2^127) := by
  have e := pay_limit (Q-2) (by omega)
  rw [Nat.cast_sub (by omega : 2 ≤ Q)] at e ⊢
  linarith only [e]

variable {K : Type} (keys : ProbComp K) (fail : K → Failures)
    (pay : K → ℝ≥0∞) (Q : ℕ)

theorem mixed_horizon (low : 3 ≤ Q) (law : Laws keys fail)
    (main : ∀ k, strong (fail k) → pay k ≤ ENNReal.ofReal (allowanceAt (Q-2):ℝ))
    (weak : ∀ k, ¬strong (fail k) → usable (fail k) →
      pay k ≤ ENNReal.ofReal ((3*allowanceAt (Q-2):ℚ):ℝ))
    (bad : ∀ k, ¬usable (fail k) → pay k ≤ 1)
    (actual : ℝ≥0∞)
    (bridge : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      (expectedValue keys pay + ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  have a := allowancePos (Q-2)
  have b : 0 ≤ biasFactor := by decide +kernel
  have r : 0 ≤ Refined.reducedTier := by decide +kernel
  have e : 0 ≤ perAction := by decide +kernel
  have t := Refined.blend keys fail law pay _ a main weak bad
  refine bridge.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add t le_rfl) (by exact bot_le))).trans ?_)
  have z := ENNReal.ofReal_le_ofReal (Rat.cast_le (K:=ℝ) |>.mpr (horizon Q low))
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_add,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (Rat.cast_nonneg.mpr b),
    ENNReal.ofReal_add (by positivity) (by positivity)] at z
  simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using z

#print axioms mixed_horizon
end Final2754
end
end Short2755.Primary.RootGame.Alias29.External

-- rss41004
