import RetryRatesGap
import ShortChanceLoss49

/-! UNTESTED. `RetryBudget.step` for the sharper envelope `loss49`: with a ≥ 1/120000 and b - a ≤ b/49152 the
skip/retry mix of `loss49` is at most `loss49` with one more attempt; at the actual acceptance `Alt131.acc` and
attempt rate `rate a` both premises hold (`rates`, `rate_gap`). -/
namespace Short2755.Primary.RootGame.RetryBudget
open Windows RateAudit FitsCert ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 4000
set_option exponentiation.threshold 5000

/-- UNTESTED. One step of the sharper envelope. -/
theorem step49 (n k : ℕ) (a b : ℚ) (ha : 1/120000 ≤ a) (hb : b-a ≤ b/49152) :
    (1-b)*loss49 n (k+1) + (b-a)*loss49 n k ≤ loss49 (n+1) (k+1) := by
  have h₁ := mul_le_mul_of_nonneg_right (show 1-a ≤ R by unfold R; linarith)
    (pow_nonneg (show 0 ≤ R by decide +kernel) n)
  have h₂ := mul_le_mul_of_nonneg_right (show b-a ≤ b*(1/49152) by linarith)
    (pow_nonneg (show (0:ℚ) ≤ 1/49152 by norm_num) k)
  unfold loss49
  rw [pow_succ,pow_succ]
  linarith only [h₁,h₂]

/-- UNTESTED. The step at the actual acceptance and attempt rate. -/
theorem step49_rate (bd : Bad) (n k : ℕ) :
    (1-Alt131.acc)*loss49 n (k+1) + (Alt131.acc-rate bd)*loss49 n k ≤ loss49 (n+1) (k+1) :=
  step49 n k _ _ (rates bd).1 (rate_gap bd)

#print axioms step49
#print axioms step49_rate
end
end Short2755.Primary.RootGame.RetryBudget
