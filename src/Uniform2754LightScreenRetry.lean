import Alias29ExternalLedger

/-! UNTESTED. The retry term of the comparisons is a concrete tiny number: for `n <= 2^41`, `extraRetry` is at most `1/2^348` (strong branch, `Search.retries`) and the
wide retry term `1 - (Wide.tries h t)^n` is at most `1/2^231` (`Wide.repeated`). Both come from existing bounds; no power of a conditional quantity is taken here. -/
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail
variable (u : Key) (n : ℕ)

/-- UNTESTED. The strong-branch retry term is at most `1/2^348`. -/
theorem extraRetry_le (hn : n ≤ 2^41) (f : Failures) :
    extraRetry u n f ≤ ENNReal.ofReal ((1/2^348 : ℚ) : ℝ) := by
  unfold extraRetry
  split
  next h =>
    apply ENNReal.ofReal_le_ofReal
    exact_mod_cast Search.retries (strongKey u f h) n hn
  · exact zero_le _

/-- UNTESTED. The wide-branch retry term is at most `1/2^231`. -/
theorem wideRetry_le {f : Failures} (h : usable f) (hn : n ≤ 2^41) :
    ENNReal.ofReal ((1-(Wide.tries h u.t)^n : ℚ) : ℝ) ≤ ENNReal.ofReal ((1/2^231 : ℚ) : ℝ) := by
  apply ENNReal.ofReal_le_ofReal
  exact_mod_cast Wide.repeated h u.t n hn

#print axioms extraRetry_le
#print axioms wideRetry_le
end
end Short2755.Primary.RootGame.Alias29.External
