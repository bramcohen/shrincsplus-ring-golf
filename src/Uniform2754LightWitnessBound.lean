import Uniform2754LightGainRoom
import Uniform2754FinalWitness
import Alias29ColumnContest

namespace Short2755.Primary.RootGame.Alias29.External.Final2754
open OracleComp OracleSpec ShrincsGolf
open scoped ENNReal Classical
open Reentry.Ledger2754
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

/-- The witness must bound the probability supplied by the caller. -/
structure EventWitness (Q : ℕ) (actual : ℝ≥0∞) where
  K : Type
  I : Type
  J : Type
  [finiteI : Fintype I]
  [finiteJ : Fintype J]
  keys : ProbComp K
  fail : K → _root_.Short2755.Primary.RootGame.CellChoice.Build.KeyTail.Failures
  pay : K → ℝ≥0∞
  proof : Witness keys fail pay Q actual I J

theorem EventWitness.bound {Q : ℕ} {actual : ℝ≥0∞} (w : EventWitness Q actual)
    (budget : ∃ room, Fits room ∧ 0 ≤ room + Draw2754.gain) (low : 3 ≤ Q) :
    actual ≤ (Q : ℝ≥0∞) / 2 ^ SECURITY_BITS := by
  letI := w.finiteI
  letI := w.finiteJ
  have h := witnessed w.keys w.fail w.pay Q actual (fits_gain_iff.mp budget)
    (by simp) low w.proof
  have normalize : ENNReal.ofReal (((Q : ℚ) * (1/2^127)) : ℝ) =
      (Q : ℝ≥0∞) / 2 ^ SECURITY_BITS := by
    unfold SECURITY_BITS
    rw [mul_one_div, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [← normalize]
  exact h

#print axioms EventWitness.bound
end Short2755.Primary.RootGame.Alias29.External.Final2754
