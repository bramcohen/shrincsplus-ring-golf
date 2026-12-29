import Uniform2754StatusComparison

/-! Pay the retained-win overhead from the four initial reads. -/
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open CellChoice.Build KeyTail Final2754

def castQ (x : ℚ) : ℝ≥0∞ := ENNReal.ofReal (x : ℝ)

def debit (N : ℕ) (ε : ℚ) : ℚ :=
  1/2^1500 + 3115008 * 2^40 * floorQ * ε + 6 * N * floorQ^2

def credit (ε : ℚ) : ℚ := 4 * floorQ * (1 - ε)

/-- Exact endpoint check and monotonicity in both parameters. -/
theorem scalar_top {N : ℕ} {ε : ℚ} (hn : N ≤ 2^127) (he : ε ≤ 1/2^160) :
    floorQ + biasFactor * debit N ε ≤ biasFactor * credit ε := by
  have hb : 0 ≤ biasFactor := by decide +kernel
  have hf : 0 ≤ floorQ := by decide +kernel
  have d : debit N ε ≤ debit (2^127) (1/2^160) := by
    unfold debit
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity)))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn)
        (by norm_num)) (sq_nonneg _))
  have c : credit (1/2^160) ≤ credit ε :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left he 1) (by positivity)
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left d hb)).trans
    (le_trans (by decide +kernel) (mul_le_mul_of_nonneg_left c hb))

/-- No finiteness assumption on the common charge or the reader amount. -/
theorem top_of_path {N : ℕ} {ε : ℚ} (hn : N ≤ 2^127) (h0 : 0 ≤ ε)
    (he : ε ≤ 1/2^160) {win installed common bill : ℝ≥0∞}
    (transfer : win ≤ castQ floorQ + castQ biasFactor * installed)
    (path : installed ≤ common + castQ (debit N ε))
    (source : common + castQ (credit ε) ≤ bill) :
    win ≤ castQ biasFactor * bill := by
  have hb : 0 ≤ biasFactor := by decide +kernel
  have hf : 0 ≤ floorQ := by decide +kernel
  have hd : 0 ≤ debit N ε := by unfold debit; positivity
  have e : castQ floorQ + castQ biasFactor * castQ (debit N ε) ≤
      castQ biasFactor * castQ (credit ε) := by
    unfold castQ
    rw [← ENNReal.ofReal_mul (Rat.cast_nonneg.mpr hb),
      ← ENNReal.ofReal_mul (Rat.cast_nonneg.mpr hb), ← Rat.cast_mul, ← Rat.cast_mul,
      ← ENNReal.ofReal_add (Rat.cast_nonneg.mpr hf) (Rat.cast_nonneg.mpr (mul_nonneg hb hd)),
      ← Rat.cast_add]
    exact ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (scalar_top hn he))
  refine transfer.trans ((add_le_add le_rfl (mul_le_mul' le_rfl path)).trans
    (le_trans ?_ (mul_le_mul' le_rfl source)))
  rw [mul_add, mul_add, add_left_comm]
  exact add_le_add le_rfl e

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
