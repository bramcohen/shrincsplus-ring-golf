import Uniform2752FinalPInterval
import Uniform2754HeaderLedger
import Uniform2754DrawPScale
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External.Final2752P
open Short2755.Primary.RootGame.Alias29.External.Final2754P
open Windows RateAudit Finset Census Batch
open CellChoice.Build
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open Final2754
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

open _root_.Uniform2754.Calls.DigestP (acceptance)

theorem acc_base_pos (P : _root_.Alias29.U2754.DigestP.Point) : 0 < Alt131.acc := by
  have h := _root_.Short2755.Primary.RootGame.Alias29.Draw2754P.full_mass P
  have hr := _root_.Short2755.Primary.RootGame.Alias29.Draw2754P.ratio_pos P
  have hp := acc_pos P
  rw [h] at hp
  by_contra hn
  push_neg at hn
  nlinarith [mul_nonneg hr.le (neg_nonneg.mpr hn)]

variable {S : ScanSheet}

theorem tighterMeanCapP (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan S P)
    (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    (r*S.linCap/10^6 + 1/10^6)/2^127 + (r*r*S.heavyCap/10^6/2^127 + Cap.F w) ≤
      (Alt131.acc/2)*(1/2/scaled P) := by
  have hs := scaled_pos P
  have h1 : scaled P ≤ ((S.Khi:ℚ)/S.K0) * S.a0 * 2^127 := by
    unfold scaled
    exact mul_le_mul_of_nonneg_right (acc_le P hK) (by have := S.a0_pos; positivity)
  have h2 : 1/2/(((S.Khi:ℚ)/S.K0)*S.a0*2^127) ≤ 1/2/scaled P := by
    gcongr
  have ha : 0 ≤ Alt131.acc/2 := (div_pos (acc_base_pos P) (by norm_num)).le
  exact (S.end_meanCap w r h).trans (mul_le_mul_of_nonneg_left h2 ha)

#print axioms tighterMeanCapP
end
end Short2755.Primary.RootGame.Alias29.External.Final2752P