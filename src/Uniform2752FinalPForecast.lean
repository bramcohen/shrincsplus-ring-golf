import Uniform2754HeaderPForecast
import Uniform2754HeaderPAllowance
import Uniform2754HeaderAllowance
import Uniform2754HeaderReplay
import Uniform2754DrawPrice
import Uniform2754DrawScale
import Uniform2752FinalPInterval
import Alias29ExternalTicket
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
theorem ratio_ref : _root_.Short2755.Primary.RootGame.Alias29.Draw2754.ratio = 4379/4002 := by
 decide +kernel
theorem ratio_scale (P : _root_.Alias29.U2754.DigestP.Point) :
  ratio P = (P.K:ℚ)/4379 * _root_.Short2755.Primary.RootGame.Alias29.Draw2754.ratio := by
 rw [ratio_ref]; unfold ratio; ring
theorem eq_cap (P : _root_.Alias29.U2754.DigestP.Point) (k : Fin 3) :
  (npos k:ℚ) * unitCap P k =
   (((P.K:ℚ)/4379 * _root_.Alias29.Header.Price.U2754.factor0) * (250/251) / 10^12) * _root_.Alias29.Header.Price.mult k := by
 have e := _root_.Short2755.Primary.RootGame.Alias29.Draw2754.eq_cap k
 have c : unitCap P k = (P.K:ℚ)/4379 *
   _root_.Short2755.Primary.RootGame.Alias29.Draw2754.unitCap k := by
  rw [cap_scale P, _root_.Short2755.Primary.RootGame.Alias29.Draw2754.cap_scale k,
   ← mul_assoc, ← ratio_scale P]
 rw [c]
 linear_combination ((P.K:ℚ)/4379) * e
theorem extra_total (P : _root_.Alias29.U2754.DigestP.Point) (w : Row) (hw : w ∈ tightTable)
  (m : Mask (Fin 512)) :
  ∑ k, (Distinct.count Census.tier m.allowed k:ℚ) *
    Distinct.single (Reweighted.rate m.weight k) (extra P k) (2^40+w.cap) 0 ≤
     (P.K:ℚ)/4379 * (157263/10^12) := by
 have hs : 0 ≤ (P.K:ℚ)/4379 := by positivity
 refine (sum_le_sum fun k _ => extra_sum P
  ((P.K:ℚ)/4379 * _root_.Alias29.Header.Price.U2754.factor0) (eq_cap P) m k _).trans ?_
 rw [←mul_sum]
 have h := _root_.Alias29.Header.Price.U2754.aggregate w hw m.limits.1 m.limits.2
  _root_.Alias29.Header.Price.debit
  (fun _ _ h => (if_neg (not_le.mpr h)).le) (fun _ _ h => (if_pos h).le)
 have hs' : 0 ≤ (P.K:ℚ)/4379 * (250/251) / 10^12 := by positivity
 calc _ = ((P.K:ℚ)/4379 * (250/251) / 10^12) * (_root_.Alias29.Header.Price.U2754.factor0 *
       ∑ k : Fin 3, _root_.Alias29.Header.Price.mult k * Distinct.single (Reweighted.rate m.weight k)
         (_root_.Alias29.Header.Price.debit k) (2^40+w.cap) 0) := by ring
  _ ≤ ((P.K:ℚ)/4379 * (250/251) / 10^12) * 157892 := mul_le_mul_of_nonneg_left h hs'
  _ ≤ (P.K:ℚ)/4379 * (157263/10^12) := by
      have e : ((P.K:ℚ)/4379 * (250/251) / 10^12) * 157892 =
       (P.K:ℚ)/4379 * (157892 * 250 / 251 / 10^12) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (by norm_num) hs
#print axioms extra_total
theorem header_forecast (P : _root_.Alias29.U2754.DigestP.Point) {I K : Type} [Fintype I] [Fintype K]
  (w : Row) (hw : w ∈ tightTable) (ν : Law K) (m : K → Mask (Fin 512))
  (t : K → _root_.Alias29.U2754.DigestP.Carry P)
  (μ : Law I) (y : Place → I → ℚ)
  (h : ∀ j, μ.ev (y j) ≤ ν.ev fun k =>
    batch (conditionalDraw P (m k) (t k)) (readHeader P (m k) j)
     (2^40+w.cap) (fun _ => 0) default) :
  μ.ev (sumAt y) ≤ (P.K:ℚ)/4379 * (157263/10^12) := by
 refine (Load.HighLaw.collectTotal ν μ y _ h).trans ?_
 refine le_trans (RootGame.mono ν ?_) (RootGame.const ν _).le
 intro k
 refine le_trans (b:=Distinct.total (2^40+w.cap)
  (fun l j => Reweighted.rate (m l).weight (Census.tier j))
  (masked Census.tier (fun l => (m l).allowed) (extra P)) k) ?_ ?_
 · exact sum_le_sum fun j _ => header_at P (m k) (t k) j _
 rw [Reweighted.group]
 exact extra_total P w hw (m k)
#print axioms header_forecast
theorem forecast_scan (P : _root_.Alias29.U2754.DigestP.Point) {H : ℕ}
  (hK : _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval.InScanH H P)
  {I K : Type} [Fintype I] [Fintype K]
  (w : Row) (hw : w ∈ tightTable) (ν : Law K) (m : K → Mask (Fin 512))
  (t : K → _root_.Alias29.U2754.DigestP.Carry P)
  (μ : Law I) (y : Place → I → ℚ)
  (h : ∀ j, μ.ev (y j) ≤ ν.ev fun k =>
    batch (conditionalDraw P (m k) (t k)) (readHeader P (m k) j)
     (2^40+w.cap) (fun _ => 0) default) :
  μ.ev (sumAt y) ≤ (H:ℚ)/4379 * (157263/10^12) :=
 (header_forecast P w hw ν m t μ y h).trans
  (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hK.hi) (by norm_num)) (by norm_num))
#print axioms forecast_scan
theorem forecast_5713 (P : _root_.Alias29.U2754.DigestP.Point)
  (hK : _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval.InScanH 5713 P)
  {I K : Type} [Fintype I] [Fintype K]
  (w : Row) (hw : w ∈ tightTable) (ν : Law K) (m : K → Mask (Fin 512))
  (t : K → _root_.Alias29.U2754.DigestP.Carry P)
  (μ : Law I) (y : Place → I → ℚ)
  (h : ∀ j, μ.ev (y j) ≤ ν.ev fun k =>
    batch (conditionalDraw P (m k) (t k)) (readHeader P (m k) j)
     (2^40+w.cap) (fun _ => 0) default) :
  μ.ev (sumAt y) ≤ 30980811/151000000000000 :=
 (forecast_scan P hK w hw ν m t μ y h).trans (le_of_eq (by norm_num))
#print axioms forecast_5713
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
