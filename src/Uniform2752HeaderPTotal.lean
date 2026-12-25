import Uniform2752HeaderPAll
import Uniform2754HeaderPForecast
import Uniform2754HeaderPAllowance
import Uniform2752HeaderPFacts
set_option autoImplicit false

/-! UNTESTED port of `Uniform2754HeaderPTotal`.  The 2,754 `extra_total` used `157892 * (250/251) <= 157263`; here that is the
hypothesis `link : c.agg * (250/251) <= c.forecast` (true for the 2,754 values, 157892 and 157263), and the reference `R` carries the
rest.  `forecast` therefore holds for every point whenever `link` holds. -/
namespace Short2755.Primary.RootGame.Alias29.Draw2754P.HeaderP2752.All
open Short2755 Short2755.Primary.RootGame.CountCert
open Short2755.Primary Short2755.Windows Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.Load Short2755.Primary.RootGame.Distinct
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
open _root_.Alias29.Header.Price
open Short2755.Primary.RootGame.Alias29.Draw2754P.Instance2752 (rel rel_pos ratio_scale unitCap_scale)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Short2755.Primary.RootGame.Alias29.Draw2754P.HeaderP2752

variable (R : Reference)

theorem extra_total (link : R.c.agg * (250/251) ≤ R.c.forecast)
    (P : _root_.Alias29.U2754.DigestP.Point) (w : Row) (hw : w ∈ tightTable)
    (m : Mask (Fin 512)) :
    ∑ k, (Distinct.count Census.tier m.allowed k : ℚ) *
      Distinct.single (Reweighted.rate m.weight k) (Draw2754P.extra P k) (2^40+w.cap) 0 ≤
        rel R.P0 P * R.c.forecast := by
  refine (sum_le_sum fun k _ => Draw2754P.extra_sum P
    (_root_.Alias29.Header.Price.U2754P.factor0 P) (eq_cap_all R P) m k _).trans ?_
  rw [← mul_sum]
  have h := aggregate_all R P w hw m.limits.1 m.limits.2 _root_.Alias29.Header.Price.debit
    (fun _ _ h => (if_neg (not_le.mpr h)).le) (fun _ _ h => (if_pos h).le)
  have hq := (rel_pos R.P0 P).le
  have h2 := mul_le_mul_of_nonneg_left link hq
  nlinarith [h, h2, hq]

theorem forecast (link : R.c.agg * (250/251) ≤ R.c.forecast)
    (P : _root_.Alias29.U2754.DigestP.Point) : ForecastAt R P := by
  intro I K _ _ w hw ν m t μ y h
  refine (Load.HighLaw.collectTotal ν μ y _ h).trans ?_
  refine le_trans (RootGame.mono ν ?_) (RootGame.const ν _).le
  intro k
  refine le_trans (b:=Distinct.total (2^40+w.cap)
    (fun l j => Reweighted.rate (m l).weight (Census.tier j))
    (masked Census.tier (fun l => (m l).allowed) (Draw2754P.extra P)) k) ?_ ?_
  · exact sum_le_sum fun j _ => Draw2754P.header_at P (m k) (t k) j _
  rw [Reweighted.group]
  exact extra_total R link P w hw (m k)
#print axioms forecast

theorem facts (link : R.c.agg * (250/251) ≤ R.c.forecast) (P : _root_.Alias29.U2754.DigestP.Point) :
    Facts R.P0 P R.c :=
  facts_of_forecast R P (forecast R link P)
#print axioms facts
end
end Short2755.Primary.RootGame.Alias29.Draw2754P.HeaderP2752.All
