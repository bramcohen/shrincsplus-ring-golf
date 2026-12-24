import Uniform2754HeaderPAll
import Uniform2754HeaderPForecast
import Uniform2754HeaderPAllowance
import Uniform2754HeaderPFacts
namespace Short2755.Primary.RootGame.Alias29.Draw2754P.HeaderP.All
open Short2755 Short2755.Primary.RootGame.CountCert
open Short2755.Primary Short2755.Windows Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.Load Short2755.Primary.RootGame.Distinct
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
open _root_.Alias29.Header.Price
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

theorem extra_total (P : _root_.Alias29.U2754.DigestP.Point) (w : Row) (hw : w ∈ tightTable)
    (m : Mask (Fin 512)) :
    ∑ k, (Distinct.count Census.tier m.allowed k : ℚ) *
      Distinct.single (Reweighted.rate m.weight k) (Draw2754P.extra P k) (2^40+w.cap) 0 ≤
        ((P.K : ℚ) / 4379) * (157263/10^12) := by
  refine (sum_le_sum fun k _ => Draw2754P.extra_sum P
    (_root_.Alias29.Header.Price.U2754P.factor0 P) (eq_cap_all P) m k _).trans ?_
  rw [← mul_sum]
  have h := aggregate_all P w hw m.limits.1 m.limits.2 _root_.Alias29.Header.Price.debit
    (fun _ _ h => (if_neg (not_le.mpr h)).le) (fun _ _ h => (if_pos h).le)
  have hq := (K_pos P).le
  have hn : (157892 : ℚ) * (250/251) ≤ 157263 := by norm_num
  have h2 := mul_le_mul_of_nonneg_left hn hq
  nlinarith [h, h2, hq]

theorem forecast (P : _root_.Alias29.U2754.DigestP.Point) : ForecastAt P := by
  intro I K _ _ w hw ν m t μ y h
  refine (Load.HighLaw.collectTotal ν μ y _ h).trans ?_
  refine le_trans (RootGame.mono ν ?_) (RootGame.const ν _).le
  intro k
  refine le_trans (b:=Distinct.total (2^40+w.cap)
    (fun l j => Reweighted.rate (m l).weight (Census.tier j))
    (masked Census.tier (fun l => (m l).allowed) (Draw2754P.extra P)) k) ?_ ?_
  · exact sum_le_sum fun j _ => Draw2754P.header_at P (m k) (t k) j _
  rw [Reweighted.group]
  exact extra_total P w hw (m k)
#print axioms forecast

theorem facts (P : _root_.Alias29.U2754.DigestP.Point) : Facts P :=
  facts_of_forecast P (forecast P)
#print axioms facts
end
end Short2755.Primary.RootGame.Alias29.Draw2754P.HeaderP.All
