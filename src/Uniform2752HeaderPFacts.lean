import Uniform2754HeaderPHeader
import Uniform2754HeaderPForecast
import Uniform2754HeaderPAllowance
import Uniform2752DrawPInstance
set_option autoImplicit false

/-! UNTESTED port of `Uniform2754HeaderPFacts`.  The 2,754 `Facts P` pinned the draw scale `P.K / 4379` and four header
bounds: 157892 (aggregate), 543 (rest), 157349 (charge), 157263/10^12 (forecast).  Here the reference point `P0` (2,754: K =
4379) and the four bounds (`Consts`) are parameters; `P.K / 4379` is `rel P0 P`. -/
namespace Short2755.Primary.RootGame.Alias29.Draw2754P.HeaderP2752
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
open Short2755.Primary.RootGame.Alias29.Draw2754P.Instance2752 (rel)

/-- The header bounds of the reference point (2,754: 157892, 543, 157349, 157263/10^12). -/
structure Consts where
  agg : ℚ
  rest : ℚ
  charge : ℚ
  forecast : ℚ

structure Facts (P0 P : _root_.Alias29.U2754.DigestP.Point) (c : Consts) : Prop where
  eq_cap : ∀ k : Fin 3, (npos k : ℚ) * Draw2754P.unitCap P k =
    (_root_.Alias29.Header.Price.U2754P.factor0 P * (250/251) / 10^12) *
      _root_.Alias29.Header.Price.mult k
  header_forecast : ∀ (I K : Type) [Fintype I] [Fintype K]
    (w : Row), w ∈ tightTable → ∀ (ν : Law K) (m : K → Mask (Fin 512))
    (t : K → _root_.Alias29.U2754.DigestP.Carry P)
    (μ : Law I) (y : Place → I → ℚ),
    (∀ j, μ.ev (y j) ≤ ν.ev fun k =>
      batch (Draw2754P.conditionalDraw P (m k) (t k)) (Draw2754P.readHeader P (m k) j)
        (2^40+w.cap) (fun _ => 0) default) →
    μ.ev (sumAt y) ≤ rel P0 P * c.forecast
  aggregate : ∀ (r : Row), r ∈ tightTable → ∀ {V : ℚ}, Zm ≤ V → V ≤ Z →
    ∀ (f : Fin 3 → ℕ → ℚ), (∀ k j, 98 < j → f k j ≤ 1) →
    (∀ k j, j ≤ 98 → f k j ≤ _root_.Alias29.Header.Price.raw k j) →
    _root_.Alias29.Header.Price.U2754P.factor0 P *
      (∑ k : Fin 3, _root_.Alias29.Header.Price.mult k *
        Distinct.single (Reweighted.rate V k) (f k) (2^40+r.cap) 0) ≤
      rel P0 P * c.agg
  rest : _root_.Alias29.Header.Price.U2754P.factor0 P *
      ((_root_.Alias29.Header.Price.mult 0 + _root_.Alias29.Header.Price.mult 1 +
        _root_.Alias29.Header.Price.mult 2) * _root_.Alias29.Header.Price.rest) ≤
    rel P0 P * c.rest
  charge : ∀ r : Row, r ∈ tightTable →
    (_root_.Alias29.Header.Price.U2754P.billTop P r : ℚ) <
      rel P0 P * c.charge * (_root_.Alias29.Header.Price.billBot : ℚ)

end
end Short2755.Primary.RootGame.Alias29.Draw2754P.HeaderP2752
