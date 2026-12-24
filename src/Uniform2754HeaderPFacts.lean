import Uniform2754HeaderPHeader
import Uniform2754HeaderPForecast
import Uniform2754HeaderPAllowance
namespace Short2755.Primary.RootGame.Alias29.Draw2754P.HeaderP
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

/-- The numeric facts of the header layer at the point `P`.  Each field is the statement of
one old theorem with the draw scale replaced by `P.K / 4379` and the old literals replaced
by the point-dependent quantities. -/
structure Facts (P : _root_.Alias29.U2754.DigestP.Point) : Prop where
  /-- Old `Allowance.eq_cap`. -/
  eq_cap : ∀ k : Fin 3, (npos k : ℚ) * Draw2754P.unitCap P k =
    (_root_.Alias29.Header.Price.U2754P.factor0 P * (250/251) / 10^12) *
      _root_.Alias29.Header.Price.mult k
  /-- Old `HeaderForecast.header_forecast`. -/
  header_forecast : ∀ (I K : Type) [Fintype I] [Fintype K]
    (w : Row), w ∈ tightTable → ∀ (ν : Law K) (m : K → Mask (Fin 512))
    (t : K → _root_.Alias29.U2754.DigestP.Carry P)
    (μ : Law I) (y : Place → I → ℚ),
    (∀ j, μ.ev (y j) ≤ ν.ev fun k =>
      batch (Draw2754P.conditionalDraw P (m k) (t k)) (Draw2754P.readHeader P (m k) j)
        (2^40+w.cap) (fun _ => 0) default) →
    μ.ev (sumAt y) ≤ ((P.K : ℚ) / 4379) * (157263/10^12)
  /-- Old `Header.aggregate`. -/
  aggregate : ∀ (r : Row), r ∈ tightTable → ∀ {V : ℚ}, Zm ≤ V → V ≤ Z →
    ∀ (f : Fin 3 → ℕ → ℚ), (∀ k j, 98 < j → f k j ≤ 1) →
    (∀ k j, j ≤ 98 → f k j ≤ _root_.Alias29.Header.Price.raw k j) →
    _root_.Alias29.Header.Price.U2754P.factor0 P *
      (∑ k : Fin 3, _root_.Alias29.Header.Price.mult k *
        Distinct.single (Reweighted.rate V k) (f k) (2^40+r.cap) 0) ≤
      ((P.K : ℚ) / 4379) * 157892
  /-- The first bound inside the proof of old `Header.aggregate`. -/
  rest : _root_.Alias29.Header.Price.U2754P.factor0 P *
      ((_root_.Alias29.Header.Price.mult 0 + _root_.Alias29.Header.Price.mult 1 +
        _root_.Alias29.Header.Price.mult 2) * _root_.Alias29.Header.Price.rest) ≤
    ((P.K : ℚ) / 4379) * 543
  /-- Old `Header.charge`, cast to the rationals. -/
  charge : ∀ r : Row, r ∈ tightTable →
    (_root_.Alias29.Header.Price.U2754P.billTop P r : ℚ) <
      ((P.K : ℚ) / 4379) * 157349 * (_root_.Alias29.Header.Price.billBot : ℚ)

end
end Short2755.Primary.RootGame.Alias29.Draw2754P.HeaderP
