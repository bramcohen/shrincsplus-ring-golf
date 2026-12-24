import Uniform2754HeaderPInstance
import Uniform2754HeaderPFacts
import Uniform2754DrawPInstance
import Uniform2754DrawPPrice
namespace Short2755.Primary.RootGame.Alias29.Draw2754P.HeaderP.All
open Short2755 Short2755.Primary.RootGame.CountCert
open Short2755.Primary Short2755.Windows Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.Load Short2755.Primary.RootGame.Distinct
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
open _root_.Alias29.Header.Price
open _root_.Short2755.Primary.RootGame.Alias29.Draw2754P.Instance (P0 K_inst)
open _root_.Short2755.Primary.RootGame.Alias29.Draw2754P.HeaderP.Instance (facts0 scale_inst)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

theorem K_pos (P : _root_.Alias29.U2754.DigestP.Point) : (0 : ℚ) < (P.K : ℚ) / 4379 :=
  div_pos (Nat.cast_pos.mpr (Nat.mul_pos (by norm_num) P.hpos)) (by norm_num)

theorem ratio_scale (P : _root_.Alias29.U2754.DigestP.Point) :
    Draw2754P.ratio P = ((P.K : ℚ) / 4379) * Draw2754P.ratio P0 := by
  unfold Draw2754P.ratio
  rw [K_inst]
  push_cast
  ring

theorem unitCap_scale (P : _root_.Alias29.U2754.DigestP.Point) (k : Fin 3) :
    Draw2754P.unitCap P k = ((P.K : ℚ) / 4379) * Draw2754P.unitCap P0 k := by
  rw [Draw2754P.cap_scale P k, Draw2754P.cap_scale P0 k, ratio_scale P]
  ring

theorem accTop_scale (P : _root_.Alias29.U2754.DigestP.Point) :
    (_root_.Alias29.Header.Price.U2754P.accTop P : ℚ) =
      ((P.K : ℚ) / 4379) * (_root_.Alias29.Header.Price.U2754P.accTop P0 : ℚ) := by
  unfold _root_.Alias29.Header.Price.U2754P.accTop
  rw [K_inst]
  generalize (2826625351680 * 2^52 * 255^15 * 16773 : ℕ) = C
  push_cast
  ring

theorem factor0_scale (P : _root_.Alias29.U2754.DigestP.Point) :
    _root_.Alias29.Header.Price.U2754P.factor0 P =
      ((P.K : ℚ) / 4379) * _root_.Alias29.Header.Price.U2754P.factor0 P0 := by
  unfold _root_.Alias29.Header.Price.U2754P.factor0
  rw [accTop_scale P]
  generalize (_root_.Alias29.Header.Price.U2754P.accTop P0 : ℚ) = A
  ring

theorem billTop_scale (P : _root_.Alias29.U2754.DigestP.Point) (r : Row) :
    (_root_.Alias29.Header.Price.U2754P.billTop P r : ℚ) =
      ((P.K : ℚ) / 4379) * (_root_.Alias29.Header.Price.U2754P.billTop P0 r : ℚ) := by
  unfold _root_.Alias29.Header.Price.U2754P.billTop
  push_cast
  rw [accTop_scale P]
  generalize (_root_.Alias29.Header.Price.U2754P.accTop P0 : ℚ) = A
  push_cast
  ring

theorem eq_cap_all (P : _root_.Alias29.U2754.DigestP.Point) :
    ∀ k : Fin 3, (npos k : ℚ) * Draw2754P.unitCap P k =
      (_root_.Alias29.Header.Price.U2754P.factor0 P * (250/251) / 10^12) *
        _root_.Alias29.Header.Price.mult k := by
  intro k
  rw [unitCap_scale P k, factor0_scale P]
  linear_combination ((P.K : ℚ) / 4379) * (facts0.eq_cap k)

theorem aggregate_all (P : _root_.Alias29.U2754.DigestP.Point) :
    ∀ (r : Row), r ∈ tightTable → ∀ {V : ℚ}, Zm ≤ V → V ≤ Z →
    ∀ (f : Fin 3 → ℕ → ℚ), (∀ k j, 98 < j → f k j ≤ 1) →
    (∀ k j, j ≤ 98 → f k j ≤ _root_.Alias29.Header.Price.raw k j) →
    _root_.Alias29.Header.Price.U2754P.factor0 P *
      (∑ k : Fin 3, _root_.Alias29.Header.Price.mult k *
        Distinct.single (Reweighted.rate V k) (f k) (2^40+r.cap) 0) ≤
      ((P.K : ℚ) / 4379) * 157892 := by
  intro r hr V hl hu g hc h
  have h0 := facts0.aggregate r hr hl hu g hc h
  rw [scale_inst, one_mul] at h0
  rw [factor0_scale P]
  calc _ = ((P.K : ℚ) / 4379) * (_root_.Alias29.Header.Price.U2754P.factor0 P0 *
        (∑ k : Fin 3, _root_.Alias29.Header.Price.mult k *
          Distinct.single (Reweighted.rate V k) (g k) (2^40+r.cap) 0)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h0 (K_pos P).le

theorem rest_all (P : _root_.Alias29.U2754.DigestP.Point) :
    _root_.Alias29.Header.Price.U2754P.factor0 P *
      ((_root_.Alias29.Header.Price.mult 0 + _root_.Alias29.Header.Price.mult 1 +
        _root_.Alias29.Header.Price.mult 2) * _root_.Alias29.Header.Price.rest) ≤
    ((P.K : ℚ) / 4379) * 543 := by
  have h0 := facts0.rest
  rw [scale_inst, one_mul] at h0
  rw [factor0_scale P]
  calc _ = ((P.K : ℚ) / 4379) * (_root_.Alias29.Header.Price.U2754P.factor0 P0 *
      ((_root_.Alias29.Header.Price.mult 0 + _root_.Alias29.Header.Price.mult 1 +
        _root_.Alias29.Header.Price.mult 2) * _root_.Alias29.Header.Price.rest)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h0 (K_pos P).le

theorem charge_all (P : _root_.Alias29.U2754.DigestP.Point) :
    ∀ r : Row, r ∈ tightTable →
    (_root_.Alias29.Header.Price.U2754P.billTop P r : ℚ) <
      ((P.K : ℚ) / 4379) * 157349 * (_root_.Alias29.Header.Price.billBot : ℚ) := by
  intro r hr
  have h0 := facts0.charge r hr
  rw [scale_inst, one_mul] at h0
  rw [billTop_scale P r]
  calc _ < ((P.K : ℚ) / 4379) * (157349 * (_root_.Alias29.Header.Price.billBot : ℚ)) :=
        mul_lt_mul_of_pos_left h0 (K_pos P)
    _ = _ := by ring

/-- The one field of `Facts` that is not a scaling of the reference fact. -/
def ForecastAt (P : _root_.Alias29.U2754.DigestP.Point) : Prop :=
  ∀ (I K : Type) [Fintype I] [Fintype K]
    (w : Row), w ∈ tightTable → ∀ (ν : Law K) (m : K → Mask (Fin 512))
    (t : K → _root_.Alias29.U2754.DigestP.Carry P)
    (μ : Law I) (y : Place → I → ℚ),
    (∀ j, μ.ev (y j) ≤ ν.ev fun k =>
      batch (Draw2754P.conditionalDraw P (m k) (t k)) (Draw2754P.readHeader P (m k) j)
        (2^40+w.cap) (fun _ => 0) default) →
    μ.ev (sumAt y) ≤ ((P.K : ℚ) / 4379) * (157263/10^12)

theorem facts_of_forecast (P : _root_.Alias29.U2754.DigestP.Point) (h : ForecastAt P) :
    Facts P :=
  ⟨eq_cap_all P, h, aggregate_all P, rest_all P, charge_all P⟩

end
end Short2755.Primary.RootGame.Alias29.Draw2754P.HeaderP.All
