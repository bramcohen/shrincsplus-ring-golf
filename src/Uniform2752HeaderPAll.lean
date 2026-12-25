import Uniform2752HeaderPInstance
import Uniform2752HeaderPFacts
import Uniform2752DrawPInstance
import Uniform2754DrawPPrice
set_option autoImplicit false

/-! UNTESTED port of `Uniform2754HeaderPAll`: `Facts P0 P c` for every point from the reference facts, by scaling with
`rel P0 P = P.K / P0.K` (2,754: `P.K / 4379`).  The bounds 157892/543/157349/157263/10^12 are `c.agg/c.rest/c.charge/c.forecast`
of the reference.  `factor0`, `billTop` are the 2,754 header definitions (`P`-parametric; their linearity in `P.K` is what
`accTop_scale` uses, with the numeral 2826625351680 ... of `accTop` generalised away). -/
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

theorem accTop_scale (P : _root_.Alias29.U2754.DigestP.Point) :
    (_root_.Alias29.Header.Price.U2754P.accTop P : ℚ) =
      rel R.P0 P * (_root_.Alias29.Header.Price.U2754P.accTop R.P0 : ℚ) := by
  have h : (R.P0.K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Instance2752.K_pos R.P0).ne'
  unfold rel _root_.Alias29.Header.Price.U2754P.accTop
  push_cast
  field_simp

theorem factor0_scale (P : _root_.Alias29.U2754.DigestP.Point) :
    _root_.Alias29.Header.Price.U2754P.factor0 P =
      rel R.P0 P * _root_.Alias29.Header.Price.U2754P.factor0 R.P0 := by
  unfold _root_.Alias29.Header.Price.U2754P.factor0
  rw [accTop_scale R P]
  generalize (_root_.Alias29.Header.Price.U2754P.accTop R.P0 : ℚ) = A
  ring

theorem billTop_scale (P : _root_.Alias29.U2754.DigestP.Point) (r : Row) :
    (_root_.Alias29.Header.Price.U2754P.billTop P r : ℚ) =
      rel R.P0 P * (_root_.Alias29.Header.Price.U2754P.billTop R.P0 r : ℚ) := by
  unfold _root_.Alias29.Header.Price.U2754P.billTop
  push_cast
  rw [accTop_scale R P]
  generalize (_root_.Alias29.Header.Price.U2754P.accTop R.P0 : ℚ) = A
  push_cast
  ring

theorem eq_cap_all (P : _root_.Alias29.U2754.DigestP.Point) :
    ∀ k : Fin 3, (npos k : ℚ) * Draw2754P.unitCap P k =
      (_root_.Alias29.Header.Price.U2754P.factor0 P * (250/251) / 10^12) *
        _root_.Alias29.Header.Price.mult k := by
  intro k
  rw [unitCap_scale R.P0 P k, factor0_scale R P]
  linear_combination (rel R.P0 P) * (R.facts0.eq_cap k)

theorem aggregate_all (P : _root_.Alias29.U2754.DigestP.Point) :
    ∀ (r : Row), r ∈ tightTable → ∀ {V : ℚ}, Zm ≤ V → V ≤ Z →
    ∀ (f : Fin 3 → ℕ → ℚ), (∀ k j, 98 < j → f k j ≤ 1) →
    (∀ k j, j ≤ 98 → f k j ≤ _root_.Alias29.Header.Price.raw k j) →
    _root_.Alias29.Header.Price.U2754P.factor0 P *
      (∑ k : Fin 3, _root_.Alias29.Header.Price.mult k *
        Distinct.single (Reweighted.rate V k) (f k) (2^40+r.cap) 0) ≤
      rel R.P0 P * R.c.agg := by
  intro r hr V hl hu g hc h
  have h0 := R.facts0.aggregate r hr hl hu g hc h
  rw [Instance2752.rel_self] at h0
  rw [factor0_scale R P]
  calc _ = rel R.P0 P * (_root_.Alias29.Header.Price.U2754P.factor0 R.P0 *
          (∑ k : Fin 3, _root_.Alias29.Header.Price.mult k *
            Distinct.single (Reweighted.rate V k) (g k) (2^40+r.cap) 0)) := by ring
    _ ≤ rel R.P0 P * (1 * R.c.agg) := mul_le_mul_of_nonneg_left h0 (rel_pos R.P0 P).le
    _ = _ := by ring

theorem rest_all (P : _root_.Alias29.U2754.DigestP.Point) :
    _root_.Alias29.Header.Price.U2754P.factor0 P *
      ((_root_.Alias29.Header.Price.mult 0 + _root_.Alias29.Header.Price.mult 1 +
        _root_.Alias29.Header.Price.mult 2) * _root_.Alias29.Header.Price.rest) ≤
    rel R.P0 P * R.c.rest := by
  have h0 := R.facts0.rest
  rw [Instance2752.rel_self] at h0
  rw [factor0_scale R P]
  calc _ = rel R.P0 P * (_root_.Alias29.Header.Price.U2754P.factor0 R.P0 *
      ((_root_.Alias29.Header.Price.mult 0 + _root_.Alias29.Header.Price.mult 1 +
        _root_.Alias29.Header.Price.mult 2) * _root_.Alias29.Header.Price.rest)) := by ring
    _ ≤ rel R.P0 P * (1 * R.c.rest) := mul_le_mul_of_nonneg_left h0 (rel_pos R.P0 P).le
    _ = _ := by ring

theorem charge_all (P : _root_.Alias29.U2754.DigestP.Point) :
    ∀ r : Row, r ∈ tightTable →
    (_root_.Alias29.Header.Price.U2754P.billTop P r : ℚ) <
      rel R.P0 P * R.c.charge * (_root_.Alias29.Header.Price.billBot : ℚ) := by
  intro r hr
  have h0 := R.facts0.charge r hr
  rw [Instance2752.rel_self] at h0
  rw [billTop_scale R P r]
  calc _ < rel R.P0 P * (1 * R.c.charge * (_root_.Alias29.Header.Price.billBot : ℚ)) :=
        mul_lt_mul_of_pos_left h0 (rel_pos R.P0 P)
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
    μ.ev (sumAt y) ≤ rel R.P0 P * R.c.forecast

theorem facts_of_forecast (P : _root_.Alias29.U2754.DigestP.Point) (h : ForecastAt R P) :
    Facts R.P0 P R.c :=
  ⟨eq_cap_all R P, h, aggregate_all R P, rest_all R P, charge_all R P⟩

#print axioms facts_of_forecast
end
end Short2755.Primary.RootGame.Alias29.Draw2754P.HeaderP2752.All
