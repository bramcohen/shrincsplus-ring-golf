import Uniform2754HeaderPFacts
import Uniform2754DrawPInstance
import Uniform2754Header
import Uniform2754HeaderAllowance
import Uniform2754HeaderForecast
namespace Short2755.Primary.RootGame.Alias29.Draw2754P.HeaderP.Instance
open Short2755 Short2755.Primary.RootGame.CountCert
open Short2755.Primary Short2755.Windows Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.Load Short2755.Primary.RootGame.Distinct
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
open _root_.Alias29.Header.Price
open _root_.Short2755.Primary.RootGame.Alias29.Draw2754P.Instance (P0 K_inst ratio_inst unitCap_inst)
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 100000

theorem scale_inst : ((P0.K : ℚ) / 4379) = 1 := by
  rw [K_inst]; norm_num

theorem accTop_inst :
    _root_.Alias29.Header.Price.U2754P.accTop P0 = _root_.Alias29.Header.Price.U2754.accTop := by
  first
    | rfl
    | (unfold _root_.Alias29.Header.Price.U2754P.accTop _root_.Alias29.Header.Price.U2754.accTop
       rw [K_inst])

theorem accepted_inst :
    _root_.Alias29.Header.Price.U2754P.accepted P0 = _root_.Alias29.Header.Price.U2754.accepted := by
  unfold _root_.Alias29.Header.Price.U2754P.accepted _root_.Alias29.Header.Price.U2754.accepted
  rw [accTop_inst]

theorem factor0_inst :
    _root_.Alias29.Header.Price.U2754P.factor0 P0 = _root_.Alias29.Header.Price.U2754.factor0 := by
  unfold _root_.Alias29.Header.Price.U2754P.factor0 _root_.Alias29.Header.Price.U2754.factor0
  rw [accTop_inst]

theorem billTop_inst (r : Row) :
    _root_.Alias29.Header.Price.U2754P.billTop P0 r = _root_.Alias29.Header.Price.U2754.billTop r := by
  unfold _root_.Alias29.Header.Price.U2754P.billTop _root_.Alias29.Header.Price.U2754.billTop
  rw [accTop_inst]

theorem extra_inst (k : Fin 3) (j : ℕ) :
    Draw2754P.extra P0 k j = Draw2754.extra k j := by
  unfold Draw2754P.extra Draw2754.extra
  rw [unitCap_inst]

theorem header_inst (k : Fin 3) (n : ℕ) :
    Draw2754P.header P0 k n = Draw2754.header k n := by
  funext H
  unfold Draw2754P.header Draw2754.header
  rw [ratio_inst]

set_option maxRecDepth 100000 in
theorem readHeader_inst (m : Mask (Fin 512)) (j : Place) :
    Draw2754P.readHeader P0 m j = Draw2754.readHeader m j := by
  funext c H
  unfold Draw2754P.readHeader Draw2754.readHeader
  by_cases e : j ∈ m.allowed
  · rw [if_pos e, if_pos e]
    exact congrFun (header_inst (Census.tier j) (c j)) (H j)
  · rw [if_neg e, if_neg e]

/-- Attempt: the draw at `P0` is the old draw (the two definitions agree term by term once
`P0.h = 151` and `P0.T = 98791` are unfolded).  This is the one step not discharged by an
existing theorem. -/
theorem conditionalDraw_at_P0 (m : Mask (Fin 512)) (t : _root_.Alias29.U2754.DigestP.Carry P0) :
    Draw2754P.conditionalDraw P0 m t = Draw2754.conditionalDraw m t := by
  first
    | rfl
    | (funext f
       unfold Draw2754P.conditionalDraw Draw2754.conditionalDraw
       rfl)

theorem facts0 : Facts P0 where
  eq_cap := fun k => by
    have h := Draw2754.eq_cap k
    rw [unitCap_inst, factor0_inst]
    exact h
  header_forecast := by
    intro I K _ _ w hw ν m t μ y h
    have h' : ∀ j, μ.ev (y j) ≤ ν.ev fun k =>
        batch (Draw2754.conditionalDraw (m k) (t k)) (Draw2754.readHeader (m k) j)
          (2^40+w.cap) (fun _ => 0) default := by
      intro j
      have hj := h j
      simpa only [conditionalDraw_at_P0, readHeader_inst] using hj
    have := Draw2754.header_forecast w hw ν m t μ y h'
    rw [scale_inst, one_mul]
    exact this
  aggregate := by
    intro r hr V hl hu f hc h
    have := _root_.Alias29.Header.Price.U2754.aggregate r hr hl hu f hc h
    rw [factor0_inst, scale_inst, one_mul]
    exact this
  rest := by
    have h1 : _root_.Alias29.Header.Price.U2754.factor0 *
        ((_root_.Alias29.Header.Price.mult 0 + _root_.Alias29.Header.Price.mult 1 +
          _root_.Alias29.Header.Price.mult 2) * _root_.Alias29.Header.Price.rest) ≤ 543 := by
      decide +kernel
    rw [factor0_inst, scale_inst, one_mul]
    exact h1
  charge := by
    intro r hr
    have h := _root_.Alias29.Header.Price.U2754.charge r hr
    rw [billTop_inst, scale_inst, one_mul]
    calc ((_root_.Alias29.Header.Price.U2754.billTop r : ℕ) : ℚ)
        < ((157349 * _root_.Alias29.Header.Price.billBot : ℕ) : ℚ) := Nat.cast_lt.mpr h
      _ = 157349 * (_root_.Alias29.Header.Price.billBot : ℚ) := by
        simp only [Nat.cast_mul, Nat.cast_ofNat]

end
end Short2755.Primary.RootGame.Alias29.Draw2754P.HeaderP.Instance
