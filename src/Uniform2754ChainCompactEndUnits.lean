import Uniform2754ChainCompactEndContract
import Uniform2754ChainCompactEndBridge
import Uniform2754ChainCompactMixUnits
namespace Uniform2754.ChainCompact.End
open Uniform2754.Small Short2755.Primary.RootGame.Alias29.Reentry
open ChainBins.Group
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option exponentiation.threshold 100000

def D (m : ℕ) : ℕ := S * ChainActive.denom 5 2 m

theorem D_eq (m : ℕ) : D m = Mix.divisor m := by
  have r : Short2755.Primary.RootGame.Alias29.Paths.radix 5 = 1445 := by decide
  unfold D Mix.divisor Mix.denBase ChainActive.denom S
  rw [r,pow_add,pow_add,mul_pow 32768 1445]
  ring

theorem den_eq (m : ℕ) (hm : m ≤ 6) :
    A*S = F * (Mix.rowScale m * (4*100^17*D m)) := by
  rw [D_eq,←Mix.denominator_eq _ hm]
  exact Nat.mul_assoc _ _ _

theorem blend_div (m w : ℕ) (a b c : ℚ) :
    blend m w a b / c = blend m w (a/c) (b/c) := by
  unfold blend
  split
  · rfl
  · ring

theorem normalized_line (m w a b : ℕ) (hm : m ≤ 6) :
    ((Mix.rowScale m * 100^17 * line (6-m) w a b : ℕ) : ℚ) / (A*S:ℕ) =
    blend (6-m) w ((a:ℚ)/(4*D m)) ((b:ℚ)/(4*D m)) := by
  have z : (Mix.rowScale m:ℚ) ≠ 0 := by unfold Mix.rowScale; positivity
  have f : (F:ℚ) ≠ 0 := by unfold F; norm_num
  rw [den_eq m hm,←blend_div]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,line_eq _ _ _ _ (by omega : 6-m ≤ 9)]
  field_simp

def endpointAsk (p : Data) (i l t : ℕ) (high : Bool) :=
  (direct p (ev i) t l high : ℚ) / (4 * D (t+l)) / hFee (spikeH l)^l

def endpointW (p : Data) (i : ℕ) (high : Bool) :=
  (synthetic p (ev i) high : ℚ) / (4 * D 1)

theorem details (p : Data) (i l t : ℕ) (hm : t+l ≤ 4) :
    offers p i t l false =
    blend (6-(t+l)) (2-l) (endpointAsk p i l t false) (endpointAsk p i l t true) := by
  unfold endpointAsk
  rw [←blend_div,←normalized_line _ _ _ _ (by omega)]
  simp only [offers,asks,Mix.unitPrice,charges,not_lt.mpr hm,Bool.false_eq_true,if_false]

theorem older (p : Data) (i : ℕ) :
    offers p i 1 0 true = blend 5 2 (endpointW p i false) (endpointW p i true) :=
  normalized_line 1 2 _ _ (by decide)

theorem plain (p : Data) (i l t : ℕ) (high : Bool) (h : l ≠ 1) :
    endpointAsk p i l t high = (ev i (entries p t l 0 high) : ℚ) / D (t+l) := by
  simp only [endpointAsk,direct,h,if_false,hFee,spikeH,decide_eq_true_eq,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem fresh (p : Data) (i t : ℕ) (high : Bool) :
    endpointAsk p i 1 t high =
      (Mix.spike (ev i (entries p t 1 1 high)) (ev i (entries p t 1 2 high))
        (ev i (entries p t 1 5 high)) (ev i (entries p t 1 6 high)) : ℚ) / (4*D (t+1)) := by
  simp [endpointAsk,direct,hFee,spikeH]

theorem tagged (p : Data) (i : ℕ) (high : Bool) :
    endpointW p i high = (ev i (entries p 1 0 1 high) : ℚ) / D 1 := by
  simp only [endpointW,synthetic,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

#print axioms details
#print axioms older
#print axioms plain
#print axioms fresh
#print axioms tagged
end Uniform2754.ChainCompact.End
