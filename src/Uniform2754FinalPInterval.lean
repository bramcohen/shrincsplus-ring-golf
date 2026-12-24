import Uniform2754FinalPCases
import Uniform2754Signing
namespace Short2755.Primary.RootGame.Alias29.External.Final2754P
open Windows RateAudit Finset Census Batch
open CellChoice.Build
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open Final2754
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

open _root_.Uniform2754.Calls.DigestP (acceptance)

/-- The interval of scan points handled uniformly. -/
def Klo : ℕ := 4379
def Khi : ℕ := 5713

structure InScan (P : _root_.Alias29.U2754.DigestP.Point) : Prop where
  lo : Klo ≤ P.K
  hi : P.K ≤ Khi

/-- The reference acceptance (the point with `K = 4379`). -/
abbrev a0 : ℚ := _root_.Uniform2754.Signing.acceptance

theorem acc_lin_gen (N q K : ℕ) :
    ((N * (q * K) : ℕ) : ℚ) / 2^256 = ((K : ℚ) / 4379) * (((N * (q * 4379) : ℕ) : ℚ) / 2^256) := by
  push_cast
  field_simp

theorem acc_lin (P : _root_.Alias29.U2754.DigestP.Point) :
    acceptance P = ((P.K:ℚ)/4379) * a0 :=
  acc_lin_gen (2^Alt131.RAW * Alt131.base * 255^12) Alt131.Q2 P.K

theorem f_lo (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan P) :
    1 ≤ (P.K:ℚ)/4379 := by
  have h : Klo ≤ P.K := hK.lo
  have h1 : (Klo:ℚ) ≤ P.K := by exact_mod_cast h
  have h2 : (Klo:ℚ) = 4379 := by norm_num [Klo]
  rw [le_div_iff₀ (by norm_num)]
  linarith

theorem f_hi (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan P) :
    (P.K:ℚ)/4379 ≤ (Khi:ℚ)/4379 := by
  have h : P.K ≤ Khi := hK.hi
  have h1 : (P.K:ℚ) ≤ Khi := by exact_mod_cast h
  gcongr

theorem a0_pos : 0 < a0 := by decide +kernel

theorem acc_ge (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan P) : a0 ≤ acceptance P := by
  rw [acc_lin]
  have := f_lo P hK
  nlinarith [a0_pos]

theorem acc_le (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan P) :
    acceptance P ≤ ((Khi:ℚ)/4379) * a0 := by
  rw [acc_lin]
  exact mul_le_mul_of_nonneg_right (f_hi P hK) a0_pos.le

/-- Endpoint checks, about the reference acceptance only. -/
theorem end_hd : 380688 * (((Khi:ℚ)/4379) * a0) ≤ 6 := by decide +kernel

theorem end_S : Alt131.c + (6+16)*(9*16*(1/2/(a0*2^127))/(2^40+1024)) + 1/2^344 ≤
    (99/100/2^127 : ℚ) := by decide +kernel

theorem tail_nn : 0 ≤ Weak.tail := by decide +kernel

theorem end_W : Alt131.c + Weak.ratio^94/2^128 + (((Khi:ℚ)/4379) * a0) * Weak.tail ≤
    (28688/10000 : ℚ)/2^127 := by decide +kernel

theorem hd_interval (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan P) :
    (6:ℚ) ≥ 380688 * acceptance P := by
  have := mul_le_mul_of_nonneg_left (acc_le P hK) (by norm_num : (0:ℚ) ≤ 380688)
  linarith [end_hd]

theorem S_interval (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan P) :
    Alt131.c + ((6:ℚ)+16)*(9*16*(1/2/scaled P)/(2^40+1024)) + 1/2^344 ≤ (99/100/2^127 : ℚ) := by
  have ha := a0_pos
  have hle := acc_ge P hK
  have hs : 1/2/scaled P ≤ 1/2/(a0*2^127) := by
    have h0 : 0 < a0*2^127 := by positivity
    rw [div_le_div_iff₀ (scaled_pos P) h0]
    unfold scaled
    nlinarith [hle]
  have h2 : 9*16*(1/2/scaled P)/(2^40+1024) ≤ 9*16*(1/2/(a0*2^127))/(2^40+1024) := by
    gcongr
  linarith [end_S, h2]

theorem W_interval (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan P) :
    Alt131.c + acceptance P * (Weak.ratio^94 * (1/2/scaled P) + Weak.tail) ≤
      (28688/10000 : ℚ)/2^127 := by
  have hp := acc_pos P
  have key : acceptance P * (Weak.ratio^94 * (1/2/scaled P)) = Weak.ratio^94/2^128 := by
    unfold scaled
    first
      | (field_simp; ring)
      | field_simp
  have hm := mul_le_mul_of_nonneg_right (acc_le P hK) tail_nn
  rw [mul_add, key]
  linarith [end_W, hm]

theorem shortWeak_interval (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan P) :
    ShortWeak P 6 (28688/10000) :=
  { hd := hd_interval P hK
    S := S_interval P hK
    W := W_interval P hK
    hB := by norm_num }

end
end Short2755.Primary.RootGame.Alias29.External.Final2754P
