import Uniform2754FinalPCases
import Uniform2754Signing
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval
open Windows RateAudit Finset Census Batch
open CellChoice.Build
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open Final2754
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open _root_.Uniform2754.Calls.DigestP (acceptance)
def Klo : ℕ := 4379
structure InScanH (H : ℕ) (P : _root_.Alias29.U2754.DigestP.Point) : Prop where
 lo : Klo ≤ P.K
 hi : P.K ≤ H
abbrev a0 : ℚ := _root_.Uniform2754.Signing.acceptance
theorem acc_lin_gen (N q K : ℕ) :
  ((N * (q * K) : ℕ) : ℚ) / 2^256 = ((K : ℚ) / 4379) * (((N * (q * 4379) : ℕ) : ℚ) / 2^256) := by
 push_cast
 field_simp
theorem acc_lin (P : _root_.Alias29.U2754.DigestP.Point) :
  acceptance P = ((P.K:ℚ)/4379) * a0 :=
 acc_lin_gen (2^Alt131.RAW * Alt131.base * 255^12) Alt131.Q2 P.K
structure Ends (H : ℕ) : Prop where
 hd : 380688 * (((H:ℚ)/4379) * a0) ≤ 6
 S : Alt131.c + (6+16)*(9*16*(1/2/(a0*2^127))/(2^40+1024)) + 1/2^344 ≤ (99/100/2^127 : ℚ)
 W : Alt131.c + Weak.ratio^94/2^128 + (((H:ℚ)/4379) * a0) * Weak.tail ≤
   (28688/10000 : ℚ)/2^127
theorem a0_pos : 0 < a0 := by decide +kernel
theorem tail_nn : 0 ≤ Weak.tail := by decide +kernel
theorem ends_5713 : Ends 5713 :=
 { hd := by decide +kernel
   S := by decide +kernel
   W := by decide +kernel }
theorem f_lo {H : ℕ} (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScanH H P) :
  1 ≤ (P.K:ℚ)/4379 := by
 have h : Klo ≤ P.K := hK.lo
 have h1 : (Klo:ℚ) ≤ P.K := by exact_mod_cast h
 have h2 : (Klo:ℚ) = 4379 := by norm_num [Klo]
 rw [le_div_iff₀ (by norm_num)]
 linarith
theorem f_hi {H : ℕ} (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScanH H P) :
  (P.K:ℚ)/4379 ≤ (H:ℚ)/4379 := by
 have h : P.K ≤ H := hK.hi
 have h1 : (P.K:ℚ) ≤ H := by exact_mod_cast h
 gcongr
theorem acc_ge {H : ℕ} (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScanH H P) :
  a0 ≤ acceptance P := by
 rw [acc_lin]
 have := f_lo P hK
 nlinarith [a0_pos]
theorem acc_le {H : ℕ} (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScanH H P) :
  acceptance P ≤ ((H:ℚ)/4379) * a0 := by
 rw [acc_lin]
 exact mul_le_mul_of_nonneg_right (f_hi P hK) a0_pos.le
theorem hd_interval {H : ℕ} (E : Ends H) (P : _root_.Alias29.U2754.DigestP.Point)
  (hK : InScanH H P) : (6:ℚ) ≥ 380688 * acceptance P := by
 have := mul_le_mul_of_nonneg_left (acc_le P hK) (by norm_num : (0:ℚ) ≤ 380688)
 linarith [E.hd]
theorem S_interval {H : ℕ} (E : Ends H) (P : _root_.Alias29.U2754.DigestP.Point)
  (hK : InScanH H P) :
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
 linarith [E.S, h2]
theorem W_interval {H : ℕ} (E : Ends H) (P : _root_.Alias29.U2754.DigestP.Point)
  (hK : InScanH H P) :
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
 linarith [E.W, hm]
theorem shortWeak_interval {H : ℕ} (E : Ends H) (P : _root_.Alias29.U2754.DigestP.Point)
  (hK : InScanH H P) : ShortWeak P 6 (28688/10000) :=
 { hd := hd_interval E P hK
   S := S_interval E P hK
   W := W_interval E P hK
   hB := by norm_num }
#print axioms ends_5713
#print axioms acc_lin
#print axioms shortWeak_interval
end
end Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval
