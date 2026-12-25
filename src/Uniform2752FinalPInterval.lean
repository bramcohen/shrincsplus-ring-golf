import Uniform2754FinalPCases
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External.Final2752P
open Short2755.Primary.RootGame.Alias29.External.Final2754P
open Windows RateAudit Finset Census Batch
open CellChoice.Build
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open Final2754
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

open _root_.Uniform2754.Calls.DigestP (acceptance)
open _root_.Short2755.Primary.Grid.Join.Measure

/-- The 2,752 scan sheet.  Every numeral that the 2,754 file pinned (reference point `4379`, scan interval
`4379 .. 5713`, the caps `40000`/`3200`, the pooled total `22451`, the budget `22400`, the header coefficient
`157263/10^12`) is a field; the endpoint inequalities that `decide +kernel` used to evaluate on the
2,754 reference acceptance are fields too.  The ratio denominator is `Alt131.K_MSG` (see `Draw2754P.kmsg` in the clean module
`Uniform2754DrawPScale`). -/
structure ScanSheet where
  K0 : ℕ
  Klo : ℕ
  Khi : ℕ
  a0 : ℚ
  linCap : ℚ
  heavyCap : ℚ
  total : ℚ
  budget : ℚ
  hdr : ℚ
  linCap_nn : 0 ≤ linCap
  heavyCap_nn : 0 ≤ heavyCap
  K0_pos : 0 < K0
  K0_le : K0 ≤ Klo
  ratio_lo : Alt131.K_MSG ≤ Klo
  a0_eq : a0 = ((2^Alt131.RAW * Alt131.base * 255^12 * (Alt131.Q2 * K0) : ℕ) : ℚ) / 2^256
  a0_pos : 0 < a0
  tail_nn : 0 ≤ Weak.tail
  end_hd : 380688 * (((Khi:ℚ)/K0) * a0) ≤ 6
  end_S : Alt131.c + (6+16)*(9*16*(1/2/(a0*2^127))/(2^40+1024)) + 1/2^344 ≤ (99/100/2^127 : ℚ)
  end_W : Alt131.c + Weak.ratio^94/2^128 + (((Khi:ℚ)/K0) * a0) * Weak.tail ≤
    (28688/10000 : ℚ)/2^127
  end_smaller : Weak.ratio^94/2 + (((Khi:ℚ)/K0) * a0 * 2^127) * Weak.tail ≤ 2
  end_small : 16 * (9 * 17 * (2/(a0*2^127)) / Weak.Nmax) + 1/2^344 ≤ (1/10/2^127:ℚ)
  end_fee : ∀ w : Row, w ∈ tightTable →
    1/2^367 + 2*(w.cap:ℚ)*(2/(a0*2^127)) ≤ (max w.lo (2^48):ℕ)*(1/10/2^127:ℚ)
  /-- the historical scale `Measure.scale` (the 2,754 scan reference) is below `a0 * 2^127` -/
  scale_le : _root_.Short2755.Primary.Grid.Join.Measure.scale ≤ a0 * 2^127
  end_meanCap : ∀ (w : Row) (r : ℚ), (w,r) ∈ AllRows.rows →
    (r*linCap/10^6 + 1/10^6)/2^127 + (r*r*heavyCap/10^6/2^127 + Cap.F w) ≤
      (Alt131.acc/2)*(1/2/(((Khi:ℚ)/K0)*a0*2^127))

structure InScan (S : ScanSheet) (P : _root_.Alias29.U2754.DigestP.Point) : Prop where
  lo : S.Klo ≤ P.K
  hi : P.K ≤ S.Khi

variable {S : ScanSheet}

theorem acc_lin_gen (N q K K0 : ℕ) (hK0 : 0 < K0) :
    ((N * (q * K) : ℕ) : ℚ) / 2^256 = ((K : ℚ) / K0) * (((N * (q * K0) : ℕ) : ℚ) / 2^256) := by
  have h : (K0 : ℚ) ≠ 0 := by exact_mod_cast hK0.ne'
  push_cast
  field_simp

theorem acc_lin (hK0 : 0 < S.K0) (P : _root_.Alias29.U2754.DigestP.Point) :
    acceptance P = ((P.K:ℚ)/S.K0) * S.a0 := by
  rw [S.a0_eq]
  exact acc_lin_gen (2^Alt131.RAW * Alt131.base * 255^12) Alt131.Q2 P.K S.K0 hK0

theorem f_lo (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan S P) :
    1 ≤ (P.K:ℚ)/S.K0 := by
  have h1 : (S.K0:ℚ) ≤ P.K := by exact_mod_cast S.K0_le.trans hK.lo
  have h0 : (0:ℚ) < S.K0 := by exact_mod_cast S.K0_pos
  rw [le_div_iff₀ h0]
  linarith

theorem f_hi (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan S P) :
    (P.K:ℚ)/S.K0 ≤ (S.Khi:ℚ)/S.K0 := by
  have h1 : (P.K:ℚ) ≤ S.Khi := by exact_mod_cast hK.hi
  have h0 : (0:ℚ) < S.K0 := by exact_mod_cast S.K0_pos
  gcongr

theorem acc_ge (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan S P) : S.a0 ≤ acceptance P := by
  rw [acc_lin S.K0_pos]
  have := f_lo P hK
  nlinarith [S.a0_pos]

theorem acc_le (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan S P) :
    acceptance P ≤ ((S.Khi:ℚ)/S.K0) * S.a0 := by
  rw [acc_lin S.K0_pos]
  exact mul_le_mul_of_nonneg_right (f_hi P hK) S.a0_pos.le

theorem hd_interval (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan S P) :
    (6:ℚ) ≥ 380688 * acceptance P := by
  have := mul_le_mul_of_nonneg_left (acc_le P hK) (by norm_num : (0:ℚ) ≤ 380688)
  linarith [S.end_hd]

theorem S_interval (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan S P) :
    Alt131.c + ((6:ℚ)+16)*(9*16*(1/2/scaled P)/(2^40+1024)) + 1/2^344 ≤ (99/100/2^127 : ℚ) := by
  have ha := S.a0_pos
  have hle := acc_ge P hK
  have hs : 1/2/scaled P ≤ 1/2/(S.a0*2^127) := by
    have h0 : 0 < S.a0*2^127 := by positivity
    rw [div_le_div_iff₀ (scaled_pos P) h0]
    unfold scaled
    nlinarith [hle]
  have h2 : 9*16*(1/2/scaled P)/(2^40+1024) ≤ 9*16*(1/2/(S.a0*2^127))/(2^40+1024) := by
    gcongr
  linarith [S.end_S, h2]

theorem W_interval (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan S P) :
    Alt131.c + acceptance P * (Weak.ratio^94 * (1/2/scaled P) + Weak.tail) ≤
      (28688/10000 : ℚ)/2^127 := by
  have hp := acc_pos P
  have key : acceptance P * (Weak.ratio^94 * (1/2/scaled P)) = Weak.ratio^94/2^128 := by
    unfold scaled
    first
      | (field_simp; ring)
      | field_simp
  have hm := mul_le_mul_of_nonneg_right (acc_le P hK) S.tail_nn
  rw [mul_add, key]
  linarith [S.end_W, hm]

theorem shortWeak_interval (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan S P) :
    ShortWeak P 6 (28688/10000) :=
  { hd := hd_interval P hK
    S := S_interval P hK
    W := W_interval P hK
    hB := by norm_num }

end
end Short2755.Primary.RootGame.Alias29.External.Final2752P