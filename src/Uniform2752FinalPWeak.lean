import Uniform2754FinalWeak
import Uniform2752FinalPInterval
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
open _root_.Short2755.Primary.RootGame.Alias29.External.Wide

open _root_.Uniform2754.Calls.DigestP (acceptance)

variable {S : ScanSheet}

theorem smallerNew (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan S P) :
    Weak.ratio^94 * (1/2/scaled P) + Weak.tail ≤ 2/scaled P := by
  have hs := scaled_pos P
  have h1 : scaled P ≤ ((S.Khi:ℚ)/S.K0) * S.a0 * 2^127 := by
    unfold scaled
    exact mul_le_mul_of_nonneg_right (acc_le P hK) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right h1 S.tail_nn
  have key : Weak.ratio^94 * (1/2/scaled P) + Weak.tail =
      (Weak.ratio^94/2 + scaled P * Weak.tail) / scaled P := by
    have hne := hs.ne'
    first
      | (field_simp; ring)
      | field_simp
  rw [key, div_le_div_iff₀ hs hs]
  exact mul_le_mul_of_nonneg_right (by linarith only [S.end_smaller, h2]) hs.le

/-- `2/scaled` is largest at the reference acceptance. -/
theorem two_div_le (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan S P) :
    2/scaled P ≤ 2/(S.a0*2^127) := by
  have h0 : 0 < S.a0*2^127 := by have := S.a0_pos; positivity
  have hle := acc_ge P hK
  rw [div_le_div_iff₀ (scaled_pos P) h0]
  unfold scaled
  nlinarith [hle]

theorem early_limit (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan S P)
    (a : SetData) (base : Clean P) (q : ℕ) (low : 1 ≤ q)
    (w : Row) (hw : q > 2^48 → w ∈ tightTable ∧ w.lo ≤ q) :
    earlyCharge a q w ≤ q*(1/10/2^127) := by
  have sm := Final2752P.smallerNew P hK
  have tw := two_div_le P hK
  unfold earlyCharge
  split
  · have cq : (1:ℚ) ≤ q := by exact_mod_cast low
    have bound : (min q (2^40)+8:ℕ) ≤ 9*q := by omega
    have e := (thin a (min q (2^40)+8) Weak.Nmax (by unfold Weak.Nmax;omega) le_rfl).trans
      (mul_le_mul_of_nonneg_left ((tilted P a base le_rfl).trans sm) (by positivity))
    have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le (α:=ℚ) |>.mpr bound) (by norm_num : (0:ℚ) ≤ 17))
      (by have := scaled_pos P; positivity : (0:ℚ) ≤ 2/scaled P)
    have e' := e.trans z
    rw [Nat.cast_mul,Nat.cast_ofNat] at e'
    have f : mean a (min q (2^40)+8) ≤ q * (9 * 17 * (2/scaled P) / Weak.Nmax) := by
      rw [←mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr (by unfold Weak.Nmax; positivity) : (0:ℚ)<Weak.Nmax)]
      linarith only [e']
    have hN : (0:ℚ) < Weak.Nmax := Nat.cast_pos.mpr (by unfold Weak.Nmax; positivity)
    have c : 16 * (9 * 17 * (2/scaled P) / Weak.Nmax) + 1/2^344 ≤ (1/10/2^127:ℚ) := by
      have g : 9 * 17 * (2/scaled P) / Weak.Nmax ≤ 9 * 17 * (2/(S.a0*2^127)) / Weak.Nmax := by
        gcongr
      linarith only [g, S.end_small]
    linarith only [f,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg q),cq]
  · rename_i big
    obtain ⟨h,lo⟩ := hw (by omega)
    have cap := (PrefixMean.numeric w h).1
    have lim := (tilted P a base (show min q (2^40)+w.cap ≤ Weak.Nmax by unfold Weak.Nmax;omega)).trans sm
    have fee : 1/2^367 + 2*(w.cap:ℚ)*(2/scaled P) ≤ (max w.lo (2^48):ℕ)*(1/10/2^127:ℚ) :=
      le_trans (by
        have := mul_le_mul_of_nonneg_left tw (by positivity : (0:ℚ) ≤ 2*(w.cap:ℚ))
        linarith only [this]) (S.end_fee w h)
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left lim (by positivity))).trans
      (fee.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by norm_num)))

#print axioms smallerNew
#print axioms early_limit
end
end Short2755.Primary.RootGame.Alias29.External.Final2752P