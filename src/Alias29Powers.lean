import Alias29Signing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Rational certificates as real exponential inequalities. The row argument
adapts S2795/BudVNum to a separate denominator for each row. -/
namespace Alias29.Signing
open Alt131
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 100000

noncomputable def rate (B : ℕ) := (2 : ℝ) ^ ((16 : ℝ) / B)
theorem rate_pow (B n : ℕ) : rate B ^ n = (2 : ℝ)^((16 : ℝ)/B*n) := by
  rw [rate,← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]

theorem grid {n d a i m : ℕ} (hd : 0 < d)
    (hexp : 16*n*d ≤ (d*i+a)*BUDGET_SIGN)
    (hpow : 2^a*(10^12)^d ≤ m^d) :
    rate BUDGET_SIGN ^ n ≤ ((m : ℝ)/10^12)*2^i := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hb : (0 : ℝ) < BUDGET_SIGN := by unfold BUDGET_SIGN; norm_num
  have hroot : (2 : ℝ)^a ≤ ((m : ℝ)/10^12)^d := by
    rw [div_pow,le_div_iff₀ (by positivity)]
    exact_mod_cast hpow
  have hfrac : (2 : ℝ)^((a : ℝ)/d) ≤ (m : ℝ)/10^12 := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) hd.ne',
      ← Real.rpow_natCast ((2 : ℝ)^((a : ℝ)/d)) d,← Real.rpow_mul (by norm_num),
      div_mul_cancel₀ _ hd'.ne',Real.rpow_natCast]
    exact hroot
  rw [rate_pow,mul_comm _ ((2 : ℝ)^i)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hfrac (by positivity))
  rw [← Real.rpow_natCast,← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hc : ((16*n*d : ℕ) : ℝ) ≤ (((d*i+a)*BUDGET_SIGN : ℕ) : ℝ) := by exact_mod_cast hexp
  push_cast at hc
  rw [div_mul_eq_mul_div,div_le_iff₀ hb,← mul_le_mul_iff_left₀ hd']
  have e : ((i : ℝ)+(a : ℝ)/d)*BUDGET_SIGN*d = (d*i+a)*BUDGET_SIGN := by field_simp
  rw [e]
  exact hc

theorem row_le (i : ℕ) (hi : i < 16) :
    rate BUDGET_SIGN ^ (rows.getD i 0) ≤ (z i : ℝ) := by
  have hl : i < ws.length := by rw [ws_n.2]; exact hi
  have h := List.all_eq_true.mp ws_ok (ws.getD i (0,0,0,1,0)) (by
    rw [← List.getElem_eq_getD (h := hl)]; exact List.getElem_mem hl)
  obtain ⟨hd,he,hp⟩ := of_decide_eq_true h
  have g := grid hd he hp
  have hn : (ws.getD i (0,0,0,1,0)).1 = rows.getD i 0 := by
    rw [← ws_n.1,← List.getElem_eq_getD (h := hl),
      ← List.getElem_eq_getD (h := by rw [List.length_map];exact hl),List.getElem_map]
  rw [hn] at g
  unfold z
  push_cast
  exact g

theorem rate_le : rate BUDGET_SIGN ≤ (ZR : ℝ) := by
  have hlog : Real.log 2 < 693147181 / 1000000000 := lt_trans Real.log_two_lt_d9 (by norm_num)
  set x : ℝ := (16 : ℝ) / BUDGET_SIGN * Real.log 2 with hx
  set t : ℝ := 16 * 693147181 / (3744996 * 10 ^ 9) with ht
  have hx0 : 0 ≤ x := by positivity
  have hxt : x ≤ t := by
    have h1 : (16 : ℝ) / BUDGET_SIGN * Real.log 2 ≤ (16 : ℝ) / BUDGET_SIGN * (693147181 / 1000000000) :=
      mul_le_mul_of_nonneg_left hlog.le (by positivity)
    refine h1.trans (le_of_eq ?_)
    rw [ht]; unfold BUDGET_SIGN; norm_num
  have hs : x ≤ 1 / 1000 := hxt.trans (by rw [ht]; norm_num)
  have hpow : rate BUDGET_SIGN = Real.exp x := by rw [rate,Real.rpow_def_of_pos (by norm_num),mul_comm]
  rw [hpow]
  have h3 := Real.exp_bound' hx0 (hs.trans (by norm_num)) (n := 3) (by decide)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial,pow_zero,pow_one,
    Nat.cast_one,div_one,zero_add] at h3
  norm_num at h3
  have h4 : Real.exp x ≤ 1 + t + t ^ 2 := by nlinarith [sq_nonneg x]
  have hz : ((1 + 16*693147181/(3744996*10^9) + (16*693147181/(3744996*10^9))^2 : ℚ) : ℝ) ≤
      ((ZR : ℚ) : ℝ) := by exact_mod_cast zr_ok
  push_cast at hz
  exact h4.trans hz

theorem keygen_le : rate 395263 ^ (tree 3+12511+3) < (2 : ℝ)^16 := by
  rw [rate_pow, ← Real.rpow_natCast]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  rw [profile.1]
  norm_num

theorem cutoff_exact : rate BUDGET_SIGN ^ Cycles.cutoff = (2 : ℝ)^404 := by
  rw [rate_pow,← Real.rpow_natCast]
  congr 1
  rw [show Cycles.cutoff = 94561149 by decide,show BUDGET_SIGN = 3744996 by decide]
  norm_num
#print axioms row_le
#print axioms rate_le
end Alias29.Signing
