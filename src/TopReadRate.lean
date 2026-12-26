import TopReadPrice
import KeygenSearchPrice

/-! Apply the HT3 root read bound at the keygen rate. The second
estimate doubles the unit read charge to leave a linear allowance
for the child prefixes. It does not price those prefixes itself. -/

namespace Uniform2752.Top.RootRead
open ShrincsGolf Alias29.Contest ShrincsGolfCandidate.Match Finset BigOperators
open Uniform2753.CountScreen.Rates (powUpper pow_le_upper)
set_option autoImplicit false
noncomputable section

abbrev z := blockRate BUDGET_KEYGEN

theorem one_le : 1 ≤ z := blockRate_one _

/-- Largest numerator allowed by the 14,108 test, before exceptions. -/
def target := 27405192113392685956

theorem fits : Alias29.U2752.Keygen.Search.Fits 14108 target :=
  (Alias29.U2752.Keygen.Search.with_seventeen target).mpr (by decide)

theorem key_power (n : ℕ) : (z ^ n) ^ BUDGET_KEYGEN = (2:ℝ)^(16*n) := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, z, blockRate, ← Real.rpow_mul_natCast (by norm_num),
    div_mul_cancel₀ _ (by norm_num [BUDGET_KEYGEN]), pow_mul]
  norm_num

/-- Upper-bound a positive rational factor times z^n by one.
Scaling by two keeps the argument of the power evaluator above one. -/
private theorem factor (n a b : ℕ) (hb : 0 < b) (hn : 16*n ≤ BUDGET_KEYGEN)
    (h : powUpper (2 * (a:ℚ) / b) 19 BUDGET_KEYGEN ≤ 2^(BUDGET_KEYGEN - 16*n)) :
    z^n * (a:ℝ) ≤ b := by
  have hu := (Rat.cast_le (K := ℝ)).mpr
    ((pow_le_upper _ (by positivity) _ _ (by decide : BUDGET_KEYGEN < 2^19)).trans h)
  push_cast at hu
  have pos : 0 < z := lt_of_lt_of_le zero_lt_one one_le
  have aux : 2 * (a:ℝ) / b * z^n ≤ 2 := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : BUDGET_KEYGEN ≠ 0),
      mul_pow, key_power]
    refine (mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ 2^(16*n))).trans_eq ?_
    rw [← pow_add, Nat.sub_add_cancel hn]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at aux
  linarith only [aux]

set_option exponentiation.threshold 500000 in
private theorem checks :
    powUpper (2 * (scale:ℚ) / once) 19 BUDGET_KEYGEN ≤ 2^(BUDGET_KEYGEN - 16*2) ∧
    powUpper (2 * (scale:ℚ) / twice) 19 BUDGET_KEYGEN ≤ 2^(BUDGET_KEYGEN - 16*4) ∧
    powUpper ((19127870410011154154:ℚ) / scale) 19 BUDGET_KEYGEN ≤ 2^(16*1293) ∧
    powUpper (2 * (19841290277693701276:ℚ) / target) 19 BUDGET_KEYGEN ≤
      2^(BUDGET_KEYGEN - 16*11510) := by decide +kernel

theorem z_squared : z^2 ≤ (once:ℝ)/scale :=
  (le_div_iff₀ positive).mpr (factor 2 scale once (by decide) (by decide) checks.1)

theorem per_entry :
    (𝔼 p : Lists, z ^ used p) ≤ z ^ 1293 := by
  have hs := positive
  have hm := moment (one_le_pow₀ one_le) z_squared
  rw [prices.1] at hm
  refine le_trans (ex_le_ex fun p => ?_) (hm.trans ?_)
  · rw [← pow_mul]
    exact pow_le_pow_right₀ one_le (by unfold rounds; omega)
  · have pos : 0 < z := lt_of_lt_of_le zero_lt_one one_le
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : BUDGET_KEYGEN ≠ 0),
      key_power]
    have lt := (Rat.cast_le (K := ℝ)).mpr
      ((pow_le_upper _ (by positivity) _ _ (by decide : BUDGET_KEYGEN < 2^19)).trans checks.2.2.1)
    push_cast at lt
    exact lt

/-- Numeric test for a combined child price up to 11,510 plus one
per requested entry. The caller must prove the child inequality. -/
theorem with_premium :
    (𝔼 p : Lists, z ^ (used p + (11510 + used p))) ≤ (target:ℝ)/scale := by
  have hi : z^4 ≤ (twice:ℝ)/scale :=
    (le_div_iff₀ positive).mpr (factor 4 scale twice (by decide) (by decide) checks.2.1)
  have hm := moment (one_le_pow₀ one_le) hi
  rw [prices.2] at hm
  have le := factor 11510 19841290277693701276 target (by decide) (by decide) checks.2.2.2
  refine le_trans (b := z^11510 * (𝔼 p : Lists, (z^4)^rounds p)) ?_ ?_
  · rw [mul_expect]
    refine ex_le_ex fun p => ?_
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ one_le (by unfold rounds; omega)
  · refine (mul_le_mul_of_nonneg_left hm (pow_nonneg (zero_le_one.trans one_le) _)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right le positive.le

#print axioms key_power
#print axioms z_squared
#print axioms fits
#print axioms per_entry
#print axioms with_premium
end
end Uniform2752.Top.RootRead
