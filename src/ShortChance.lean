import RetryBudget

/-! UNTESTED. The attempt-failure envelope for the 2^25 retry loop with the short-service
constants: `(1 - 1/121000)^n + (1/65536)^(26-j)`. At `n = 2^25`, `j = 0` it is at most `1/2^395`.
The power is split as `2^25 = 1024 * 128 * 256`: Bernoulli gives `(1-1/121000)^1024 ≤ 15125/15253`,
then `(15125/15253)^128 ≤ 175/512`, then `(175/512)^256 ≤ 1/2^396`, and `(1/65536)^26 = 1/2^416`.
Nothing existing is changed. -/

namespace Short2755.Primary.RootGame.RetryBudget
noncomputable section
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 5000

def shortChance (n j : ℕ) : ℝ := (1 - 1/121000 : ℝ)^n + (1/65536 : ℝ)^(26-j)

theorem shortBlock1024 : (1 - 1/121000 : ℝ)^1024 ≤ 15125/15253 := by
  have h : (15253/15125 : ℝ) ≤ (1 + 1/121000)^1024 := by
    have b := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1/121000 by norm_num) 1024
    refine le_trans ?_ b
    norm_num
  have p : ((1 - 1/121000 : ℝ) * (1 + 1/121000))^1024 ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  rw [mul_pow] at p
  have q := mul_le_mul_of_nonneg_left h (pow_nonneg (show (0 : ℝ) ≤ 1 - 1/121000 by norm_num) 1024)
  have r : (1 - 1/121000 : ℝ)^1024 * (15253/15125) ≤ 1 := q.trans p
  generalize (1 - 1/121000 : ℝ)^1024 = a at r ⊢
  linarith

theorem shortBlock131072 : ((1 - 1/121000 : ℝ)^1024)^128 ≤ 175/512 := by
  have h := pow_le_pow_left₀ (pow_nonneg (show (0 : ℝ) ≤ 1 - 1/121000 by norm_num) 1024)
    shortBlock1024 128
  exact h.trans (by norm_num)

theorem shortChance_25 : shortChance (2^25) 0 ≤ 1/2^395 := by
  have e : (2^25 : ℕ) = 1024 * 128 * 256 := by norm_num
  have h := pow_le_pow_left₀
    (pow_nonneg (pow_nonneg (show (0 : ℝ) ≤ 1 - 1/121000 by norm_num) 1024) 128)
    shortBlock131072 256
  have c : ((175/512 : ℝ))^256 ≤ 1/2^396 := by norm_num
  unfold shortChance
  rw [e, pow_mul, pow_mul]
  exact (add_le_add (h.trans c) le_rfl).trans (by norm_num)
#print axioms shortChance_25
end
end Short2755.Primary.RootGame.RetryBudget
