import RetryBudget

/-! UNTESTED. The 2^25 attempt budget for the retry loop, as a sibling of
`RetryBudget.perRequest` (2^26). `RetryBudget.bound` needs `240000 ≤ n`, and
`2^25 = 131072 * 256` is below that, so the power is split as `2048 * 64 * 256`:
`R^2048 ≤ 1875/1907`, `(1875/1907)^64 ≤ 11/32`, then `(11/32)^256 + D^26 ≤ 1/2^389`.
Nothing in `RetryBudget` is changed. -/

namespace Short2755.Primary.RootGame.RetryBudget
noncomputable section
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 5000

theorem block2048 : R^2048 ≤ 1875/1907 := by
  let x : ℚ := 1/120000
  have h : 1907/1875 ≤ (1+x)^2048 := by
    have b := one_add_mul_le_pow (show -2 ≤ x by decide +kernel) 2048
    apply le_trans _ b
    unfold x
    norm_num
  have p : (R*(1+x))^2048 ≤ 1 :=
    pow_le_one₀ (by norm_num [R,x]) (by norm_num [R,x])
  rw [mul_pow] at p
  have q := mul_le_mul_of_nonneg_left h (pow_nonneg (show 0 ≤ R by decide +kernel) 2048)
  have r : R^2048 * (1907/1875) ≤ 1 := q.trans p
  linarith

theorem block131072 : R^(2048*64) ≤ 11/32 := by
  have h := pow_le_pow_left₀ (pow_nonneg (show 0 ≤ R by decide +kernel) 2048) block2048 64
  rw [pow_mul]
  exact h.trans (by decide +kernel)

theorem bound25 (n : ℕ) (hn : R^n ≤ 11/32) : loss (n*256) 26 ≤ 1/2^389 := by
  have h := pow_le_pow_left₀ (pow_nonneg (show 0 ≤ R by decide +kernel) n) hn 256
  unfold loss
  rw [pow_mul]
  exact (add_le_add h (le_refl (D^26))).trans (by decide +kernel)

theorem perRequest25 : loss (2^25) 26 ≤ 1/2^389 := bound25 (2048*64) block131072
#print axioms perRequest25
end
end Short2755.Primary.RootGame.RetryBudget
