import RootOfferScan
namespace Short2755.Primary.RootGame.RetryBudget
noncomputable section
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 5000
def R : ℚ := 1 - 1/120000
def D : ℚ := 1/32768
def loss (n k : ℕ) := R^n + D^k
theorem block (n : ℕ) (hn : 240000 ≤ n) : R^n ≤ 1/3 := by
 let x : ℚ := 1/120000
 have h : 3 ≤ (1+x)^n := by
  have b := one_add_mul_le_pow (show -2 ≤ x by decide +kernel) n
  have t : (240000:ℚ) ≤ n := by exact_mod_cast hn
  apply le_trans _ b
  unfold x
  linarith
 have p : (R*(1+x))^n ≤ 1 :=
  pow_le_one₀ (by norm_num [R,x]) (by norm_num [R,x])
 rw [mul_pow] at p
 have q := mul_le_mul_of_nonneg_left h (pow_nonneg (show 0 ≤ R by decide +kernel) n)
 exact (le_div_iff₀ (by norm_num : (0:ℚ) < 3)).mpr (q.trans p)
theorem bound (n : ℕ) (hn : 240000 ≤ n) : loss (n*256) 26 ≤ 1/2^389 := by
 have h := pow_le_pow_left₀ (pow_nonneg (show 0 ≤ R by decide +kernel) n) (block n hn) 256
 unfold loss
 rw [pow_mul]
 exact (add_le_add h (le_refl (D^26))).trans (by decide +kernel)
theorem perRequest : loss (2^26) 26 ≤ 1/2^389 := bound 262144 (by decide)
#print axioms perRequest
end
end Short2755.Primary.RootGame.RetryBudget
