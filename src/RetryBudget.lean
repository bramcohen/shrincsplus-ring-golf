import RootCountLoop

namespace Short2755.Primary.RootGame.RetryBudget
noncomputable section
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 5000

def R : ℚ := 1 - 1/120000
def D : ℚ := 1/32768

-- Failure envelope indexed by attempts left and remaining permitted rejections.
def loss (n k : ℕ) := R^n + D^k

theorem step (n k : ℕ) (a b : ℚ) (ha : 1/120000 ≤ a) (hb : b-a ≤ b*D) :
    (1-b)*loss n (k+1) + (b-a)*loss n k ≤ loss (n+1) (k+1) := by
  have h₁ := mul_le_mul_of_nonneg_right (show 1-a ≤ R by unfold R; linarith)
    (pow_nonneg (show 0 ≤ R by decide +kernel) n)
  have h₂ := mul_le_mul_of_nonneg_right hb (pow_nonneg (show 0 ≤ D by decide +kernel) k)
  unfold loss
  rw [pow_succ,pow_succ]
  linarith only [h₁,h₂]

theorem envelope (f : ℕ → ℕ → ℚ) (a b : ℚ) (ha : 1/120000 ≤ a)
    (hb : b-a ≤ b*D) (le : a ≤ b) (unit : b ≤ 1)
    (start : ∀ k, f 0 k ≤ 1) (stop : ∀ n, f n 0 ≤ 1)
    (recurrence : ∀ n k, f (n+1) (k+1) ≤ (1-b)*f n (k+1) + (b-a)*f n k)
    (n k : ℕ) : f n k ≤ loss n k := by
  induction n generalizing k with
  | zero =>
    apply (start k).trans
    simp only [loss,pow_zero]
    exact le_add_of_nonneg_right (pow_nonneg (by decide +kernel : 0 ≤ D) _)
  | succ n ih =>
    cases k with
    | zero =>
      apply (stop _).trans
      simp only [loss,pow_zero]
      exact le_add_of_nonneg_left (pow_nonneg (by decide +kernel : 0 ≤ R) _)
    | succ k =>
      apply (recurrence n k).trans
      exact (add_le_add (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr unit))
        (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr le))).trans (step n k a b ha hb)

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
#print axioms envelope
end
end Short2755.Primary.RootGame.RetryBudget
