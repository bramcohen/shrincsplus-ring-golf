import Uniform2754ChainScalarProofKernel
namespace Uniform2754.ChainScalarProof
open Short2755.Primary.RootGame.Alias29.Reentry.Partial Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000

theorem xp : 0 < x := by decide +kernel

def eg (a : ℚ) (n : ℕ) : ℚ := a^n / n.factorial

theorem merge (a b : ℚ) (n : ℕ) :
    ∑ k ∈ range (n+1), eg a k * eg b (n-k) = eg (a+b) n := by
  unfold eg
  rw [add_pow,Finset.sum_div]
  apply sum_congr rfl
  intro k hk
  have h : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have e : (n.factorial : ℚ) = n.choose k * (k.factorial : ℚ) * (n-k).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial h).symm
  rw [e]
  have cp : (0 : ℚ) < n.choose k := by exact_mod_cast Nat.choose_pos h
  field_simp

theorem guardNN (n : ℕ) : 0 ≤ guard n := by
  rw [guard_eq]
  have := xp
  apply sum_nonneg
  intro a _
  apply mul_nonneg (by positivity)
  apply sum_nonneg
  intro b _
  unfold merged
  positivity

theorem guardLe {m n : ℕ} (h : m ≤ n) : guard m ≤ guard n := by
  rw [guard_eq,guard_eq]
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast Nat.choose_le_choose a h
  have := xp
  apply sum_nonneg
  intro b _
  unfold merged
  positivity

theorem freeFactor (q d : ℕ) (h : q ≤ 77) :
    (q.descFactorial d : ℚ) / 2048^d ≤ x^d := by
  rw [x,div_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  suffices z : q.descFactorial d ≤ 77^d by exact_mod_cast z
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.descFactorial_succ,pow_succ']
    exact Nat.mul_le_mul (by omega) ih

def plain (n k j : ℕ) : ℚ :=
  eg x k * (eg (6*x) j * eg (6*x) (n-k-j)) * guard n

theorem plainTotal (n : ℕ) :
    (∑ k ∈ range (n+1), ∑ j ∈ range (n-k+1), plain n k j) = tailTerm n := by
  unfold plain
  simp_rw [←sum_mul,←mul_sum,merge]
  rw [show x + (6*x+6*x) = 13*x by ring,eg,tailTerm]
  ring

theorem priceTail (p : ℕ → ℕ → ℕ → ℚ)
    (h : ∀ n, 11 ≤ n → n ≤ 77 → ∀ k ≤ n, ∀ j ≤ n-k, p n k j ≤ plain n k j) :
    (∑ i ∈ range 67, ∑ k ∈ range (i+11+1), ∑ j ∈ range (i+11-k+1), p (i+11) k j) ≤ tail := by
  rw [tail,rs_eq]
  apply sum_le_sum
  intro i hi
  have := mem_range.mp hi
  rw [←plainTotal]
  apply sum_le_sum
  intro k hk
  have := mem_range.mp hk
  apply sum_le_sum
  intro j hj
  have := mem_range.mp hj
  exact h _ (by omega) (by omega) _ (by omega) _ (by omega)

#print axioms priceTail
end Uniform2754.ChainScalarProof
