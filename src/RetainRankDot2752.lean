import RetainProductsProof2752
import RetainCached2752

namespace RetainPacked2752.RankDot
open Finset RetainBatch2752
set_option autoImplicit false

def flat (n : ℕ) (T : ℕ → ℕ → ℕ) (j : ℕ) :=
  T (j / (n+1)) (j % (n+1))

def dots (n c : ℕ) (V : Vec) (T : ℕ → ℕ → ℕ) : Vec :=
  let p := Products.corr n (c*(n+1)) V (flat n T)
  fun s => p (s*(n+1))

theorem dots_eq (n c : ℕ) (V : Vec) (T : ℕ → ℕ → ℕ) (s : ℕ) (hs : s ≤ c) :
    dots n c V T s = ∑ e ∈ range (n+1), V e * T s e := by
  simp only [dots]
  rw [Products.corr_eq _ _ _ _ _ (Nat.mul_le_mul_right _ hs)]
  refine sum_congr rfl fun e he => ?_
  have lt := mem_range.mp he
  rw [flat, Nat.add_comm (s*(n+1)) e, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt lt,
    Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt]

theorem exchange (n c : ℕ) (V : Vec) (T : ℕ → ℕ → ℕ) (F : Vec) :
    (∑ s ∈ range (c+1), dots n c V T s * F s) =
    ∑ e ∈ range (n+1), V e * ∑ s ∈ range (c+1), T s e * F s := by
  simp only [mul_sum]
  rw [sum_comm (s := range (n+1))]
  refine sum_congr rfl fun s hs => ?_
  rw [dots_eq _ _ _ _ s (Nat.le_of_lt_succ (mem_range.mp hs)), sum_mul]
  simp only [Nat.mul_assoc]

end RetainPacked2752.RankDot
