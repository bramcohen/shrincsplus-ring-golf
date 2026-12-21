import Uniform2754IncompleteD1JumpLeaf

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def jumpWord (B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,k,b,x,n => if k = 0 then 0 else jumpLeaf B k b x n * 2^(28-k)
  | d+1,k,b,x,n =>
    if k = 0 then 0 else
    fastBinomial k (fun i => jumpWord B d i (quietBit (3-(d+1)) k b i)
      (extendCode x n b (k-i)) (nextLen n b (k-i))) * 2^(28-k)

def jumpCoeff : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,k,b,x,n,j => if k = 0 then 0 else k.choose j * jumpRate k b x n j * 2^(28-k)
  | d+1,k,b,x,n,j =>
    if k = 0 then 0 else
    fastBinomial k (fun i => jumpCoeff d i (quietBit (3-(d+1)) k b i)
      (extendCode x n b (k-i)) (nextLen n b (k-i)) j) * 2^(28-k)

theorem jumpWordEq (B d k b x n : ℕ) (hk : k ≤ 28) :
    jumpWord B d k b x n = ∑ j ∈ range 29, jumpCoeff d k b x n j * B^j := by
  induction d generalizing k b x n with
  | zero =>
    by_cases h : k = 0
    · simp [jumpWord,jumpCoeff,h]
    simp only [jumpWord,jumpCoeff,if_neg h,jumpLeafEq,sum_mul]
    refine (sum_congr rfl (fun j _ => mul_right_comm _ (B^j) (2^(28-k)))).trans ?_
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (by have := mt mem_range.mpr hj; omega),zero_mul,zero_mul,zero_mul]
  | succ d ih =>
    by_cases h : k = 0
    · simp [jumpWord,jumpCoeff,h]
    simp only [jumpWord,jumpCoeff,if_neg h,fastBinomialEq,sum_mul]
    conv => rhs; rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [ih _ _ _ _ ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hk),mul_sum,sum_mul]
    apply sum_congr rfl
    intro j _
    simp only [←mul_assoc]
    rw [mul_right_comm]

#print axioms jumpWordEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
