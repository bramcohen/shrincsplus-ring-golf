import Uniform2754ChainScalarProofFinal
namespace Uniform2754.ChainScalarProof
open Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
set_option exponentiation.threshold 10000

def reassemble (k j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => reassemble k j i + coeff k j i * (2^224)^i

theorem complete : ∀ k j : Fin 11, k.val+j.val ≤ 10 →
    reassemble k j 11 = packed k j ∧
    ∀ i : Fin 11, coeff k j i ≤ 2025*25^4 * 32400^k.val * 194400^j.val := by
  decide +kernel

theorem exactKernel : Matches coeff := by
  constructor
  · intro k j h i hi
    exact (complete ⟨k,by omega⟩ ⟨j,by omega⟩ h).2 ⟨i,hi⟩
  intro k j h
  have e (n : ℕ) : ∑ i ∈ range n, coeff k j i * (2^224)^i = reassemble k j n := by
    induction n with
    | zero => simp [reassemble]
    | succ n ih => rw [sum_range_succ,ih,reassemble]
  rw [raw_eq k j h,e]
  exact congrArg Nat.cast (complete ⟨k,by omega⟩ ⟨j,by omega⟩ h).1

theorem unique {G : Kernel} (p : Matches G) (k j i : ℕ) (h : k+j ≤ 10) (hi : i < 11) :
    G k j i = coeff k j i := identify p k j i h hi

theorem measured :
    (∑ k ∈ range 11, x^k / k.factorial * next coeff (next coeff guard) k) +
    (∑ n ∈ range 67, tailTerm (n+11)) < 1/2^25 := bound exactKernel

#print axioms exactKernel
#print axioms measured
end Uniform2754.ChainScalarProof
