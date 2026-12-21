import Uniform2754IncompleteSeedZeta
namespace Uniform2754.IncompleteEndFold
open Finset Polynomial IncompleteWord IncompleteWordZeta
noncomputable section

def pick (L : Law) (S n i : ℕ) : ℚ≥0 :=
  zL L S true ^ i * zL L S false ^ (n-i) * n.choose i

theorem law_expand (L : Law) (S n : ℕ) :
    lawPoly L S ^ n = ∑ i ∈ range (n+1), C (pick L S n i) * X ^ i := by
  rw [lawPoly,add_comm,add_pow]
  apply sum_congr rfl
  intro i _
  simp only [pick,map_mul,map_pow,map_natCast,mul_pow]
  ring

theorem weighted_sum (A B : Law) (fee : ℚ≥0) (S k n : ℕ) (F : ℕ → ℚ) :
    (∑ i ∈ range (n+k+1),
      (((C fee * lawPoly A S ^ k * lawPoly B S ^ n).coeff i : ℚ≥0) : ℚ) * F i) =
    ∑ u ∈ range (k+1), ∑ z ∈ range (n+1),
      (fee : ℚ) * (pick A S k u : ℚ) * (pick B S n z : ℚ) * F (u+z) := by
  rw [law_expand A]
  simp only [mul_sum,sum_mul]
  rw [law_expand B]
  simp only [mul_sum]
  simp only [sum_mul,finsetSum_coeff,NNRat.cast_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  have e : C fee * (C (pick A S k u) * X ^ u) * (C (pick B S n z) * X ^ z) =
      C (fee * pick A S k u * pick B S n z) * X ^ (u+z) := by
    rw [pow_add,map_mul,map_mul]
    ring
  have h : u+z < n+k+1 := by
    simp only [mem_range] at hu hz
    omega
  simp only [e,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero,
    apply_ite ((↑) : ℚ≥0 → ℚ),NNRat.cast_zero,ite_mul,zero_mul,NNRat.cast_mul]
  simp [h]

#print axioms weighted_sum
end
end Uniform2754.IncompleteEndFold
