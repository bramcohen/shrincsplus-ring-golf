import Uniform2754ChainScalarProofRank
import Uniform2754ChainScalarProofDigits
namespace Uniform2754.ChainScalarProof
open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 22000

def restrictMass (t m : ℕ) :=
   ∑ s ∈ range 315, if mask t s &&& m = m then mass s else 0

theorem mass_sum (n : ℕ) : ∑ i ∈ range n, mass i = n*2025/315 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,mass,Nat.add_sub_of_le (by omega)]

theorem restrict_le (t m : ℕ) : restrictMass t m ≤ 2025 := by
  have h : restrictMass t m ≤ ∑ s ∈ range 315,mass s := by
    apply sum_le_sum
    intro s _
    split <;> simp
  rw [mass_sum] at h
  exact h

theorem zeta_eq (m n : ℕ) :
    zeta m n = ∑ i ∈ range n,if m &&& i = i then 4096^i else 0 := by
  induction n with
  | zero => simp [zeta]
  | succ n ih =>
    rw [zeta,ih,sum_range_succ,pow_mul]
    rfl

theorem mask_moments (t : ℕ) (ht : t < 315) :
    moments t = ∑ m ∈ range 16, restrictMass t m * 4096^m := by
  rw [←moments_eq t ht]
  simp_rw [zeta_eq,mul_sum,restrictMass,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp only [mul_ite,ite_mul,mul_zero,zero_mul]

theorem rank_mask (t m : ℕ) (ht : t < 315) (hm : m < 16) :
    (moments t >>> (12*m)) % 4096 = restrictMass t m := by
  rw [mask_moments _ ht,Nat.shiftRight_eq_div_pow,pow_mul]
  exact extract (B:=4096) (by decide) _ _ (fun i _ => lt_of_le_of_lt (restrict_le _ _) (by decide)) m hm

#print axioms rank_mask
end Uniform2754.ChainScalarProof
