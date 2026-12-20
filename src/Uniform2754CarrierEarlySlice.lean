import Uniform2754CarrierEarly
import Uniform2754CarrierFourthOutput

/-! Split a physical load slice by the number of centers, and read
the unweighted mass of a demand interval from its constant moment. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Early
open Finset Polynomial _root_.Uniform2754.CarrierEarly
noncomputable section
set_option maxHeartbeats 1800000

theorem project (Z : Finset Census) (T : Table) (q : ℕ) (cs : List ℕ)
    (slice : ∀ z ∈ Z, z.load=q)
    (mass : ∀ i ≤ q, (∑ z ∈ Z.filter (fun z => z.centers=i), T z) ≤
      (amount (cs[q]?.getD 0) i : ℚ) / 2^144) :
    (∑ z ∈ Z, T z / (z.centers.factorial : ℚ)) ≤ subtotal cs q := by
  trans ∑ i ∈ range (q+1), (∑ z ∈ Z.filter (fun z => z.centers=i), T z) / (i.factorial : ℚ)
  · simp only [sum_filter,div_eq_mul_inv,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    refine sum_le_sum fun z hz => ?_
    have h := slice z hz
    unfold Census.load at h
    rw [sum_eq_single_of_mem z.centers (mem_range.mpr (by omega)),if_pos rfl]
    · intro i _ ne
      exact if_neg ne.symm
  · exact sum_le_sum fun i hi => div_le_div_of_nonneg_right
      (mass i (Nat.le_of_lt_succ (mem_range.mp hi))) (Nat.cast_nonneg _)

theorem at_zero (P : ℚ[X]) : P.eval 0 = P.coeff 0 := by
  rw [eval_eq_sum_range,sum_range_succ']
  simp only [pow_succ,mul_zero,sum_const_zero,pow_zero,mul_one,zero_add]

theorem output_zero (Z : Finset Census) (T : Table) :
    (Fourth.output Z T).coeff 0 = ∑ p ∈ Z, T p := by
  rw [Fourth.output_coeff]
  refine sum_congr rfl fun p _ => ?_
  rw [← at_zero,Moments.one_eval]
  simp [Moments.one]

theorem moment_zero (T : Table) (i h lo hi : ℕ) :
    TwoPool.tableMoment T i h lo hi 0 0 = ∑ p ∈ Fourth.states i h lo hi, T p := by
  rw [← Fourth.column_states,← at_zero,Fourth.project_eval,← output_zero]
  rfl

#print axioms project
#print axioms moment_zero
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Early
