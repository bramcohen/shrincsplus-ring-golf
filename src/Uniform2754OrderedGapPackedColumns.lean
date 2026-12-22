import Uniform2754SmallWide
namespace Uniform2754.Small.Packed.Columns
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000

def grid (s m : ℕ) (f : ℕ → ℕ → ℕ) : ℕ[X] :=
  ∑ p ∈ range m, ∑ z ∈ range s, C (f p z) * X^(p*s+z)

def ones (s : ℕ) : ℕ[X] := ∑ i ∈ range s, X^i

def word (B s m : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∑ p ∈ range m, ∑ z ∈ range s, f p z * B^(p*s+z)

theorem eval_grid (B s m : ℕ) (f : ℕ → ℕ → ℕ) :
    (grid s m f).eval B = word B s m f := by
  simp [grid,word,eval_finsetSum]

theorem eval_ones (B s : ℕ) (h : 1 < B) :
    (ones s).eval B = (B^s-1)/(B-1) := by
  simp only [ones,eval_finsetSum,eval_pow,eval_X]
  have e : (∑ i ∈ range s, B^i)*(B-1) = B^s-1 := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [sum_range_succ,add_mul,ih,pow_succ,Nat.mul_sub_left_distrib,mul_one]
      have a : 1 ≤ B^s := Nat.one_le_pow _ _ (by omega)
      have b : B^s ≤ B^s*B := Nat.le_mul_of_pos_right _ (by omega)
      omega
  rw [←e,Nat.mul_div_cancel _ (by omega : 0 < B-1)]

theorem midpoint {s p q z : ℕ} (hz : z < s) (x : ℕ) :
    (∑ i ∈ range s, (C x * X^(q*s+z+i) : ℕ[X]).coeff (p*s+(s-1))) =
      if p=q then x else 0 := by
  by_cases e : p=q
  · subst q
    rw [if_pos rfl,sum_eq_single_of_mem (s-1-z) (mem_range.mpr (by omega))]
    · rw [show p*s+z+(s-1-z)=p*s+(s-1) by omega]
      simp
    intro i hi ne
    have bad : p*s+z+i ≠ p*s+(s-1) := by omega
    simp [Ne.symm bad]
  rw [if_neg e]
  refine sum_eq_zero fun i hi => ?_
  have b := mem_range.mp hi
  have bad : q*s+z+i ≠ p*s+(s-1) := by
    rcases lt_or_gt_of_ne e with l|l
    · have h := Nat.mul_le_mul_right s (show p+1 ≤ q from l)
      rw [Nat.add_mul,one_mul] at h
      omega
    have h := Nat.mul_le_mul_right s (show q+1 ≤ p from l)
    rw [Nat.add_mul,one_mul] at h
    omega
  simp [Ne.symm bad]

theorem column_sum {B s m : ℕ} (f : ℕ → ℕ → ℕ) (hb : 1 < B)
    (fit : (∑ p ∈ range m, ∑ z ∈ range s, f p z)*s < B)
    {p : ℕ} (hp : p < m) :
    limb B (word B s m f * ((B^s-1)/(B-1))) (p*s+(s-1)) =
      ∑ z ∈ range s, f p z := by
  have cap : (grid s m f * ones s).eval 1 < B := by
    simpa only [eval_mul,eval_grid,word,one_pow,mul_one,ones,eval_finsetSum,
      eval_pow,eval_X,sum_const,card_range,smul_eq_mul] using fit
  rw [←eval_grid,←eval_ones _ _ hb,←eval_mul,polynomial_limb _ _ cap]
  simp only [grid,ones,sum_mul]
  simp only [mul_sum,finsetSum_coeff,mul_assoc,←pow_add]
  rw [sum_eq_single_of_mem p (mem_range.mpr hp)]
  · exact sum_congr rfl fun z hz => (midpoint (mem_range.mp hz) _).trans (if_pos rfl)
  intro q _ h
  exact sum_eq_zero fun z hz => (midpoint (mem_range.mp hz) _).trans (if_neg (Ne.symm h))

#print axioms column_sum
end
end Uniform2754.Small.Packed.Columns
