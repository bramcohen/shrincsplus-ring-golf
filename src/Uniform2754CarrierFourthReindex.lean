import Uniform2754CarrierThirdShift

/-! At fixed residual demand, an incoming load determines the direct
reuse count uniquely. The last admissible load includes every departure. -/
namespace Uniform2754.CarrierFourth
open Finset

theorem reindex {R : Type*} [AddCommMonoid R] (H d l n : ℕ)
    (fits : d+l+n ≤ H) (f : ℕ → ℕ → R) :
    (∑ h ∈ range (H+1), ∑ t ∈ range (h+1),
      if l ≤ t ∧ t-l ≤ n ∧ h=d+t then f h t else 0) =
      ∑ u ∈ range (n+1), f (d+(l+u)) (l+u) := by
  trans ∑ h ∈ range (H+1), ∑ u ∈ range (n+1),
    if h=d+(l+u) then f h (l+u) else 0
  · refine sum_congr rfl fun h _ => ?_
    by_cases hit : d+l ≤ h ∧ h ≤ d+l+n
    · rw [sum_eq_single_of_mem (h-d) (mem_range.mpr (by omega)),
        sum_eq_single_of_mem (h-d-l) (mem_range.mpr (by omega))]
      · rw [if_pos (by omega),if_pos (by omega),show l+(h-d-l)=h-d by omega]
      · intro u _ hu
        rw [if_neg (by omega)]
      · intro t _ ht
        rw [if_neg (by omega)]
    · rw [sum_eq_zero,sum_eq_zero]
      · intro u hu
        rw [if_neg (by simp only [mem_range] at hu; omega)]
      · intro t _
        rw [if_neg (by omega)]
  · rw [sum_comm]
    refine sum_congr rfl fun u hu => ?_
    simp only [mem_range] at hu
    rw [sum_eq_single_of_mem (d+(l+u)) (mem_range.mpr (by omega)),if_pos rfl]
    intro h _ ne
    rw [if_neg ne]

#print axioms reindex
end Uniform2754.CarrierFourth
