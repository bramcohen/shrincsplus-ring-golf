import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Range

/-! Exchange the triangular output sum for the full incoming-count
square. Each fixed path has a single displacement m-e. -/
namespace Uniform2754.CarrierThird
open Finset
variable {R : Type*} [AddCommMonoid R]

theorem shift_line (L M m e : ℕ) (le : M ≤ L) (ok : e ≤ m) (f : ℕ → ℕ → R) :
    (∑ d ∈ range (M+1), ∑ v ∈ range (d+1), if m = v+e then f d (d-v) else 0) =
    ∑ x ∈ range (L+1), if m-e+x ≤ M then f (m-e+x) x else 0 := by
  calc
    _ = ∑ d ∈ range (M+1), ∑ x ∈ range (L+1), if d = m-e+x then f d x else 0 := by
      refine sum_congr rfl fun d hd => ?_
      simp only [mem_range] at hd
      by_cases h : m-e ≤ d
      · rw [sum_eq_single_of_mem (m-e) (mem_range.mpr (by omega)),
          sum_eq_single_of_mem (d-(m-e)) (mem_range.mpr (by omega))]
        · rw [if_pos (by omega),if_pos (by omega)]
        · intro x _ ne
          rw [if_neg (by omega)]
        · intro v _ ne
          rw [if_neg (by omega)]
      · rw [sum_eq_zero,sum_eq_zero]
        · intro x _
          rw [if_neg (by omega)]
        · intro v hv
          rw [if_neg (by simp only [mem_range] at hv; omega)]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      split
      · rename_i h
        rw [sum_eq_single_of_mem (m-e+x) (mem_range.mpr (by omega)),if_pos rfl]
        intro d _ ne
        rw [if_neg ne]
      · refine sum_eq_zero fun d hd => ?_
        rw [if_neg (by simp only [mem_range] at hd; omega)]

theorem shift_square (L D m e : ℕ) (le : D ≤ L) (ok : e ≤ m) (f : ℕ → ℕ → ℕ → R) :
    (∑ j ∈ range (D+1), ∑ d ∈ range (D-j+1), ∑ v ∈ range (d+1),
      if m = v+e then f j d (d-v) else 0) =
    ∑ x ∈ range (L+1), ∑ j ∈ range (L+1),
      if m-e+x+j ≤ D then f j (m-e+x) x else 0 := by
  rw [sum_comm (s:=range (L+1)) (t:=range (L+1))]
  have sub : range (D+1) ⊆ range (L+1) := range_mono (by omega)
  rw [← sum_subset sub (f:=fun j => ∑ x ∈ range (L+1),
    if m-e+x+j ≤ D then f j (m-e+x) x else 0) (by
      intro j _ hj
      simp only [mem_range] at hj
      exact sum_eq_zero fun x _ => if_neg (by omega))]
  refine sum_congr rfl fun j hj => ?_
  rw [shift_line L (D-j) m e (by omega) ok (f j)]
  refine sum_congr rfl fun x _ => ?_
  simp only [mem_range] at hj
  split <;> split <;> first | rfl | omega

#print axioms shift_square
end Uniform2754.CarrierThird
