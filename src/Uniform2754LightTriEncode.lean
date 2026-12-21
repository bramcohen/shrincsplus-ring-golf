import Alias29Radix
import Mathlib.Algebra.BigOperators.Intervals
/-!
UNTESTED (not built by the author).

The triangular arrival layout of the q16 pilot: a sum over `n < 9`, `e ≤ n` of `f n e * R^(80-(9*n+e))` (the pilot's `row`,
reversed digit positions) is the packing `encode R 81` of the lane function `j ↦ f ((80-j)/9) ((80-j)%9)` supported on
`(80-j)%9 ≤ (80-j)/9`.  `flatten9` splits a sum over `range (9*n)` into blocks of nine.  No `sorry`.
-/
namespace Uniform2754.LightTriEncode
open Finset Alias29.Radix

theorem flatten9 (h : Nat → Nat) (n : Nat) :
    ∑ m ∈ range (9 * n), h m = ∑ k ∈ range n, ∑ e ∈ range 9, h (9 * k + e) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 9 * (n + 1) = 9 * n + 9 := by ring
    rw [e, Finset.sum_range_add, ih, Finset.sum_range_succ (fun k => ∑ e ∈ range 9, h (9 * k + e)) n]

theorem tri_encode (R : Nat) (f : Nat → Nat → Nat) :
    ∑ n ∈ range 9, ∑ e ∈ range (n + 1), f n e * R ^ (80 - (9 * n + e)) =
      encode R 81 (fun j => if (80 - j) % 9 ≤ (80 - j) / 9 then f ((80 - j) / 9) ((80 - j) % 9) else 0) := by
  have hrhs : encode R 81 (fun j => if (80 - j) % 9 ≤ (80 - j) / 9 then f ((80 - j) / 9) ((80 - j) % 9) else 0) =
      ∑ m ∈ range 81, (if m % 9 ≤ m / 9 then f (m / 9) (m % 9) else 0) * R ^ (80 - m) := by
    unfold encode
    refine Eq.trans (Finset.sum_range_reflect
      (fun j => (if (80 - j) % 9 ≤ (80 - j) / 9 then f ((80 - j) / 9) ((80 - j) % 9) else 0) * R ^ j) 81).symm ?_
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.mp hm
    have h80 : 80 - (81 - 1 - m) = m := by omega
    have h81 : 81 - 1 - m = 80 - m := by omega
    show (if (80 - (81 - 1 - m)) % 9 ≤ (80 - (81 - 1 - m)) / 9
        then f ((80 - (81 - 1 - m)) / 9) ((80 - (81 - 1 - m)) % 9) else 0) * R ^ (81 - 1 - m) = _
    rw [h80, h81]
  rw [hrhs]
  have e81 : (81 : Nat) = 9 * 9 := by norm_num
  rw [e81, flatten9]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have h2 : ∀ e ∈ range 9, (if (9 * k + e) % 9 ≤ (9 * k + e) / 9 then f ((9 * k + e) / 9) ((9 * k + e) % 9) else 0)
      * R ^ (80 - (9 * k + e)) = if e ≤ k then f k e * R ^ (80 - (9 * k + e)) else 0 := by
    intro e he
    have he' := Finset.mem_range.mp he
    have a1 : (9 * k + e) % 9 = e := by omega
    have a2 : (9 * k + e) / 9 = k := by omega
    rw [a1, a2]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h2]
  symm
  apply Finset.sum_subset_zero_on_sdiff
  · intro e he
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp he; omega)
  · intro e he
    have h3 := Finset.mem_sdiff.mp he
    have h4 : ¬ e < k + 1 := fun h => h3.2 (Finset.mem_range.mpr h)
    rw [if_neg (by omega)]
  · intro e he
    have : e ≤ k := by have := Finset.mem_range.mp he; omega
    rw [if_pos this]

#print axioms flatten9
#print axioms tri_encode
end Uniform2754.LightTriEncode
