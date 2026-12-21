import Uniform2754LightKronecker
/-!
UNTESTED (not built by the author).

The block dot product read from one packed product.  An arrival vector `a` of `L` digits (the incoming digits at
`9*n+e`, `L = 81`) is multiplied by a packed list of `M` reversed profiles `w` of `L` digits each (profile `m` at
digits `L*m .. L*m+L-1`, the weights stored reversed: weight `j` of profile `m` at `L*m + (L-1-j)`).  The product digit
`L-1+L*m` is the dot product of `a` with profile `m`:

`unpack R (encode R L a * encode R (L*M) w) (L-1+L*m) = ∑ j < L, a j * w (L*m + (L-1-j))`

whenever no convolution entry reaches the base `R` (`LightKronecker`).  The other profiles do not contribute: the
neighbouring blocks only meet digits `j - j'` apart with `|j - j'| < L`.  `conv_dot` is the convolution entry as a
sum over the arrival digits, `dot_digit` the packed statement.  No `sorry`.
-/
namespace Uniform2754.LightPackedDot
open Finset Alias29.Radix Uniform2754.LightKronecker

theorem conv_dot (a b : Nat → Nat) (L n : Nat) (ha : ∀ i, L ≤ i → a i = 0) (hn : L ≤ n + 1) :
    conv a b n = ∑ j ∈ range L, a j * b (n - j) := by
  have h := sum_subset (s₁ := range L) (s₂ := range (n + 1)) (f := fun j => a j * b (n - j))
    (fun j hj => mem_range.mpr (by have := mem_range.mp hj; omega))
    (fun j _ hj => by
      have hL : L ≤ j := by simpa using hj
      simp [ha j hL])
  unfold conv
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact h.symm

theorem dot_digit (R L M : Nat) (hR : 0 < R) (hL : 0 < L) (a w : Nat → Nat)
    (ha : ∀ i, L ≤ i → a i = 0) (hw : ∀ i, L * M ≤ i → w i = 0) (hlt : ∀ n, conv a w n < R)
    (m : Nat) (hm : m < M) :
    unpack R (encode R L a * encode R (L * M) w) (L - 1 + L * m) =
      ∑ j ∈ range L, a j * w (L * m + (L - 1 - j)) := by
  have hmM : L * m ≤ L * M := Nat.mul_le_mul_left L (Nat.le_of_lt hm)
  rw [kronecker_digit R L (L * M) hR a w ha hw hlt (L - 1 + L * m) (by omega),
    conv_dot a w L (L - 1 + L * m) ha (by omega)]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have : L - 1 + L * m - j = L * m + (L - 1 - j) := by omega
  rw [this]

#print axioms conv_dot
#print axioms dot_digit
end Uniform2754.LightPackedDot
