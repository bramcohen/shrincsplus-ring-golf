import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
/-!
UNTESTED (not built by the author).

Closed forms for the sums that factor out of a product-form supersolution step.  A product table
`V = C * A^s * B^t * X^x * Y^r` is a supersolution when, for a fixed destination (or source), the sums over the
split `s + t = m` and over the binomial multiplicities collapse to closed forms.  In natural numbers, for the
slope pair `B ≤ A = a + b`:

* `geom_split`: `(∑ i ≤ m, A^i * B^(m-i)) * a + B^(m+1) = A^(m+1)` (geometric), so the split sum is at most
  `A^(m+1) / a` and at least `B^m`;
* `binom_split`: `∑ i ≤ m, choose m i * a^i * b^(m-i) = (a+b)^m` (binomial);
* `binom_split_le`: the binomial sum weighted by `A^i * B^(m-i)` is `(a*A + b*B)^m`;
* `ratio_step`: a step sum `∑ t ∈ T, f t` below `ρ * V` with `ρ ≤ 1` is below `V` (the finite family of ratios).

No `sorry`.
-/
namespace Uniform2754.LightFactor
open Finset

theorem geom_split (a b m : ℕ) :
    (∑ i ∈ range (m + 1), (a + b) ^ i * b ^ (m - i)) * a + b ^ (m + 1) = (a + b) ^ (m + 1) := by
  have h := geom_sum₂_mul_add a b (m + 1)
  simpa only [Nat.add_sub_cancel] using h

theorem binom_split (a b m : ℕ) :
    ∑ i ∈ range (m + 1), a ^ i * b ^ (m - i) * (m.choose i) = (a + b) ^ m :=
  (add_pow a b m).symm

theorem binom_split_le (a b A B m : ℕ) :
    ∑ i ∈ range (m + 1), (m.choose i) * (a * A) ^ i * (b * B) ^ (m - i) = (a * A + b * B) ^ m := by
  rw [← binom_split]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem ratio_step {τ : Type} (T : Finset τ) (f : τ → ℕ) (V ρ : ℕ) (hρ : ρ ≤ 1)
    (h : ∑ t ∈ T, f t ≤ ρ * V) : ∑ t ∈ T, f t ≤ V :=
  h.trans (by simpa using Nat.mul_le_mul_right V hρ)

#print axioms geom_split
#print axioms binom_split
#print axioms binom_split_le
#print axioms ratio_step
end Uniform2754.LightFactor
