import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
/-!
UNTESTED (not built by the author).

Rounding up edge weights one at a time versus once after summing, for the coarse step of the D1 layer recursion
(`LatePrefixFold.emit` takes `ceilDiv (weight * price) 2^shift` per edge).  With `ceilD a d = (a + d - 1) / d`:

* `ceilD_add_le`: `ceilD a d + ceilD b d <= ceilD (a + b) d + 1`;
* `ceilD_sum_le`: the sum of `n` rounded-up terms is at most the rounded-up sum plus `n`;
* `ceilD_mono`: `ceilD` is monotone in the numerator.

So merging `N` edges with the same coefficient into one coarse edge costs at most `N` extra units of the last place,
which the supersolution table can absorb as an additive slack.  No `sorry`.
-/
namespace Uniform2754.CeilSum
open Finset

def ceilD (a d : ℕ) : ℕ := (a + d - 1) / d

theorem ceilD_mono (d : ℕ) {a b : ℕ} (h : a ≤ b) : ceilD a d ≤ ceilD b d := by
  unfold ceilD
  exact Nat.div_le_div_right (by omega)

theorem ceilD_add_le (a b d : ℕ) (hd : 0 < d) : ceilD a d + ceilD b d ≤ ceilD (a + b) d + 1 := by
  unfold ceilD
  have h1 : (a + d - 1) / d * d ≤ a + d - 1 := Nat.div_mul_le_self _ _
  have h2 : (b + d - 1) / d * d ≤ b + d - 1 := Nat.div_mul_le_self _ _
  generalize (a + d - 1) / d = p at *
  generalize (b + d - 1) / d = q at *
  by_cases hpq : p + q = 0
  · omega
  obtain ⟨m, hm⟩ : ∃ m, p + q = m + 1 := ⟨p + q - 1, by omega⟩
  have e : m * d + d = p * d + q * d := by
    rw [← add_mul, hm]
    ring
  have key : m ≤ (a + b + d - 1) / d := by
    rw [Nat.le_div_iff_mul_le hd]
    omega
  omega

theorem ceilD_sum_le {ι : Type} (S : Finset ι) (a : ι → ℕ) (d : ℕ) (hd : 0 < d) :
    ∑ i ∈ S, ceilD (a i) d ≤ ceilD (∑ i ∈ S, a i) d + S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [sum_insert hx, sum_insert hx, card_insert_of_notMem hx]
    have h := ceilD_add_le (a x) (∑ i ∈ S, a i) d hd
    have h2 := ceilD_mono d (a := a x + ∑ i ∈ S, a i) (b := a x + ∑ i ∈ S, a i) le_rfl
    have h3 : ceilD (a x) d + ceilD (∑ i ∈ S, a i) d ≤ ceilD (a x + ∑ i ∈ S, a i) d + 1 := h
    omega

#print axioms ceilD_mono
#print axioms ceilD_add_le
#print axioms ceilD_sum_le

end Uniform2754.CeilSum
