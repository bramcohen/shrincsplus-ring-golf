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
  obtain ⟨p, hp⟩ : ∃ p, p = (a + d - 1) / d := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (b + d - 1) / d := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (a + b + d - 1) / d := ⟨_, rfl⟩
  rw [← hp] at h1 ⊢
  rw [← hq] at h2 ⊢
  rw [← hr]
  rcases Nat.eq_zero_or_pos (p + q) with h0 | hpos
  · rw [h0]
    exact Nat.zero_le _
  · obtain ⟨m, hm⟩ : ∃ m, p + q = m + 1 := ⟨p + q - 1, by omega⟩
    have e1 : (m + 1) * d = m * d + d := Nat.succ_mul m d
    have e2 : (m + 1) * d = p * d + q * d := by rw [← hm, Nat.add_mul]
    have key : m * d ≤ a + b + d - 1 := by
      generalize (m + 1) * d = T at e1 e2
      generalize m * d = Mm at e1 ⊢
      generalize p * d = P at h1 e2
      generalize q * d = Q at h2 e2
      omega
    have hdiv : m ≤ r := by
      rw [hr]
      exact (Nat.le_div_iff_mul_le hd).mpr key
    rw [hm]
    exact Nat.add_le_add_right hdiv 1

theorem ceilD_sum_le {ι : Type} (S : Finset ι) (a : ι → ℕ) (d : ℕ) (hd : 0 < d) :
    ∑ i ∈ S, ceilD (a i) d ≤ ceilD (∑ i ∈ S, a i) d + S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [sum_insert hx, sum_insert hx, card_insert_of_notMem hx]
    have h := ceilD_add_le (a x) (∑ i ∈ S, a i) d hd
    omega

#print axioms ceilD_mono
#print axioms ceilD_add_le
#print axioms ceilD_sum_le

end Uniform2754.CeilSum
