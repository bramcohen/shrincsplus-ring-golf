import Uniform2754HighSourceTail
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Finset
noncomputable section
variable {α : Type} [DecidableEq α]

/-- Appending an unused actual label, before replacing the moments by ceilings.
The rate floor may include a common initial-site multiplier. -/
theorem ordered_extension (s : Finset α) (r : α → ℚ) (p : ℚ)
    (hp : 0 ≤ p) (hr : ∀ a, p ≤ r a) (d : ℕ) :
    ((s.card : ℚ) - d) * p * orderedCost s r d ≤ orderedCost s r (d+1) := by
  have nn (t : Finset α) (k : ℕ) : 0 ≤ orderedCost t r k :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
      prod_nonneg fun a _ => hp.trans (hr a))
  induction s using Finset.induction_on generalizing d with
  | empty =>
    have h : (↑(∅ : Finset α).card : ℚ) - d ≤ 0 := by simp
    exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h hp)
      (nn _ _)).trans (nn _ _)
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, markerUpdate s r ha]
    cases d with
    | zero =>
      have z (u : Finset α) : orderedCost u r 0 = 1 := by
        simp [orderedCost, subsetCost]
      have h := ih 0
      rw [z, Nat.cast_zero] at h
      rw [z, z, Nat.cast_zero]
      linarith [hr a]
    | succ d =>
      rw [markerUpdate s r ha d, Nat.cast_succ]
      have lower := mul_le_mul_of_nonneg_right (hr a) (nn s (d+1))
      have earlier := mul_le_mul_of_nonneg_left (ih d)
        (mul_nonneg (show (0 : ℚ) ≤ d+1 by positivity) (hp.trans (hr a)))
      have next := ih (d+1)
      rw [Nat.cast_succ] at next
      linarith only [lower, earlier, next]

/-- Nonnegative summation over stopped histories keeps the same population.
The coefficient is the one used for a fresh secondary name. -/
theorem stopped_extension {ι : Type} (H : Finset ι) (w : ι → ℚ)
    (hw : ∀ i ∈ H, 0 ≤ w i) {q : ℕ} (r : ι → Fin q → ℚ)
    (hr : ∀ i ∈ H, ∀ a, 1/2048 ≤ r i a) (d : ℕ) (hd : d ≤ q) :
    ((q-d : ℕ) : ℚ) / 2048 * (∑ i ∈ H, w i * orderedCost univ (r i) d) ≤
      ∑ i ∈ H, w i * orderedCost univ (r i) (d+1) := by
  rw [Nat.cast_sub hd, mul_sum]
  apply sum_le_sum
  intro i hi
  have h := ordered_extension univ (r i) (1/2048) (by norm_num) (hr i hi) d
  rw [card_univ, Fintype.card_fin] at h
  rw [mul_left_comm, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left h (hw i hi)

#print axioms ordered_extension
#print axioms stopped_extension
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
