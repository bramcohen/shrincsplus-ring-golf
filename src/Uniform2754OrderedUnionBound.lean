import Alias29ContactsStrip
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
/-!
UNTESTED (not built by the author).

Piece (20): the union bound for the averages that define `physCost`.  `physCost k n j m` is
`occurrenceCost (completeClass ...) k n = avg (fun a => unitCap * avg (fun r => ind (event a r)))` with
`avg f = (sum f) / card` and `ind P = if P then 1 else 0` (`Alias29ContactsStrip.avg`,
`Contacts.Masks.ind`).  The ordered inequality `cellWeight * physCost <= shapesSum` is a union bound: the
event is contained in the union of the placement events, then each placement event has probability equal to its
fee term.  This module proves the union step for the project's own `avg` and `ind`:

* `ind_le_sum_ind`: `ind P <= sum over s of ind (Q i)` when `P` forces some `Q i`, `i in s`;
* `avg_ind_union`: the same for `avg` over a finite type, `avg (ind (P a)) <= sum_i avg (ind (Q i a))`;
* `avg_ind_union_scaled`: with a nonnegative constant factor in front (the `unitCap` in `occurrenceCost`).

Consumer: the union step of the ordered inequality of `OrderedSoundSkeleton.orderedSound_of_bound`; the
remaining obligation per placement is `avg (ind placementEvent) = fee`, a counting statement.  Nothing else
uses it yet.

No `sorry`.
-/
namespace Uniform2754.OrderedUnion
open Finset
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Contacts
open scoped Classical

theorem ind_nonneg (P : Prop) : 0 ≤ Masks.ind P := by
  unfold Masks.ind; split_ifs <;> norm_num

theorem ind_le_sum_ind {ι : Type} (s : Finset ι) (P : Prop) (Q : ι → Prop)
    (h : P → ∃ i ∈ s, Q i) : Masks.ind P ≤ ∑ i ∈ s, Masks.ind (Q i) := by
  have nn : ∀ i ∈ s, 0 ≤ Masks.ind (Q i) := fun i _ => ind_nonneg (Q i)
  by_cases hP : P
  · obtain ⟨i, hi, hq⟩ := h hP
    have h0 : Masks.ind P = 1 := by unfold Masks.ind; simp [hP]
    have h1 : Masks.ind (Q i) = 1 := by unfold Masks.ind; simp [hq]
    calc Masks.ind P = Masks.ind (Q i) := by rw [h0, h1]
      _ ≤ ∑ i ∈ s, Masks.ind (Q i) :=
        single_le_sum (f := fun i => Masks.ind (Q i)) nn hi
  · have h0 : Masks.ind P = 0 := by unfold Masks.ind; simp [hP]
    rw [h0]
    exact sum_nonneg nn

theorem avg_ind_union {A ι : Type} [Fintype A] (s : Finset ι) (P : A → Prop) (Q : ι → A → Prop)
    (h : ∀ a, P a → ∃ i ∈ s, Q i a) :
    avg (fun a => Masks.ind (P a)) ≤ ∑ i ∈ s, avg (fun a => Masks.ind (Q i a)) := by
  unfold avg
  rw [← Finset.sum_div]
  have hle : ∑ a, Masks.ind (P a) ≤ ∑ i ∈ s, ∑ a, Masks.ind (Q i a) := by
    rw [Finset.sum_comm]
    exact sum_le_sum fun a _ => ind_le_sum_ind s (P a) (fun i => Q i a) (h a)
  have hc : (0 : ℚ) ≤ (Fintype.card A : ℚ) := Nat.cast_nonneg _
  first
    | exact div_le_div_of_nonneg_right hle hc
    | exact (div_le_div_iff_of_pos_right_of_nonneg hc).2 hle
    | gcongr

theorem avg_ind_union_scaled {A ι : Type} [Fintype A] (c : ℚ) (hc : 0 ≤ c) (s : Finset ι)
    (P : A → Prop) (Q : ι → A → Prop) (h : ∀ a, P a → ∃ i ∈ s, Q i a) :
    c * avg (fun a => Masks.ind (P a)) ≤ ∑ i ∈ s, c * avg (fun a => Masks.ind (Q i a)) := by
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (avg_ind_union s P Q h) hc

#print axioms ind_le_sum_ind
#print axioms avg_ind_union
#print axioms avg_ind_union_scaled

end Uniform2754.OrderedUnion
