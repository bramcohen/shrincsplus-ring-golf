import Uniform2754CompleteExactMax
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Projected
open Finset
set_option maxHeartbeats 800000

def excess (a : ℕ) : ℚ := 2^a - 1

theorem excess_nn (a : ℕ) : 0 ≤ excess a :=
  sub_nonneg.mpr (one_le_pow₀ (by norm_num))

variable {α : Type} [DecidableEq α]

def marked (S : Finset α) := S.powerset.filter (fun T => 2 ≤ T.card)

/-- In each nonconstant term reinsert the omitted largest excess.
This injects the terms into subsets of size at least two. -/
theorem omitMax (S : Finset α) (level : α → ℕ) (a : α) (ha : a ∈ S)
    (pos : 1 ≤ level a) (top : ∀ i ∈ S, level i ≤ level a) :
    ∏ i ∈ S.erase a, (1 + excess (level i)) ≤
      1 + ∑ T ∈ marked S, reciprocal (T.sup level) * ∏ i ∈ T, excess (level i) := by
  let A := (S.erase a).powerset.erase ∅
  have sub {T : Finset α} (h : T ∈ A) : T ⊆ S.erase a :=
    mem_powerset.mp (mem_erase.mp h).2
  have miss {T : Finset α} (h : T ∈ A) : a ∉ T :=
    fun e => (mem_erase.mp (sub h e)).1 rfl
  have inj : Set.InjOn (fun T : Finset α => insert a T) ↑A := by
    intro T ht U hu eq
    simpa only [erase_insert (miss ht),erase_insert (miss hu)] using
      congrArg (fun V : Finset α => V.erase a) eq
  have incl : A.image (fun T => insert a T) ⊆ marked S := by
    intro U hu
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hu
    have one := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp ht).1)
    exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha ((sub ht).trans (erase_subset _ _))),
      by rw [card_insert_of_notMem (miss ht)]; omega⟩
  rw [prod_one_add, ← sum_erase_add _ _ (show ∅ ∈ (S.erase a).powerset by simp),
    prod_empty, add_comm]
  apply add_le_add_right
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg incl ?_)
  · rw [sum_image inj]
    refine le_of_eq (sum_congr rfl fun T ht => ?_)
    have bound : T.sup level ≤ level a := Finset.sup_le fun i hi =>
      top i (mem_erase.mp (sub ht hi)).2
    rw [sup_insert, sup_eq_left.mpr bound, prod_insert (miss ht)]
    have ne : (2 : ℚ)^(level a) - 1 ≠ 0 :=
      ne_of_gt (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega)))
    unfold reciprocal excess
    field_simp
  · intro T _ _
    apply mul_nonneg _ (prod_nonneg fun i _ => excess_nn _)
    unfold reciprocal
    exact div_nonneg zero_le_one (excess_nn _)

#print axioms omitMax
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Projected
