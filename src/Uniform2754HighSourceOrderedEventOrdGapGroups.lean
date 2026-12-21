import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Retain a correction to a product bound inside one output group.
For a fixed output, X j describes the local inputs summed in group j. -/
namespace Uniform2754.GapTransfer.Groups
noncomputable section
open Finset

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {X : J → Type} [∀ j, Fintype (X j)]

/-- Each input table i pays local prices p across all groups and
one residual r in its chosen group. The latter can be a maximum over
the inputs of the other groups. The transfer t acts separately on
the local inputs, so the sum on the right can be evaluated by group. -/
theorem push (owner : I → J) (f : I → ((j : J) → X j) → ℝ)
    (p : I → (j : J) → X j → ℝ) (r : (i : I) → X (owner i) → ℝ)
    (t : (j : J) → X j → ℝ)
    (hf : ∀ i x, 0 ≤ f i x) (ht : ∀ j x, 0 ≤ t j x)
    (h : ∀ i x, f i x ≤ (∏ j, p i j (x j)) * r i (x (owner i))) :
    (∑ x : (j : J) → X j, (∏ i, f i x) * ∏ j, t j (x j)) ≤
      ∏ j, ∑ y : X j, (∏ i, p i j y *
        (if e : owner i = j then r i (e.symm ▸ y) else 1)) * t j y := by
  rw [Fintype.prod_sum]
  refine sum_le_sum fun x _ => ?_
  rw [prod_mul_distrib, prod_comm]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun j _ => ht j _)
  refine prod_le_prod (fun i _ => hf i x) fun i _ => (h i x).trans ?_
  rw [prod_mul_distrib]
  have hr : (∏ j, if e : owner i = j then r i (e.symm ▸ x j) else 1) =
      r i (x (owner i)) := by
    rw [prod_eq_single (owner i)]
    · simp
    · intro j _ hne
      simp [Ne.symm hne]
    · simp
  rw [hr]

#print axioms push
end
end Uniform2754.GapTransfer.Groups
