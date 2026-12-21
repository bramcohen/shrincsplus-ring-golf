import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Separate a shared ancestor cost across blocks of leaves.
Each active ancestor is charged once, even when several blocks
contain active leaves below it. -/
namespace Uniform2754.GapTransfer.Ancestor
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]

def pay (active : Bool) (x : ℝ) : ℝ := if active then x else 1

/-- The product of the allocated shares must cover the original
cost. A share of one gives a block a free pass at this ancestor. -/
theorem split {e : ℝ} {part : β → ℝ} {active : β → Bool} {used : Bool}
    (hon : ∀ j, active j = true → used = true)
    (h : ∀ j, 0 ≤ part j ∧ part j ≤ 1) (he : e ≤ ∏ j, part j) :
    pay used e ≤ ∏ j, pay (active j) (part j) := by
  cases used with
  | false =>
    have hz : ∀ j, active j = false := by
      intro j
      cases hh : active j with
      | false => rfl
      | true => cases hon j hh
    simp [pay,hz]
  | true =>
    refine he.trans (Finset.prod_le_prod (fun j _ => (h j).1) ?_)
    intro j _
    cases active j
    · exact (h j).2
    · exact le_rfl

/-- Rearrange the separated product so every block can evaluate
its own activity flags independently. -/
theorem by_block {e : α → ℝ} {part : α → β → ℝ}
    {active : α → β → Bool} {used : α → Bool}
    (hon : ∀ i j, active i j = true → used i = true)
    (h : ∀ i j, 0 ≤ part i j ∧ part i j ≤ 1)
    (he : ∀ i, 0 ≤ e i ∧ e i ≤ ∏ j, part i j) :
    (∏ i, pay (used i) (e i)) ≤ ∏ j, ∏ i, pay (active i j) (part i j) := by
  rw [Finset.prod_comm]
  refine Finset.prod_le_prod ?_ (fun i _ => split (hon i) (h i) (he i).2)
  intro i _
  cases used i
  · exact zero_le_one
  · exact (he i).1

#print axioms by_block
end
end Uniform2754.GapTransfer.Ancestor
