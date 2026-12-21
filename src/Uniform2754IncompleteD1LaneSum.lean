import Uniform2754IncompleteD1Lane
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Uniform2754.SideEval.Wide
open Finset

theorem weightedLaneSum {α : Type} (s : Finset α) (a x : α → ℕ) (w : ℕ)
    (room : ∀ i, ∑ j ∈ s, a j * digit w i (x j) < 2^w) (d : ℕ) :
    digit w d (∑ j ∈ s, a j * x j) = ∑ j ∈ s, a j * digit w d (x j) := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty => simp
  | @insert j s hj ih =>
    simp only [sum_insert hj] at room ⊢
    have eq (i : ℕ) := ih (fun r => Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (room r)) i
    rw [Nat.add_comm,affineLane,eq,Nat.add_comm]
    intro i
    rw [eq,Nat.add_comm]
    exact room i

#print axioms weightedLaneSum
end Uniform2754.SideEval.Wide
