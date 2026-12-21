import Uniform2754OrderedCellSum
/-!
UNTESTED (not built by the author).

Piece (16): the ordered price of one shape as a sum of `cellContribution` over a finite set `S` of suffix cells
`(A, B, C, D)` with coefficients `T A B C D` (the rolling suffix table of the EndReview text).

* `cellsSum S T Pf q k m = sum over (A,B,C,D) in S of cellContribution (T A B C D) Pf q k m A B C D`;
* `cellsSum_nonneg`, `cellsSum_mono_P`, `cellsSum_mono_T`, `cellsSum_mono_S` (more cells, larger sum);
* `cellsSum_empty`.

Next: the sum over shapes, then the comparison with `cellWeight * physCost`.  Consumer: the `price` argument of
`OrderedSoundSkeleton.orderedO` (one shape's term).  Nothing else uses it yet.

No `sorry`.
-/
namespace Uniform2754.OrderedAssign
open Finset

/-- The ordered price of one shape: the sum of `cellContribution` over the suffix cells in `S`. -/
def cellsSum (S : Finset (ℕ × ℕ × ℕ × ℕ)) (T : ℕ → ℕ → ℕ → ℕ → ℚ) (Pf : ℕ → ℚ) (q k m : ℕ) : ℚ :=
  ∑ x ∈ S, cellContribution (T x.1 x.2.1 x.2.2.1 x.2.2.2) Pf q k m x.1 x.2.1 x.2.2.1 x.2.2.2

theorem cellsSum_empty (T : ℕ → ℕ → ℕ → ℕ → ℚ) (Pf : ℕ → ℚ) (q k m : ℕ) :
    cellsSum ∅ T Pf q k m = 0 := by
  unfold cellsSum; simp

theorem cellsSum_nonneg (S : Finset (ℕ × ℕ × ℕ × ℕ)) {T : ℕ → ℕ → ℕ → ℕ → ℚ} {Pf : ℕ → ℚ}
    (hT : ∀ A B C D, 0 ≤ T A B C D) (hP : ∀ f, 0 ≤ Pf f) (q k m : ℕ) :
    0 ≤ cellsSum S T Pf q k m := by
  unfold cellsSum
  exact sum_nonneg fun x _ => cellContribution_nonneg (hT _ _ _ _) hP _ _ _ _ _ _ _

theorem cellsSum_mono_P (S : Finset (ℕ × ℕ × ℕ × ℕ)) {T : ℕ → ℕ → ℕ → ℕ → ℚ} {Pf Pf' : ℕ → ℚ}
    (hT : ∀ A B C D, 0 ≤ T A B C D) (h : ∀ f, Pf f ≤ Pf' f) (q k m : ℕ) :
    cellsSum S T Pf q k m ≤ cellsSum S T Pf' q k m := by
  unfold cellsSum
  exact sum_le_sum fun x _ => cellContribution_mono_P (hT _ _ _ _) h _ _ _ _ _ _ _

theorem cellsSum_mono_T (S : Finset (ℕ × ℕ × ℕ × ℕ)) {T T' : ℕ → ℕ → ℕ → ℕ → ℚ} {Pf : ℕ → ℚ}
    (hP : ∀ f, 0 ≤ Pf f) (h : ∀ A B C D, T A B C D ≤ T' A B C D) (q k m : ℕ) :
    cellsSum S T Pf q k m ≤ cellsSum S T' Pf q k m := by
  unfold cellsSum
  exact sum_le_sum fun x _ => cellContribution_mono_T hP (h _ _ _ _) _ _ _ _ _ _ _

theorem cellsSum_mono_S {S S' : Finset (ℕ × ℕ × ℕ × ℕ)} (hS : S ⊆ S')
    {T : ℕ → ℕ → ℕ → ℕ → ℚ} {Pf : ℕ → ℚ}
    (hT : ∀ A B C D, 0 ≤ T A B C D) (hP : ∀ f, 0 ≤ Pf f) (q k m : ℕ) :
    cellsSum S T Pf q k m ≤ cellsSum S' T Pf q k m := by
  unfold cellsSum
  exact sum_le_sum_of_subset_of_nonneg hS fun x _ _ => cellContribution_nonneg (hT _ _ _ _) hP _ _ _ _ _ _ _

#print axioms cellsSum_nonneg
#print axioms cellsSum_mono_P
#print axioms cellsSum_mono_T
#print axioms cellsSum_mono_S

end Uniform2754.OrderedAssign
