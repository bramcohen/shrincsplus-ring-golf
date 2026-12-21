import Uniform2754OrderedCellsSum
/-!
UNTESTED (not built by the author).

Piece (17): the full per-load ordered price as a sum over shapes.  A shape is an index `s` in a finite set
`Sh` (size, owners, lane data of the EndReview text) carrying its own suffix-cell set `S s`, suffix table `T s`,
prefix price `Pf s` and the numbers `k s`, `m s`.

* `shapesSum Sh S T Pf q k m = sum over s in Sh of cellsSum (S s) (T s) (Pf s) q (k s) (m s)`;
* `shapesSum_nonneg`, `shapesSum_mono_P`, `shapesSum_mono_T`, `shapesSum_mono_Sh`, `shapesSum_empty`.

Consumer: `OrderedSoundSkeleton.orderedO` price argument (`price k j m load = shapesSum ...`).  Next: the
comparison with `cellWeight * physCost`.  Nothing else uses it yet.

No `sorry`.
-/
namespace Uniform2754.OrderedAssign
open Finset

variable {σ : Type*}

/-- The ordered price: the sum over shapes `s` in `Sh` of that shape's `cellsSum`. -/
def shapesSum (Sh : Finset σ) (S : σ → Finset (ℕ × ℕ × ℕ × ℕ)) (T : σ → ℕ → ℕ → ℕ → ℕ → ℚ)
    (Pf : σ → ℕ → ℚ) (q : ℕ) (k m : σ → ℕ) : ℚ :=
  ∑ s ∈ Sh, cellsSum (S s) (T s) (Pf s) q (k s) (m s)

theorem shapesSum_empty (S : σ → Finset (ℕ × ℕ × ℕ × ℕ)) (T : σ → ℕ → ℕ → ℕ → ℕ → ℚ)
    (Pf : σ → ℕ → ℚ) (q : ℕ) (k m : σ → ℕ) :
    shapesSum (∅ : Finset σ) S T Pf q k m = 0 := by
  unfold shapesSum; simp

theorem shapesSum_nonneg (Sh : Finset σ) (S : σ → Finset (ℕ × ℕ × ℕ × ℕ))
    {T : σ → ℕ → ℕ → ℕ → ℕ → ℚ} {Pf : σ → ℕ → ℚ}
    (hT : ∀ s A B C D, 0 ≤ T s A B C D) (hP : ∀ s f, 0 ≤ Pf s f) (q : ℕ) (k m : σ → ℕ) :
    0 ≤ shapesSum Sh S T Pf q k m := by
  unfold shapesSum
  exact sum_nonneg fun s _ => cellsSum_nonneg (S s) (hT s) (hP s) q (k s) (m s)

theorem shapesSum_mono_P (Sh : Finset σ) (S : σ → Finset (ℕ × ℕ × ℕ × ℕ))
    {T : σ → ℕ → ℕ → ℕ → ℕ → ℚ} {Pf Pf' : σ → ℕ → ℚ}
    (hT : ∀ s A B C D, 0 ≤ T s A B C D) (h : ∀ s f, Pf s f ≤ Pf' s f) (q : ℕ) (k m : σ → ℕ) :
    shapesSum Sh S T Pf q k m ≤ shapesSum Sh S T Pf' q k m := by
  unfold shapesSum
  exact sum_le_sum fun s _ => cellsSum_mono_P (S s) (hT s) (h s) q (k s) (m s)

theorem shapesSum_mono_T (Sh : Finset σ) (S : σ → Finset (ℕ × ℕ × ℕ × ℕ))
    {T T' : σ → ℕ → ℕ → ℕ → ℕ → ℚ} {Pf : σ → ℕ → ℚ}
    (hP : ∀ s f, 0 ≤ Pf s f) (h : ∀ s A B C D, T s A B C D ≤ T' s A B C D) (q : ℕ) (k m : σ → ℕ) :
    shapesSum Sh S T Pf q k m ≤ shapesSum Sh S T' Pf q k m := by
  unfold shapesSum
  exact sum_le_sum fun s _ => cellsSum_mono_T (S s) (hP s) (h s) q (k s) (m s)

theorem shapesSum_mono_Sh {Sh Sh' : Finset σ} (hSh : Sh ⊆ Sh') (S : σ → Finset (ℕ × ℕ × ℕ × ℕ))
    {T : σ → ℕ → ℕ → ℕ → ℕ → ℚ} {Pf : σ → ℕ → ℚ}
    (hT : ∀ s A B C D, 0 ≤ T s A B C D) (hP : ∀ s f, 0 ≤ Pf s f) (q : ℕ) (k m : σ → ℕ) :
    shapesSum Sh S T Pf q k m ≤ shapesSum Sh' S T Pf q k m := by
  unfold shapesSum
  exact sum_le_sum_of_subset_of_nonneg hSh fun s _ _ => cellsSum_nonneg (S s) (hT s) (hP s) q (k s) (m s)

#print axioms shapesSum_nonneg
#print axioms shapesSum_mono_P
#print axioms shapesSum_mono_T
#print axioms shapesSum_mono_Sh

end Uniform2754.OrderedAssign
