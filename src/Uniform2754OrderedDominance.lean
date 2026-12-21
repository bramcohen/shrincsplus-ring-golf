import Uniform2754OrderedShapesSum
/-!
UNTESTED (not built by the author).

Piece (18): the dominance step for the per-cell bound.  To show `cellWeight * physCost <= shapesSum ...` it is
enough to point at ONE placement term of the sum and bound by it, because every term is nonnegative:

* `le_cellContribution_of_term`: a single `(i, j, h)` placement term `Tval * assignFee ...` is at most
  `cellContribution` (`i <= B`, `j <= C`, `h <= D`);
* `le_cellsSum_of_mem`: `cellContribution` of a suffix cell `x in S` is at most `cellsSum S`;
* `le_shapesSum_of_mem`: `cellsSum` of a shape `s in Sh` is at most `shapesSum Sh`;
* `le_shapesSum_of_term`: the three chained: `X <= one placement term of one cell of one shape` gives
  `X <= shapesSum`.

Consumer: the `bound` hypothesis of `OrderedSoundSkeleton.orderedSound_of_bound` whenever the review's cell is
dominated by one assignment term (via `price = shapesSum ...`).  Nothing else uses it yet.

No `sorry`.
-/
namespace Uniform2754.OrderedAssign
open Finset

/-- Generic: one term of a nonnegative triple sum is at most the sum (no `assignFee` in sight, so no unfolding). -/
theorem triple_single_le (F : ℕ → ℕ → ℕ → ℚ) (nn : ∀ i j h, 0 ≤ F i j h) {B C D i j h : ℕ}
    (hi : i ≤ B) (hj : j ≤ C) (hh : h ≤ D) :
    F i j h ≤ ∑ i' ∈ range (B + 1), ∑ j' ∈ range (C + 1), ∑ h' ∈ range (D + 1), F i' j' h' := by
  have hi' : i ∈ range (B + 1) := mem_range.mpr (Nat.lt_succ_of_le hi)
  have hj' : j ∈ range (C + 1) := mem_range.mpr (Nat.lt_succ_of_le hj)
  have hh' : h ∈ range (D + 1) := mem_range.mpr (Nat.lt_succ_of_le hh)
  have s1 : F i j h ≤ ∑ h' ∈ range (D + 1), F i j h' :=
    single_le_sum (f := fun h' => F i j h') (fun h' _ => nn i j h') hh'
  have s2 : ∑ h' ∈ range (D + 1), F i j h' ≤ ∑ j' ∈ range (C + 1), ∑ h' ∈ range (D + 1), F i j' h' :=
    single_le_sum (f := fun j' => ∑ h' ∈ range (D + 1), F i j' h')
      (fun j' _ => sum_nonneg fun h' _ => nn i j' h') hj'
  have s3 : ∑ j' ∈ range (C + 1), ∑ h' ∈ range (D + 1), F i j' h' ≤
      ∑ i' ∈ range (B + 1), ∑ j' ∈ range (C + 1), ∑ h' ∈ range (D + 1), F i' j' h' :=
    single_le_sum (f := fun i' => ∑ j' ∈ range (C + 1), ∑ h' ∈ range (D + 1), F i' j' h')
      (fun i' _ => sum_nonneg fun j' _ => sum_nonneg fun h' _ => nn i' j' h') hi'
  exact s1.trans (s2.trans s3)

theorem le_cellContribution_of_term {Tval : ℚ} {Pf : ℕ → ℚ} (hT : 0 ≤ Tval) (hP : ∀ f, 0 ≤ Pf f)
    (q k m A B C D : ℕ) {i j h : ℕ} (hi : i ≤ B) (hj : j ≤ C) (hh : h ≤ D) :
    Tval * assignFee (Pf (assignCount A B C i j)) B C D i j h (freeSlots q k m (assignCount A B C i j))
      ≤ cellContribution Tval Pf q k m A B C D := by
  unfold cellContribution
  exact triple_single_le
    (fun i j h => Tval * assignFee (Pf (assignCount A B C i j)) B C D i j h
      (freeSlots q k m (assignCount A B C i j)))
    (fun i' j' h' => mul_nonneg hT (assignFee_nonneg (hP _) _ _ _ _ _ _ _)) hi hj hh

theorem le_cellsSum_of_mem {S : Finset (ℕ × ℕ × ℕ × ℕ)} {T : ℕ → ℕ → ℕ → ℕ → ℚ} {Pf : ℕ → ℚ}
    (hT : ∀ A B C D, 0 ≤ T A B C D) (hP : ∀ f, 0 ≤ Pf f) (q k m : ℕ)
    {x : ℕ × ℕ × ℕ × ℕ} (hx : x ∈ S) :
    cellContribution (T x.1 x.2.1 x.2.2.1 x.2.2.2) Pf q k m x.1 x.2.1 x.2.2.1 x.2.2.2
      ≤ cellsSum S T Pf q k m := by
  unfold cellsSum
  let F (y : ℕ × ℕ × ℕ × ℕ) := cellContribution (T y.1 y.2.1 y.2.2.1 y.2.2.2)
    Pf q k m y.1 y.2.1 y.2.2.1 y.2.2.2
  have pos (y : ℕ × ℕ × ℕ × ℕ) (_ : y ∈ S) : 0 ≤ F y :=
    cellContribution_nonneg (hT y.1 y.2.1 y.2.2.1 y.2.2.2) hP q k m y.1 y.2.1 y.2.2.1 y.2.2.2
  exact single_le_sum (f := F) pos hx

theorem le_shapesSum_of_mem {σ : Type*} {Sh : Finset σ} {S : σ → Finset (ℕ × ℕ × ℕ × ℕ)}
    {T : σ → ℕ → ℕ → ℕ → ℕ → ℚ} {Pf : σ → ℕ → ℚ}
    (hT : ∀ s A B C D, 0 ≤ T s A B C D) (hP : ∀ s f, 0 ≤ Pf s f) (q : ℕ) (k m : σ → ℕ)
    {s : σ} (hs : s ∈ Sh) :
    cellsSum (S s) (T s) (Pf s) q (k s) (m s) ≤ shapesSum Sh S T Pf q k m := by
  unfold shapesSum
  let F (t : σ) := cellsSum (S t) (T t) (Pf t) q (k t) (m t)
  have pos (t : σ) (_ : t ∈ Sh) : 0 ≤ F t := cellsSum_nonneg (S t) (hT t) (hP t) q (k t) (m t)
  exact single_le_sum (f := F) pos hs

/-- One placement term of one cell of one shape bounds the whole ordered price from below. -/
theorem le_shapesSum_of_term {σ : Type*} {Sh : Finset σ} {S : σ → Finset (ℕ × ℕ × ℕ × ℕ)}
    {T : σ → ℕ → ℕ → ℕ → ℕ → ℚ} {Pf : σ → ℕ → ℚ}
    (hT : ∀ s A B C D, 0 ≤ T s A B C D) (hP : ∀ s f, 0 ≤ Pf s f) (q : ℕ) (k m : σ → ℕ)
    {s : σ} (hs : s ∈ Sh) {x : ℕ × ℕ × ℕ × ℕ} (hx : x ∈ S s) {i j h : ℕ}
    (hi : i ≤ x.2.1) (hj : j ≤ x.2.2.1) (hh : h ≤ x.2.2.2) {X : ℚ}
    (hX : X ≤ T s x.1 x.2.1 x.2.2.1 x.2.2.2 * assignFee (Pf s (assignCount x.1 x.2.1 x.2.2.1 i j))
      x.2.1 x.2.2.1 x.2.2.2 i j h (freeSlots q (k s) (m s) (assignCount x.1 x.2.1 x.2.2.1 i j))) :
    X ≤ shapesSum Sh S T Pf q k m := by
  have h1 : T s x.1 x.2.1 x.2.2.1 x.2.2.2 * assignFee (Pf s (assignCount x.1 x.2.1 x.2.2.1 i j))
      x.2.1 x.2.2.1 x.2.2.2 i j h (freeSlots q (k s) (m s) (assignCount x.1 x.2.1 x.2.2.1 i j)) ≤
      cellContribution (T s x.1 x.2.1 x.2.2.1 x.2.2.2) (Pf s) q (k s) (m s) x.1 x.2.1 x.2.2.1 x.2.2.2 :=
    le_cellContribution_of_term (hT s _ _ _ _) (hP s) q (k s) (m s) x.1 x.2.1 x.2.2.1 x.2.2.2 hi hj hh
  have h2 : cellContribution (T s x.1 x.2.1 x.2.2.1 x.2.2.2) (Pf s) q (k s) (m s) x.1 x.2.1 x.2.2.1 x.2.2.2 ≤
      cellsSum (S s) (T s) (Pf s) q (k s) (m s) :=
    le_cellsSum_of_mem (hT s) (hP s) q (k s) (m s) hx
  have h3 : cellsSum (S s) (T s) (Pf s) q (k s) (m s) ≤ shapesSum Sh S T Pf q k m :=
    le_shapesSum_of_mem hT hP q k m hs
  exact hX.trans (h1.trans (h2.trans h3))

#print axioms triple_single_le
#print axioms le_cellContribution_of_term
#print axioms le_cellsSum_of_mem
#print axioms le_shapesSum_of_mem
#print axioms le_shapesSum_of_term

end Uniform2754.OrderedAssign
