import Uniform2752FinalPProductRankCertDefs

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). Statement first: the chunked rank certificate computes the same
Boolean as the carbon-a1 slice check,
* `checkShapeSliceC_eq : checkShapeSliceC sh m kLo kHi = checkShapeSlice sh m kLo kHi`,
from `buildCornersC_eq : buildCornersC sh = buildCorners sh` (the corner list is the
concatenation of its `x0` slices `cornersAt sh x0`) and `accumCornersC_eq`. The only
computational fact used is `diff1D_getD`, the entrywise form of a forward difference.
Zero open inputs.
-/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

/-- Entry `i` of a forward difference, for `i` below the length. -/
theorem diff1D_getD {α : Type} (sub : α → α → α) (z d : α) :
    ∀ (l : List α) (i : ℕ), i < l.length →
      (diff1D sub z l).getD i d = sub (l.getD i z) (l.getD (i + 1) z)
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | [x], i, h => by
      have hi : i = 0 := by simpa using h
      subst hi
      simp [diff1D]
  | x :: y :: r, 0, _ => by simp [diff1D]
  | x :: y :: r, i + 1, h => by
      have h' : i < (y :: r).length := by simp at h ⊢; omega
      have ih := diff1D_getD sub z d (y :: r) i h'
      simp only [diff1D] at ih ⊢
      simpa using ih

/-- The rows of the third difference grid of `buildCorners`, one `rowDiff3` per `x0`. -/
def g3Of (sh : ℕ) : List (List (List (List (ℤ × ℤ)))) :=
  (List.range (shapeCap sh + 2)).map fun x0 => rowDiff3 sh (g0Row sh x0)

/-- The zero cube used by `buildCorners`. -/
def z3Of (sh : ℕ) : List (List (List (ℤ × ℤ))) :=
  List.replicate (shapeCap sh + 2)
    (List.replicate (shapeCap sh + 2) (List.replicate (shapeCap sh + 2) (0, 0)))

theorem buildCorners_eq_cubes (sh : ℕ) :
    buildCorners sh = (List.range (shapeCap sh + 2)).flatMap fun x0 =>
      cornersOfCube sh x0 ((diff1D subList3 (z3Of sh) (g3Of sh)).getD x0 []) := by
  unfold buildCorners
  simp only [List.map_map]
  rfl

theorem g4_getD_eq_cubeAt (sh x0 : ℕ) (hx : x0 < shapeCap sh + 2) :
    (diff1D subList3 (z3Of sh) (g3Of sh)).getD x0 [] = cubeAt sh x0 := by
  have hlen : (g3Of sh).length = shapeCap sh + 2 := by simp [g3Of]
  rw [diff1D_getD subList3 (z3Of sh) [] (g3Of sh) x0 (by omega)]
  have h0 : (g3Of sh).getD x0 (z3Of sh) = rowDiff3 sh (g0Row sh x0) := by
    simp [g3Of, List.getD_eq_getElem?_getD, hx]
  rw [h0]
  unfold cubeAt
  by_cases h1 : x0 + 1 < shapeCap sh + 2
  · have : (g3Of sh).getD (x0 + 1) (z3Of sh) = rowDiff3 sh (g0Row sh (x0 + 1)) := by
      simp [g3Of, List.getD_eq_getElem?_getD, h1]
    dsimp only
    rw [this, if_pos h1]
  · have : (g3Of sh).getD (x0 + 1) (z3Of sh) = z3Of sh := by
      simp [g3Of, List.getD_eq_getElem?_getD, h1]
    dsimp only
    rw [this, if_neg h1]
    rfl

private theorem flatMap_congr_mem {α β : Type} (f g : α → List β) :
    ∀ l : List α, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
      simp only [List.flatMap_cons]
      rw [h a (List.mem_cons_self ..),
        flatMap_congr_mem f g l (fun b hb => h b (List.mem_cons_of_mem a hb))]

theorem buildCornersC_eq (sh : ℕ) : buildCornersC sh = buildCorners sh := by
  rw [buildCorners_eq_cubes]
  unfold buildCornersC cornersAt
  refine flatMap_congr_mem _ _ _ fun x0 hx0 => ?_
  rw [g4_getD_eq_cubeAt sh x0 (List.mem_range.mp hx0)]

theorem accumCornersC_eq (sh targetM kLo kHi : ℕ) :
    accumCornersC sh targetM kLo kHi = accumCorners sh targetM kLo kHi := by
  unfold accumCornersC
  rw [buildCornersC_eq]
  rfl

theorem checkShapeSliceC_eq (sh targetM kLo kHi : ℕ) :
    checkShapeSliceC sh targetM kLo kHi = checkShapeSlice sh targetM kLo kHi := by
  unfold checkShapeSliceC
  rw [accumCornersC_eq]
  rfl

end Uniform2754.ChainDetailed.Product.RankCert
