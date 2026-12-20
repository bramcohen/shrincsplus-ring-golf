import Uniform2754IncompleteRowsSound

namespace Uniform2754.IncompleteRows
noncomputable section
open scoped Classical

namespace RootGrid
variable (s : ℕ) (hs : 0 < s)
include hs in
private theorem existsGrid (n : ℕ) (x : ℚ≥0) (hn : 0 < n) :
    ∃ i : ℕ, x ≤ ((i:ℚ≥0)/s)^n := by
  obtain ⟨i,h⟩ := exists_nat_gt (max 1 x * s)
  have b : max 1 x ≤ (i:ℚ≥0)/s := (le_div_iff₀ (by positivity)).mpr h.le
  exact ⟨i,(le_max_right _ _).trans (b.trans
    (le_self_pow₀ ((le_max_left _ _).trans b) hn.ne'))⟩

/-- Least grid point covering the root. The grid can be as fine as the
smallest certified dyadic denominator requires. -/
def roots : Roots where
  up n x := if hn : 0 < n then
    (Nat.find (existsGrid s hs n x hn) : ℚ≥0)/s else 0
  sound n x hn := by
    rw [dif_pos hn]
    exact Nat.find_spec (existsGrid s hs n x hn)

theorem upper {n i : ℕ} {x : ℚ≥0} (hn : 0 < n)
    (bound : x ≤ ((i:ℚ≥0)/s)^n) :
    (roots s hs).up n x ≤ (i:ℚ≥0)/s := by
  simp only [roots,dif_pos hn]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.find_min' (existsGrid s hs n x hn) bound)) (by positivity)

theorem mono (n : ℕ) : Monotone ((roots s hs).up n) := by
  intro x y h
  by_cases hn : 0 < n
  · have b := h.trans ((roots s hs).sound n y hn)
    simp only [roots,dif_pos hn] at b ⊢
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (Nat.find_min' (existsGrid s hs n x hn) b)) (by positivity)
  simp [roots,hn]
end RootGrid

theorem chord_mono (R : Roots) (mono : ∀ n, Monotone (R.up n))
    (r : ℕ) {z w : ℕ → ℚ≥0} (h : ∀ e, e ∈ [4,6,7,8] → z e ≤ w e) :
    chord R r z ≤ chord R r w := by
  unfold chord
  dsimp only
  split_ifs <;> first
    | exact h _ (by simp)
    | exact le_rfl
    | apply mono; exact mul_le_mul (pow_le_pow_left₀ (by positivity) (h _ (by simp)) _)
        (pow_le_pow_left₀ (by positivity) (h _ (by simp)) _) (by positivity) (by positivity)

#print axioms RootGrid.mono
#print axioms chord_mono
end
end Uniform2754.IncompleteRows
