import Mathlib.Data.Real.Basic
import Mathlib.Order.Lattice
import Mathlib.Tactic
set_option autoImplicit false

/-! Pointwise facts for the excess lemma. With `c > 0`, `u c x = min 1 (x / c)` and the positive part
`max (x - c) 0`: `0 ≤ u ≤ 1` and `x ≤ c * u + (x - c)⁺` for `x ≥ 0`. `c` and `x` are parameters. -/
namespace Uniform2753.Excess

/-- The truncated ratio `min 1 (x / c)`. -/
noncomputable def u (c x : ℝ) : ℝ := min 1 (x / c)

/-- The positive part `(x - c)⁺`. -/
noncomputable def pos (c x : ℝ) : ℝ := max (x - c) 0

theorem u_nonneg {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) : 0 ≤ u c x :=
  le_min zero_le_one (div_nonneg hx hc.le)

theorem u_le_one (c x : ℝ) : u c x ≤ 1 := min_le_left _ _

theorem pos_nonneg (c x : ℝ) : 0 ≤ pos c x := le_max_right _ _

theorem le_mul_u_add_pos {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) : x ≤ c * u c x + pos c x := by
  unfold u pos
  rcases le_total x c with h | h
  · have : x / c ≤ 1 := (div_le_one hc).mpr h
    rw [min_eq_right this, mul_div_cancel₀ _ hc.ne']
    exact le_add_of_nonneg_right (le_max_right _ _)
  · have : 1 ≤ x / c := (one_le_div hc).mpr h
    rw [min_eq_left this]
    have : x - c ≤ max (x - c) 0 := le_max_left _ _
    linarith

end Uniform2753.Excess
