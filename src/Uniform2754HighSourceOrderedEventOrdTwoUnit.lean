import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
/-!
Two is a unit in `ZMod 2049`.  DRAFT, UNTESTED (not built).  No `sorry`.  Additive; imports two Mathlib modules only.
`two_mul_1025` : `2 * 1025 = 1`.  `two_cancel` : `2 * a = 2 * b -> a = b`.  `two_cancel_iff`.  `half_eq` : `2 * a = b -> a = 1025 * b`.
These replace the `h0 : (2049 : ZMod 2049) = 0` + `linear_combination` pattern wherever a kid equation `cc (step x b) = 2 cc x - 2 b` has to be divided by 2 (parent from kid, `kid_adj_parents`, `middle_kid_*`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem two_mul_1025 : (2 : ZMod 2049) * 1025 = 1 := by decide

theorem two_cancel {a b : ZMod 2049} (h : 2 * a = 2 * b) : a = b := by
  linear_combination 1025 * h - (a - b) * (show (2 : ZMod 2049) * 1025 - 1 = 0 by decide)

theorem two_cancel_iff {a b : ZMod 2049} : 2 * a = 2 * b ↔ a = b :=
  ⟨two_cancel, fun h => by rw [h]⟩

theorem half_eq {a b : ZMod 2049} (h : 2 * a = b) : a = 1025 * b := by
  rw [← h]
  linear_combination -(a) * (show (2 : ZMod 2049) * 1025 - 1 = 0 by decide)

#print axioms two_mul_1025
#print axioms two_cancel
#print axioms two_cancel_iff
#print axioms half_eq

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
