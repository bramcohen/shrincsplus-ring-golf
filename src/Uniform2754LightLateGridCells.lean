import Uniform2754LightLateDots

namespace Uniform2754.LightNumericBill
open WarmCore.Intake WarmCore.Intake.Light WarmCore.Intake.Light.Stream

/-- UNTESTED. The dot cube from the age dots on the cells `l, i, g < 10` with `l + i + g <= s.q`, by three `List.all_eq_true`. -/
theorem dotCube_of_cells (s : Setup) (j : Nat) (W : Occupancy)
    (h : ∀ l i g, l < 10 → i < 10 → g < 10 → l+i+g ≤ s.q → ageDot s j W l i g = true) :
    dotCube s j W = true := by
  unfold dotCube
  apply List.all_eq_true.mpr
  intro l hl
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro g hg
  rw [List.mem_range] at hl hi hg
  exact h l i g (by omega) (by omega) (by omega) (by omega)

#print axioms dotCube_of_cells
end Uniform2754.LightNumericBill
