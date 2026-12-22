import Uniform2754LightLateGridCells
import Uniform2754LightLateBand20

namespace Uniform2754.LightNumericBill
open WarmCore.Intake WarmCore.Intake.Light WarmCore.Intake.Light.Stream

/-- UNTESTED. The dot cube from the two bands of every column: for `l, i < 10` with `l + i <= s.q` and `m = min 10 (s.q+1-l-i)`, the lower
band `range (min 5 m)` and the upper band `range (m-5)` shifted by five, through `ageDot_of_split` and `dotCube_of_cells`. -/
theorem dotCube_of_bands (s : Setup) (j : Nat) (W : Occupancy)
    (low : ∀ l i, l < 10 → i < 10 → l+i ≤ s.q →
      (List.range (min 5 (min 10 (s.q+1-l-i)))).all (ageDot s j W l i) = true)
    (high : ∀ l i, l < 10 → i < 10 → l+i ≤ s.q →
      (List.range (min 10 (s.q+1-l-i) - 5)).all (fun g => ageDot s j W l i (g+5)) = true) :
    dotCube s j W = true := by
  apply dotCube_of_cells
  intro l i g hl hi hg hq
  exact ageDot_of_split s j W l i (min 10 (s.q+1-l-i)) (low l i hl hi (by omega)) (high l i hl hi (by omega)) g (by omega)

#print axioms dotCube_of_bands
end Uniform2754.LightNumericBill
