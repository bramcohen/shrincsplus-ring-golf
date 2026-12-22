import Mathlib.Tactic.IntervalCases
import Uniform2754LightLateGridCells

/-! UNTESTED. Rows of the dot cube restricted to the cells with `l + i + g <= s.q`. `ClippedRow s j W l` is the row at `l`;
`clippedRow_of_full` accepts an unrestricted row proof such as the row pilots; `dotCube_of_rows` combines rows through
`dotCube_of_cells`; `dotCube_of_rows_split` allows the remaining layers to stay a premise. -/
namespace Uniform2754.LightNumericBill
open WarmCore.Intake WarmCore.Intake.Light WarmCore.Intake.Light.Stream

/-- UNTESTED. The row at `l` of the dot cells inside the bound `l + i + g <= s.q`. -/
def ClippedRow (s : Setup) (j : Nat) (W : Occupancy) (l : Nat) : Prop :=
  ∀ i g, i < 10 → g < 10 → l + i + g ≤ s.q → ageDot s j W l i g = true

/-- UNTESTED. An unrestricted row proof gives the clipped row. -/
theorem clippedRow_of_full (s : Setup) (j : Nat) (W : Occupancy) (l : Nat)
    (h : ∀ i g, i < 10 → g < 10 → ageDot s j W l i g = true) : ClippedRow s j W l :=
  fun i g hi hg _ => h i g hi hg

/-- UNTESTED. The dot cube from all ten clipped rows. -/
theorem dotCube_of_rows (s : Setup) (j : Nat) (W : Occupancy)
    (h : ∀ l, l < 10 → ClippedRow s j W l) : dotCube s j W = true := by
  apply dotCube_of_cells
  intro l i g hl hi hg hq
  exact h l hl i g hi hg hq

/-- UNTESTED. The dot cube from the clipped rows below `k` and a premise for the remaining layers `k <= l < 10`. -/
theorem dotCube_of_rows_split (s : Setup) (j : Nat) (W : Occupancy) (k : Nat)
    (below : ∀ l, l < k → ClippedRow s j W l)
    (rest : ∀ l, k ≤ l → l < 10 → ClippedRow s j W l) : dotCube s j W = true := by
  apply dotCube_of_rows
  intro l hl
  by_cases hk : l < k
  · exact below l hk
  · exact rest l (by omega) hl

#print axioms clippedRow_of_full
#print axioms dotCube_of_rows
#print axioms dotCube_of_rows_split
end Uniform2754.LightNumericBill
