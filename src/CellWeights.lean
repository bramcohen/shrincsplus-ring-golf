import Composite
import ExitData
namespace Short2755.Primary.Grid.Join.CoverageSplit.Cells
open Windows Credit Coverage ShrincsGolfCandidate.CodeW Measure
noncomputable section
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def weight (w : Row) (i : Fin 31) : ℚ :=
  (npos (layer i) : ℚ) * @Second.wy (Cap.rowData w) 1 (layer i) (load i) / 2^120

theorem nonneg (w : Row) (i : Fin 31) : 0 ≤ weight w i := by
  unfold weight
  positivity

def ref (w : Row) (i : Fin 31) : ℚ :=
  let pair := (Exit.splitWeights w).getD (load i - 10) (0,0)
  ((if layer i = 0 then pair.1 else pair.2 : ℕ) : ℚ) / 10^12

def baseline (i : Fin 31) : ℚ :=
  scale * ((slot (layer i) : ℚ)/Zm) * ((Second.at2 Second.Mt (layer i) (load i) : ℚ) / 2^200)

theorem table (w : Row) (hw : w ∈ tightTable) :
    ∀ i : Fin 31, weight w i * baseline i ≤ ref w i ∧
      ref w i < weight w i * baseline i + 1/10^12 := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem total (w : Row) (hw : w ∈ tightTable) :
    (∑ i : Fin 31, ref w i) = (part true w).m := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
#print axioms table
#print axioms total
end
end Short2755.Primary.Grid.Join.CoverageSplit.Cells
