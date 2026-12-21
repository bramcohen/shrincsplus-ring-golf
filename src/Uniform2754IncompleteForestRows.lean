import Uniform2754IncompleteForestGrid
import Mathlib.Tactic.IntervalCases
namespace Uniform2754.GridCalc
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 250000
set_option Elab.async false

def MarkerRow (r : ℕ) : Prop := ∀ j < 9, forestCheck r (j+1) = true

theorem marker2 : MarkerRow 2 := by unfold MarkerRow; decide +kernel
theorem marker3 : MarkerRow 3 := by unfold MarkerRow; decide +kernel
theorem marker4 : MarkerRow 4 := by unfold MarkerRow; decide +kernel
theorem marker5 : MarkerRow 5 := by unfold MarkerRow; decide +kernel
theorem marker6 : MarkerRow 6 := by unfold MarkerRow; decide +kernel
theorem marker7 : MarkerRow 7 := by unfold MarkerRow; decide +kernel
theorem marker8 : MarkerRow 8 := by unfold MarkerRow; decide +kernel
theorem marker9 : MarkerRow 9 := by unfold MarkerRow; decide +kernel
theorem marker10 : MarkerRow 10 := by unfold MarkerRow; decide +kernel
theorem marker11 : MarkerRow 11 := by unfold MarkerRow; decide +kernel
theorem marker12 : MarkerRow 12 := by unfold MarkerRow; decide +kernel
theorem marker13 : MarkerRow 13 := by unfold MarkerRow; decide +kernel
theorem marker14 : MarkerRow 14 := by unfold MarkerRow; decide +kernel
theorem marker15 : MarkerRow 15 := by unfold MarkerRow; decide +kernel
theorem marker16 : MarkerRow 16 := by unfold MarkerRow; decide +kernel
theorem marker17 : MarkerRow 17 := by unfold MarkerRow; decide +kernel
theorem marker18 : MarkerRow 18 := by unfold MarkerRow; decide +kernel
theorem marker19 : MarkerRow 19 := by unfold MarkerRow; decide +kernel
theorem marker20 : MarkerRow 20 := by unfold MarkerRow; decide +kernel
theorem marker21 : MarkerRow 21 := by unfold MarkerRow; decide +kernel
theorem marker22 : MarkerRow 22 := by unfold MarkerRow; decide +kernel
theorem marker23 : MarkerRow 23 := by unfold MarkerRow; decide +kernel
theorem marker24 : MarkerRow 24 := by unfold MarkerRow; decide +kernel
theorem marker25 : MarkerRow 25 := by unfold MarkerRow; decide +kernel
theorem marker26 : MarkerRow 26 := by unfold MarkerRow; decide +kernel
theorem marker27 : MarkerRow 27 := by unfold MarkerRow; decide +kernel
theorem marker28 : MarkerRow 28 := by unfold MarkerRow; decide +kernel

theorem allMarkers {r : ℕ} (lo : 2 ≤ r) (hi : r ≤ 28) : MarkerRow r := by
  interval_cases r
  exacts [marker2, marker3, marker4, marker5, marker6, marker7, marker8, marker9, marker10, marker11, marker12, marker13, marker14, marker15, marker16, marker17, marker18, marker19, marker20, marker21, marker22, marker23, marker24, marker25, marker26, marker27, marker28]

#print axioms allMarkers
end Uniform2754.GridCalc
