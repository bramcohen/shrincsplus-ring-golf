import Uniform2754IncompleteGridRows
import Mathlib.Tactic.IntervalCases

namespace Uniform2754.GridCalc

theorem allRows (r : ℕ) (lo : 2 ≤ r) (hi : r ≤ 28) : Row r := by
  interval_cases r
  exacts [row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28]

theorem allTerminal {r a i : ℕ} (lo : 2 ≤ r) (hi : r ≤ 28) (ha : a ≤ 8)
    (h : i ≤ 9) (z : a = 0 ∨ i = 0) : terminal r a i = true := by
  obtain ⟨right,left,_⟩ := allRows r lo hi
  rcases z with rfl | rfl
  · exact right i (by omega)
  cases a with
  | zero => exact right 0 (by decide)
  | succ a => exact left a (by omega)

theorem allWave {r d j : ℕ} (lo : 2 ≤ r) (hi : r ≤ 28) (hd : 1 ≤ d)
    (top : d ≤ 4) (hj : 1 ≤ j) (cap : j ≤ r) : wave r d j = true := by
  obtain ⟨_,_,checked⟩ := allRows r lo hi
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact checked d (by omega) j (by omega)

#print axioms allTerminal
#print axioms allWave
end Uniform2754.GridCalc
