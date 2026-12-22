import Uniform2754LightAgeDot

namespace WarmCore.Intake.Light.Stream

/-- UNTESTED. Two-band elimination for the dot at any stage: the cells `g < m` for `m <= 10`, the lower band `range (min 5 m)` and the
upper band `range (m - 5)` shifted by five, as `thirdCell20_of_split`. -/
theorem ageDot_of_split (s : Setup) (j : Nat) (W : Occupancy) (l i m : Nat)
    (low : (List.range (min 5 m)).all (ageDot s j W l i) = true)
    (high : (List.range (m - 5)).all (fun g => ageDot s j W l i (g+5)) = true)
    (g : Nat) (hg : g < m) : ageDot s j W l i g = true := by
  by_cases h : g < 5
  · exact List.all_eq_true.mp low g (List.mem_range.mpr (by omega))
  have right := List.all_eq_true.mp high (g-5) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel (by omega : 5 ≤ g)] at right

/-- UNTESTED. The same for the cell: with `ageCell s j W = ageDot s j W` the two bands give `ageCell s j W l i g` for `g < m`. -/
theorem ageCell_of_split (s : Setup) (j : Nat) (W : Occupancy) (hdot : ageCell s j W = ageDot s j W) (l i m : Nat)
    (low : (List.range (min 5 m)).all (ageDot s j W l i) = true)
    (high : (List.range (m - 5)).all (fun g => ageDot s j W l i (g+5)) = true)
    (g : Nat) (hg : g < m) : ageCell s j W l i g = true := by
  rw [hdot]
  exact ageDot_of_split s j W l i m low high g hg

#print axioms ageDot_of_split
#print axioms ageCell_of_split
end WarmCore.Intake.Light.Stream
