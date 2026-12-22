import Uniform2754LightThirdBands20

namespace WarmCore.Intake.Light.Stream

/-- UNTESTED. The band split of `thirdCell20_of_bands` with a truncated upper band: cells `g < m` for `m <= 10`, the lower five
checked as `range (min 5 m)` and the rest as `range (m - 5)` shifted by five. -/
theorem thirdCell20_of_split (l i m : Nat)
    (low : (List.range (min 5 m)).all (thirdDot20 l i) = true)
    (high : (List.range (m - 5)).all (fun g => thirdDot20 l i (g+5)) = true)
    (g : Nat) (hg : g < m) : thirdCell20 l i g = true := by
  rw [thirdCell20_eq_dot]
  by_cases h : g < 5
  · exact List.all_eq_true.mp low g (List.mem_range.mpr (by omega))
  have right := List.all_eq_true.mp high (g-5) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel (by omega : 5 ≤ g)] at right

#print axioms thirdCell20_of_split
end WarmCore.Intake.Light.Stream
