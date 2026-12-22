import Uniform2754LightLateBand20

namespace WarmCore.Intake.Light.Stream

/-- UNTESTED. The ten layer guard from the dot on the cells `l, i, g < 10` with `l + i + g <= s.q`, given `ageCell s j W = ageDot s j W`.
It is `tenGuard_of_cells` with the cell rewritten to the dot. -/
theorem tenGuard_of_dot (s : Setup) (j : Nat) (W : Occupancy) (hdot : ageCell s j W = ageDot s j W)
    (h : ∀ l i g, l < 10 → i < 10 → g < 10 → l+i+g ≤ s.q → ageDot s j W l i g = true) :
    tenGuard s j W = true := by
  apply tenGuard_of_cells
  intro l i g hl hi hg hq
  rw [hdot]
  exact h l i g hl hi hg hq

/-- UNTESTED. The cube guard at stage `n + 1` from the dot on the cells inside the bound, through `ageCell_eq_dot`,
`tenGuard_of_dot` and `cubeGuard_of_ten`. -/
theorem cubeGuard_of_dot (s : Setup) (n : Nat) (hn : 1 < n) (hq : s.q ≤ 28)
    (hab : (Setup.age s.u (n+1)).1 + (Setup.age s.u (n+1)).2 ≤ 4096)
    (h : ∀ l i g, l < 10 → i < 10 → g < 10 → l+i+g ≤ s.q → ageDot s (n+1) (s.state (n+1)) l i g = true) :
    cubeGuard s (n+1) (s.state (n+1)) = true :=
  cubeGuard_of_ten s n hn (tenGuard_of_dot s (n+1) (s.state (n+1)) (ageCell_eq_dot s n hn hq hab _ rfl) h)

#print axioms tenGuard_of_dot
#print axioms cubeGuard_of_dot
end WarmCore.Intake.Light.Stream
