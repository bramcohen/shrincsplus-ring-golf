import Uniform2754LightAgeGuard

namespace WarmCore.Intake.Light.Stream
open Token

def ageCell (s : Setup) (j : Nat) (W : Occupancy) (l i g : Nat) :=
  let ab := Setup.age s.u j
  (List.range (min i 1+1)).all fun F =>
    (List.range (min g 1+1)).all fun G =>
      decide (tenAge W s.q ab.1 ab.2 1 l i g F G < large) &&
        decide (narrowDot (tenSample W s.q ab.1 ab.2) l i g F G
          (bounds (s.stage j) l) + 2^500 ≤ large)

theorem tenGuard_of_cells (s : Setup) (j : Nat) (W : Occupancy)
    (h : ∀ l i g, l < 10 → i < 10 → g < 10 → l+i+g ≤ s.q →
      ageCell s j W l i g = true) : tenGuard s j W = true := by
  unfold tenGuard
  apply List.all_eq_true.mpr
  intro l hl
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro g hg
  have := List.mem_range.mp hl
  have := List.mem_range.mp hi
  have := List.mem_range.mp hg
  exact h l i g (by omega) (by omega) (by omega) (by omega)

#print axioms tenGuard_of_cells
end WarmCore.Intake.Light.Stream
