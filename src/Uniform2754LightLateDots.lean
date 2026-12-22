import Uniform2754LightAgeDot
import Uniform2754LightLastCubes

namespace Uniform2754.LightNumericBill
open WarmCore.Intake WarmCore.Intake.Light WarmCore.Intake.Light.Stream

def dotCube (s : Setup) (j : Nat) (W : Occupancy) :=
  (List.range (min s.q 9+1)).all fun l =>
    (List.range (min (s.q-l) 9+1)).all fun i =>
      (List.range (min (s.q-l-i) 9+1)).all (ageDot s j W l i)

theorem tenGuard_eq_dotCube (s : Setup) (hu : s.u ≤ 64) (hq : s.q ≤ 28)
    (n : Nat) (hn : 1 < n) :
    tenGuard s (n+1) (s.state (n+1)) = dotCube s (n+1) (s.state (n+1)) := by
  have bound : (Setup.age s.u (n+1)).1 + (Setup.age s.u (n+1)).2 ≤ 4096 := by
    by_cases h : n+1 = 3
    · rw [h]
      change (32*s.u-32) + (32*s.u-31) ≤ 4096
      omega
    · simp only [Setup.age, if_neg (show ¬ n+1 ≤ 1 by omega),
        if_neg (show n+1 ≠ 2 by omega), if_neg h]
      omega
  unfold dotCube
  rw [← ageCell_eq_dot s n hn hq bound _ rfl]
  rfl

#print axioms tenGuard_eq_dotCube
end Uniform2754.LightNumericBill
