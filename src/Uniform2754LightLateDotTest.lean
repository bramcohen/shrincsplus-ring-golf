import Uniform2754LightLateDots
import Uniform2754LightGuardCube
import Uniform2754LightGuardClip

namespace Uniform2754.LightNumericBill
open WarmCore.Intake WarmCore.Intake.Light WarmCore.Intake.Light.Stream

/-- UNTESTED. Test `n + 1` from the dot cube at the stage `n + 1` state, for `n >= 2`: `tenGuard_eq_dotCube`, then `cubeGuard_of_ten`,
`square_of_cube` and `squareGuard_next`. -/
theorem lateDot_test (s : Setup) (hu : s.u ≤ 64) (hq : s.q ≤ 28) (n : Nat) (hn : 2 ≤ n)
    (h : dotCube s (n+1) (s.state (n+1)) = true) : s.test (n+1) = true := by
  rw [← tenGuard_eq_dotCube s hu hq n (by omega)] at h
  exact squareGuard_next s n (square_of_cube s (n+1) (by omega) (cubeGuard_of_ten s n (by omega) h))

#print axioms lateDot_test
end Uniform2754.LightNumericBill
