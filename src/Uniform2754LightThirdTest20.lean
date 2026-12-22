import Uniform2754LightThirdGuard20
import Uniform2754LightGuardCube
import Uniform2754LightGuardClip

namespace WarmCore.Intake.Light.Stream

/-- UNTESTED. Test three of `smallSetup20`: the third stage guard `thirdGuard20` at the stage three state, through `cubeGuard_of_ten`,
`square_of_cube` and `squareGuard_next`, as in `scanTen_test`. -/
theorem thirdTest20 : smallSetup20.test 3 = true := by
  have h1 : tenGuard smallSetup20 3 (smallSetup20.state 3) = true := by
    have h := thirdGuard20
    rwa [thirdSlots_eq] at h
  have h2 := cubeGuard_of_ten smallSetup20 2 (by decide) h1
  exact squareGuard_next smallSetup20 2 (square_of_cube smallSetup20 3 (by decide) h2)

#print axioms thirdTest20
end WarmCore.Intake.Light.Stream
