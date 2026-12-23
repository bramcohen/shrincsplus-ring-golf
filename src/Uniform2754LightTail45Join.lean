import Uniform2754LightDotLast20
import Uniform2754LightThirdGuard20
import Uniform2754LightFifthSlots

namespace Uniform2754.LightNumericBill
open WarmCore.Intake WarmCore.Intake.Light WarmCore.Intake.Light.Stream

/-- UNTESTED. Stage three of the dot tail is closed by `thirdGuard20`, through `thirdZero_eq`, `thirdSlots_eq` and `tenGuard_eq_dotCube`. -/
theorem dotCube3_20 : dotCube smallSetup20 3 (thirdZero smallSetup20) = true := by
  have h := thirdGuard20
  rw [thirdSlots_eq] at h
  have e : tenGuard smallSetup20 3 (smallSetup20.state 3) =
      dotCube smallSetup20 3 (smallSetup20.state 3) :=
    tenGuard_eq_dotCube smallSetup20 (by decide +kernel) (by decide +kernel) 2 (by omega)
  rw [thirdZero_eq, thirdSlots_eq, ← e]
  exact h

/-- UNTESTED. `squareTail20_of_dots` reduced to the two dot cubes of stages four and five, on `fourthSlots` and `fifthSlots`. -/
theorem squareTail20_of_two_dots
    (d4 : dotCube smallSetup20 4 (fourthSlots smallSetup20) = true)
    (d5 : dotCube smallSetup20 5 (fifthSlots smallSetup20) = true) :
    squareTail smallSetup20 5 0 (smallSetup20.state 1) = true := by
  apply squareTail20_of_dots
  change (dotCube smallSetup20 3 (thirdZero smallSetup20) &&
    (dotCube smallSetup20 4 (fourthSlots smallSetup20) && dotCube smallSetup20 5 (fifthSlots smallSetup20))) = true
  rw [dotCube3_20, d4, d5]
  rfl

#print axioms dotCube3_20
#print axioms squareTail20_of_two_dots
end Uniform2754.LightNumericBill
