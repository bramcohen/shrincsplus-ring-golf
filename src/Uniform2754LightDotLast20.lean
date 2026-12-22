import Uniform2754LightDotTail
import Uniform2754LightLastThree20
import Uniform2754LightThirdZero

namespace Uniform2754.LightNumericBill
open WarmCore.Intake WarmCore.Intake.Light WarmCore.Intake.Light.Stream

theorem squareTail20_of_dots
    (last : dotTail smallSetup20 2 0 (thirdZero smallSetup20) = true) :
    squareTail smallSetup20 5 0 (smallSetup20.state 1) = true := by
  apply squareTail20_of_last_three
  rw [thirdZero_eq, thirdSlots_eq] at last
  rw [thirdSlots_eq, lateCubes_eq_dotTail smallSetup20 (by decide +kernel) (by decide +kernel)]
  exact last

#print axioms squareTail20_of_dots
end Uniform2754.LightNumericBill
