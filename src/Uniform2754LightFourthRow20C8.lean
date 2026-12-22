import Uniform2754LightFourthSlots
import Uniform2754LightLateBand20
import Uniform2754LightThirdFirst20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Stage 4 at load 20 width 16, layer zero, column 8, all ten `g`, on the pilot setup from the two bands of `ageDot_of_split`. -/
theorem fourthRow20C8 : ∀ g, g < 10 → ageDot smallSetup20 4 (fourthSlots smallSetup20) 0 8 g = true :=
  ageDot_of_split smallSetup20 4 (fourthSlots smallSetup20) 0 8 10 (by decide +kernel) (by decide +kernel)

#print axioms fourthRow20C8
end WarmCore.Intake.Light.Stream
