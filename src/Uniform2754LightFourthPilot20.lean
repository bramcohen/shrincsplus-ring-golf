import Uniform2754LightFourthSlots
import Uniform2754LightLateBand20
import Uniform2754LightThirdFirst20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Pilot for stage 4: the dot cell column at layer zero, column zero, all ten `g`, from the two bands of
`ageDot_of_split` on `fourthSlots smallSetup20`. One column only, to measure the reduction cost. -/
theorem fourthPilot20 : ∀ g, g < 10 → ageDot smallSetup20 4 (fourthSlots smallSetup20) 0 0 g = true :=
  ageDot_of_split smallSetup20 4 (fourthSlots smallSetup20) 0 0 10 (by decide +kernel) (by decide +kernel)

#print axioms fourthPilot20
end WarmCore.Intake.Light.Stream
