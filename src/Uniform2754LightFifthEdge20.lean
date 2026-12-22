import Uniform2754LightFifthSlots
import Uniform2754LightLateBand20
import Uniform2754LightThirdFirst20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Stage 5 at load 20 width 16, the opposite boundary `l = 9`, `i = 9`, `g < 3`, from the two bands of `ageDot_of_split` on the same occupancy. -/
theorem fifthEdge20 : ∀ g, g < 3 → ageDot smallSetup20 5 (fifthSlots smallSetup20) 9 9 g = true :=
  ageDot_of_split smallSetup20 5 (fifthSlots smallSetup20) 9 9 3 (by decide +kernel) (by decide +kernel)

#print axioms fifthEdge20
end WarmCore.Intake.Light.Stream
