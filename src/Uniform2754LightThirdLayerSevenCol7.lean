import Uniform2754LightThirdBounds20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 7, column 7 of the third load 20 cube, the cells `g < 7` with `7 + 7 + g <= 20`. -/
theorem thirdLayerSevenCol7_20 : ∀ g, g < 7 → thirdCell20 7 7 g = true :=
  thirdCell20_of_split 7 7 7 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerSevenCol7_20
end WarmCore.Intake.Light.Stream
