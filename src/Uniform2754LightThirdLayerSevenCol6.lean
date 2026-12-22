import Uniform2754LightThirdBounds20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 7, column 6 of the third load 20 cube, the cells `g < 8` with `7 + 6 + g <= 20`. -/
theorem thirdLayerSevenCol6_20 : ∀ g, g < 8 → thirdCell20 7 6 g = true :=
  thirdCell20_of_split 7 6 8 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerSevenCol6_20
end WarmCore.Intake.Light.Stream
