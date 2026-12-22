import Uniform2754LightThirdBands20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 8, column 1 of the third load 20 cube, full bands. -/
theorem thirdLayerEightCol1_20 : ∀ g, g < 10 → thirdCell20 8 1 g = true :=
  thirdCell20_of_bands 8 1 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerEightCol1_20
end WarmCore.Intake.Light.Stream
