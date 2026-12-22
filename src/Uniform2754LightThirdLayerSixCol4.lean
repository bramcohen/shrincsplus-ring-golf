import Uniform2754LightThirdBands20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 6, column 4 of the third load 20 cube, full bands. -/
theorem thirdLayerSixCol4_20 : ∀ g, g < 10 → thirdCell20 6 4 g = true :=
  thirdCell20_of_bands 6 4 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerSixCol4_20
end WarmCore.Intake.Light.Stream
