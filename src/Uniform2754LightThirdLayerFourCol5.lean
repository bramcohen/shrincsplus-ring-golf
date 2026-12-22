import Uniform2754LightThirdBands20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 4, column 5 of the third load 20 cube, full bands. -/
theorem thirdLayerFourCol5_20 : ∀ g, g < 10 → thirdCell20 4 5 g = true :=
  thirdCell20_of_bands 4 5 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerFourCol5_20
end WarmCore.Intake.Light.Stream
