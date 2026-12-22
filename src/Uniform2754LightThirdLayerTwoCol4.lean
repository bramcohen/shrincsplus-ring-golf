import Uniform2754LightThirdBands20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer two, column 4 of the third load 20 cube, from the band lists. -/
theorem thirdLayerTwoCol4_20 : ∀ g, g < 10 → thirdCell20 2 4 g = true :=
  thirdCell20_of_bands 2 4 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerTwoCol4_20
end WarmCore.Intake.Light.Stream
