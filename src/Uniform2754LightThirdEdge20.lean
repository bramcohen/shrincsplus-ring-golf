import Uniform2754LightThirdBands20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem thirdCol8_20 : ∀ g, g < 10 → thirdCell20 0 8 g = true :=
  thirdCell20_of_bands 0 8 (by decide +kernel) (by decide +kernel)

theorem thirdCol9_20 : ∀ g, g < 10 → thirdCell20 0 9 g = true :=
  thirdCell20_of_bands 0 9 (by decide +kernel) (by decide +kernel)

#print axioms thirdCol8_20
#print axioms thirdCol9_20
end WarmCore.Intake.Light.Stream
