import Uniform2754LightThirdBands20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem thirdCol6_20 : ∀ g, g < 10 → thirdCell20 0 6 g = true :=
  thirdCell20_of_bands 0 6 (by decide +kernel) (by decide +kernel)

theorem thirdCol7_20 : ∀ g, g < 10 → thirdCell20 0 7 g = true :=
  thirdCell20_of_bands 0 7 (by decide +kernel) (by decide +kernel)

#print axioms thirdCol6_20
#print axioms thirdCol7_20
end WarmCore.Intake.Light.Stream
