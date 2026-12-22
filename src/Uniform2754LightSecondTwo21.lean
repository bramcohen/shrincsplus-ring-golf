import Uniform2754LightShortCube
import Uniform2754LightSquare16Q21

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem shortRow21_2 : (List.range 10).all (shortCell smallSetup21 2) = true := by
  decide +kernel

#print axioms shortRow21_2
end WarmCore.Intake.Light.Stream
