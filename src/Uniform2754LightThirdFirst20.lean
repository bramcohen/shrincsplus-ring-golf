import Uniform2754LightAgeCells
import Uniform2754LightThirdSlots
import Uniform2754LightSquare16Q20

namespace WarmCore.Intake.Light.Stream

def thirdCell20 := ageCell smallSetup20 3 (thirdSlots smallSetup20)

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem thirdCell20_first : thirdCell20 0 0 0 = true := by decide +kernel

#print axioms thirdCell20_first
end WarmCore.Intake.Light.Stream
