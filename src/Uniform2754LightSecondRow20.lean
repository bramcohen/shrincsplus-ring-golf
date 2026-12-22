import Uniform2754LightSquare16Q20
import Uniform2754LightStageTwoFast

namespace WarmCore.Intake.Light.Stream

def second20 (l i : Nat) : Bool :=
  guardSkip smallSetup20 2 (clip smallSetup20.late (rank1Fast smallSetup20)) l i

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem second20_first : second20 0 0 = true := by decide +kernel

#print axioms second20_first
end WarmCore.Intake.Light.Stream
