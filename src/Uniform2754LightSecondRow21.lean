import Uniform2754LightSquare16Q21
import Uniform2754LightStageTwoFast

namespace WarmCore.Intake.Light.Stream

def second21 (l i : Nat) : Bool :=
  guardSkip smallSetup21 2 (clip smallSetup21.late (rank1Fast smallSetup21)) l i

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem second21_first : second21 0 0 = true := by decide +kernel

#print axioms second21_first
end WarmCore.Intake.Light.Stream
