import Uniform2754LightSecondZero20

namespace WarmCore.Intake.Light.Stream

def secondLayer20 (l : Nat) : Bool :=
  (List.range (min (20-l) 9+1)).all (secondCell20 l)

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem second20_one : secondLayer20 1 = true := by decide +kernel

#print axioms second20_one
end WarmCore.Intake.Light.Stream
