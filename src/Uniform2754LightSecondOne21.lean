import Uniform2754LightSecondZero21

namespace WarmCore.Intake.Light.Stream

def secondLayer21 (l : Nat) : Bool :=
  (List.range (min (21-l) 9+1)).all (secondCell21 l)

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem second21_one : secondLayer21 1 = true := by decide +kernel

#print axioms second21_one
end WarmCore.Intake.Light.Stream
