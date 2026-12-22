import Uniform2754LightSecondSlots
import Uniform2754LightSecondRow20

namespace WarmCore.Intake.Light.Stream

def secondCell20 (l i : Nat) :=
  guardSkip smallSetup20 2 (secondSlots smallSetup20) l i

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem second20_zero (i : Nat) (hi : i < 10) : secondCell20 0 i = true := by
  cases i with
  | zero =>
    unfold secondCell20
    rw [secondSlots_eq, state_two_fast]
    exact second20_first
  | succ i =>
    have rest : (List.range 9).all (fun j => secondCell20 0 (j+1)) = true := by
      decide +kernel
    exact List.all_eq_true.mp rest i (List.mem_range.mpr (by omega))

#print axioms second20_zero
end WarmCore.Intake.Light.Stream
