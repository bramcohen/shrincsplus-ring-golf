import Uniform2754LightThirdFirst20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem thirdOrigin20 (g : Nat) (hg : g < 10) : thirdCell20 0 0 g = true := by
  cases g with
  | zero => exact thirdCell20_first
  | succ g =>
    have rest : (List.range 9).all (fun i => thirdCell20 0 0 (i+1)) = true := by
      decide +kernel
    exact List.all_eq_true.mp rest g (List.mem_range.mpr (by omega))

#print axioms thirdOrigin20
end WarmCore.Intake.Light.Stream
