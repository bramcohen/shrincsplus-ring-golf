import Uniform2754LightSquare16Q20

namespace WarmCore.Intake.Light.Stream
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem row20_low (l : Nat) (h : l < 5) : row20 l = true := by
  have rest : (List.range 4).all (fun j => row20 (j+1)) = true := by decide +kernel
  cases l with
  | zero => exact row20_first
  | succ j => exact List.all_eq_true.mp rest j (List.mem_range.mpr (by omega))

#print axioms row20_low
end WarmCore.Intake.Light.Stream
