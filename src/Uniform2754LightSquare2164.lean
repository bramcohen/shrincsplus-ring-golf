import Uniform2754LightRootSmall2164

/-! UNTESTED. Concrete guard rows for width 64 at load twenty-one on the ten-layer setup `smallSetup21W64`, as
`Square64Q20`. `row21W64 l` checks the slot guard of the first successor at `l`, and `row21W64_low` the rows below
five. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

def row21W64 (l : Nat) :=
  (List.range (min (21-l) 9 + 1)).all fun i =>
    bankGuard smallSetup21W64 (rootSlots smallSetup21W64) l i

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem row21W64_first : row21W64 0 = true := by decide +kernel

theorem row21W64_low (l : Nat) (h : l < 5) : row21W64 l = true := by
  have rest : (List.range 4).all (fun j => row21W64 (j+1)) = true := by decide +kernel
  cases l with
  | zero => exact row21W64_first
  | succ j => exact List.all_eq_true.mp rest j (List.mem_range.mpr (by omega))

#print axioms row21W64_low
end WarmCore.Intake.Light.Stream
