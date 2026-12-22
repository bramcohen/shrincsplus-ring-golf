import Uniform2754LightFirstLayers32
import Uniform2754LightFirstBasis32

/-! UNTESTED. Concrete guard rows for width thirty-two at load twenty on the ten-layer setup, as `Square16Q20`. `row32 l`
checks the slot guard of the first successor at `l`, and `row32_low` the rows below five. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

def smallSetup32 : Setup :=
  ⟨32,20,firstPair32.1,firstPair32.2,first32,middle16⟩

def row32 (l : Nat) :=
  (List.range (min (20-l) 9 + 1)).all fun i =>
    bankGuard smallSetup32 (rootSlots smallSetup32) l i

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem row32_first : row32 0 = true := by decide +kernel

theorem row32_low (l : Nat) (h : l < 5) : row32 l = true := by
  have rest : (List.range 4).all (fun j => row32 (j+1)) = true := by decide +kernel
  cases l with
  | zero => exact row32_first
  | succ j => exact List.all_eq_true.mp rest j (List.mem_range.mpr (by omega))

#print axioms row32_low
end WarmCore.Intake.Light.Stream
