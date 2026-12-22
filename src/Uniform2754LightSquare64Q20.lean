import Uniform2754LightFirstLayers64
import Uniform2754LightFirstBasis64

/-! UNTESTED. Concrete guard rows for width sixty-four at load twenty on the ten-layer setup, as `Square32Q20`.
`row64 l` checks the slot guard of the first successor at `l`, and `row64_low` the rows below five. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

def smallSetup64 : Setup :=
  ⟨64,20,firstPair64.1,firstPair64.2,first64,middle16⟩

def row64 (l : Nat) :=
  (List.range (min (20-l) 9 + 1)).all fun i =>
    bankGuard smallSetup64 (rootSlots smallSetup64) l i

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem row64_first : row64 0 = true := by decide +kernel

theorem row64_low (l : Nat) (h : l < 5) : row64 l = true := by
  have rest : (List.range 4).all (fun j => row64 (j+1)) = true := by decide +kernel
  cases l with
  | zero => exact row64_first
  | succ j => exact List.all_eq_true.mp rest j (List.mem_range.mpr (by omega))

#print axioms row64_low
end WarmCore.Intake.Light.Stream
