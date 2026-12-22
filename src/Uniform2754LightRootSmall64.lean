import Uniform2754LightFirstLayers64
import Uniform2754LightFirstBasis64
import Uniform2754LightRootLayers

/-! UNTESTED. The stage zero root check at width sixty-four and load twenty, on the ten-layer setup `smallSetup64`.
`rootClosed_small64` is the whole check by kernel evaluation; `rootClosed_layers` moves it to any setup with the same cuts
whose first cube agrees with `first64` below layer ten. No `sorry`. -/
namespace WarmCore.Intake.Light
open WarmCore.Intake.Light.Stream (first64 middle16 firstPair64)

def smallSetup64 : Setup :=
  ⟨64,20,firstPair64.1,firstPair64.2,first64,middle16⟩

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem rootClosed_small64 : rootClosed smallSetup64 = true := by decide +kernel

#print axioms rootClosed_small64
end WarmCore.Intake.Light
