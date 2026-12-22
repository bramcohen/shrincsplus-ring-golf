import Uniform2754LightSquare16Q20
import Uniform2754LightRootLayers

/-! UNTESTED. The stage zero root check at width sixteen and load twenty, run on the small ten-layer setup. `rootRow20 l`
is the row of `rootClosed smallSetup20` at `l` and `rootClosed_small20` is the whole check, by kernel evaluation.
No `sorry`. -/
namespace WarmCore.Intake.Light
open WarmCore.Intake.Light.Stream (smallSetup20)

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem rootClosed_small20 : rootClosed smallSetup20 = true := by decide +kernel

#print axioms rootClosed_small20
end WarmCore.Intake.Light
