import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q17

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_0_17_nat :
    0xc4317f85c2b8d84456bd345c2f600ee850b50eb3622882bf838aa9869b74fda6425b7b7f21 * pairY fastJointKernel 0 17 ≤
      cs75 0 17 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (0 : Fin 3).val) ^ 17 * 2 ^ 200)) := by
  decide +kernel

theorem pair_0_17 :
    W 0 17 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 0 17 : ℚ) /
      ((16 * 2 ^ (0 : Fin 3).val : ℚ) ^ 17 * 2 ^ 200)) ≤ (cs75 0 17 : ℚ) :=
  pairBound_of_nat 0 17 0xc4317f85c2b8d84456bd345c2f600ee850b50eb3622882bf838aa9869b74fda6425b7b7f21 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_0_17 pair_0_17_nat

#print axioms pair_0_17_nat
#print axioms pair_0_17
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
