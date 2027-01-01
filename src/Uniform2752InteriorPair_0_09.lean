import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q9

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_0_09_nat :
    0x78dcdde414e57ca79b1dde88b1c93a7e213ffc3bdd10f7e823013ba2a5afd9673a89f3c26a9 * pairY fastJointKernel 0 9 ≤
      cs75 0 9 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (0 : Fin 3).val) ^ 9 * 2 ^ 200)) := by
  decide +kernel

theorem pair_0_09 :
    W 0 9 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 0 9 : ℚ) /
      ((16 * 2 ^ (0 : Fin 3).val : ℚ) ^ 9 * 2 ^ 200)) ≤ (cs75 0 9 : ℚ) :=
  pairBound_of_nat 0 9 0x78dcdde414e57ca79b1dde88b1c93a7e213ffc3bdd10f7e823013ba2a5afd9673a89f3c26a9 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_0_9 pair_0_09_nat

#print axioms pair_0_09_nat
#print axioms pair_0_09
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
