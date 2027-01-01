import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q8

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_0_08_nat :
    0x6cdaac7a9368244dfd2160880abf75a426fafa95ea119e34f51472c84fefb3c9d87c352713f * pairY fastJointKernel 0 8 ≤
      cs75 0 8 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (0 : Fin 3).val) ^ 8 * 2 ^ 200)) := by
  decide +kernel

theorem pair_0_08 :
    W 0 8 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 0 8 : ℚ) /
      ((16 * 2 ^ (0 : Fin 3).val : ℚ) ^ 8 * 2 ^ 200)) ≤ (cs75 0 8 : ℚ) :=
  pairBound_of_nat 0 8 0x6cdaac7a9368244dfd2160880abf75a426fafa95ea119e34f51472c84fefb3c9d87c352713f 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_0_8 pair_0_08_nat

#print axioms pair_0_08_nat
#print axioms pair_0_08
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
