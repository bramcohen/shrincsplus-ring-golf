import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q18

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_2_18_nat :
    0x2d811adb9bc3078330ba28ffadf52faccaf0300abc8b6b68a3d62143f4e6b0ddf5d0a20a1 * pairY fastJointKernel 2 18 ≤
      cs75 2 18 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (2 : Fin 3).val) ^ 18 * 2 ^ 200)) := by
  decide +kernel

theorem pair_2_18 :
    W 2 18 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 2 18 : ℚ) /
      ((16 * 2 ^ (2 : Fin 3).val : ℚ) ^ 18 * 2 ^ 200)) ≤ (cs75 2 18 : ℚ) :=
  pairBound_of_nat 2 18 0x2d811adb9bc3078330ba28ffadf52faccaf0300abc8b6b68a3d62143f4e6b0ddf5d0a20a1 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_2_18 pair_2_18_nat

#print axioms pair_2_18_nat
#print axioms pair_2_18
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
