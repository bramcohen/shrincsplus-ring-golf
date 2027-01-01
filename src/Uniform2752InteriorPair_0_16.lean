import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q16

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_0_16_nat :
    0xa6e159fc7ed3b6a103a00b85972f35a44eb7e47e660aeab03f6612cfebd0c8a4501f89d9a7 * pairY fastJointKernel 0 16 ≤
      cs75 0 16 * (0x923f47dfc80000000000000000000000000000 * ((16 * 2 ^ (0 : Fin 3).val) ^ 16 * 2 ^ 200)) := by
  decide +kernel

theorem pair_0_16 :
    W 0 16 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 0 16 : ℚ) /
      ((16 * 2 ^ (0 : Fin 3).val : ℚ) ^ 16 * 2 ^ 200)) ≤ (cs75 0 16 : ℚ) :=
  pairBound_of_nat 0 16 0xa6e159fc7ed3b6a103a00b85972f35a44eb7e47e660aeab03f6612cfebd0c8a4501f89d9a7 0x923f47dfc80000000000000000000000000000
    (by decide) weight_0_16 pair_0_16_nat

#print axioms pair_0_16_nat
#print axioms pair_0_16
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
