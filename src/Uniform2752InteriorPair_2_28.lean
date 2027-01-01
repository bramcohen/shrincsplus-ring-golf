import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q28

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_2_28_nat :
    0x6fc5c8b3783744d0aa667c43d44524577eb3fccf1b0f33e3957ea0752358d85e3d4b7d * pairY fastJointKernel 2 28 ≤
      cs75 2 28 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (2 : Fin 3).val) ^ 28 * 2 ^ 200)) := by
  decide +kernel

theorem pair_2_28 :
    W 2 28 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 2 28 : ℚ) /
      ((16 * 2 ^ (2 : Fin 3).val : ℚ) ^ 28 * 2 ^ 200)) ≤ (cs75 2 28 : ℚ) :=
  pairBound_of_nat 2 28 0x6fc5c8b3783744d0aa667c43d44524577eb3fccf1b0f33e3957ea0752358d85e3d4b7d 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_2_28 pair_2_28_nat

#print axioms pair_2_28_nat
#print axioms pair_2_28
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
