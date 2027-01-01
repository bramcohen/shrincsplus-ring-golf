import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q12

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_2_12_nat :
    0x1440ee9f6cf9ab1d3bdd0338815e54171699798d1f7e76de3db0244aa4cce3b718aa431025 * pairY fastJointKernel 2 12 ≤
      cs75 2 12 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (2 : Fin 3).val) ^ 12 * 2 ^ 200)) := by
  decide +kernel

theorem pair_2_12 :
    W 2 12 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 2 12 : ℚ) /
      ((16 * 2 ^ (2 : Fin 3).val : ℚ) ^ 12 * 2 ^ 200)) ≤ (cs75 2 12 : ℚ) :=
  pairBound_of_nat 2 12 0x1440ee9f6cf9ab1d3bdd0338815e54171699798d1f7e76de3db0244aa4cce3b718aa431025 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_2_12 pair_2_12_nat

#print axioms pair_2_12_nat
#print axioms pair_2_12
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
