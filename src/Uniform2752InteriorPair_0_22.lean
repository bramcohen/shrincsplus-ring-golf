import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q22

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_0_22_nat :
    0x62fdc7f0e392ce6fba55118bc9abb7064f872bb24fb5ed1b2537a5fd17fbd28d30191c06b * pairY fastJointKernel 0 22 ≤
      cs75 0 22 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (0 : Fin 3).val) ^ 22 * 2 ^ 200)) := by
  decide +kernel

theorem pair_0_22 :
    W 0 22 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 0 22 : ℚ) /
      ((16 * 2 ^ (0 : Fin 3).val : ℚ) ^ 22 * 2 ^ 200)) ≤ (cs75 0 22 : ℚ) :=
  pairBound_of_nat 0 22 0x62fdc7f0e392ce6fba55118bc9abb7064f872bb24fb5ed1b2537a5fd17fbd28d30191c06b 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_0_22 pair_0_22_nat

#print axioms pair_0_22_nat
#print axioms pair_0_22
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
