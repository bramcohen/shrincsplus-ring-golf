import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q10

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_0_10_nat :
    0x3c63642e225ccd4b2ed0a584e61629abd53f62e88c6d41137f869dd516e1f8eeb2638bf6a9f * pairY fastJointKernel 0 10 ≤
      cs75 0 10 * (0x923f47dfc80000000000000000000000000000 * ((16 * 2 ^ (0 : Fin 3).val) ^ 10 * 2 ^ 200)) := by
  decide +kernel

theorem pair_0_10 :
    W 0 10 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 0 10 : ℚ) /
      ((16 * 2 ^ (0 : Fin 3).val : ℚ) ^ 10 * 2 ^ 200)) ≤ (cs75 0 10 : ℚ) :=
  pairBound_of_nat 0 10 0x3c63642e225ccd4b2ed0a584e61629abd53f62e88c6d41137f869dd516e1f8eeb2638bf6a9f 0x923f47dfc80000000000000000000000000000
    (by decide) weight_0_10 pair_0_10_nat

#print axioms pair_0_10_nat
#print axioms pair_0_10
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
