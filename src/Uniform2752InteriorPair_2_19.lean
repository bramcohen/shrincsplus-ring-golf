import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q19

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_2_19_nat :
    0x3532dfd02d7a8cdf15b16608238279a4bf5e726066807778979251f1a54080ef8f394343 * pairY fastJointKernel 2 19 ≤
      cs75 2 19 * (0x248fd1f7f20000000000000000000000000000 * ((16 * 2 ^ (2 : Fin 3).val) ^ 19 * 2 ^ 200)) := by
  decide +kernel

theorem pair_2_19 :
    W 2 19 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 2 19 : ℚ) /
      ((16 * 2 ^ (2 : Fin 3).val : ℚ) ^ 19 * 2 ^ 200)) ≤ (cs75 2 19 : ℚ) :=
  pairBound_of_nat 2 19 0x3532dfd02d7a8cdf15b16608238279a4bf5e726066807778979251f1a54080ef8f394343 0x248fd1f7f20000000000000000000000000000
    (by decide) weight_2_19 pair_2_19_nat

#print axioms pair_2_19_nat
#print axioms pair_2_19
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
