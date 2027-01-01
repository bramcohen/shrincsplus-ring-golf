import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q15

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_2_15_nat :
    0xa29f0878ae30979a9b11a6f43b435ba5a40a7b6ecb9244afc942b96c1f8de871fc072a21f * pairY fastJointKernel 2 15 ≤
      cs75 2 15 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (2 : Fin 3).val) ^ 15 * 2 ^ 200)) := by
  decide +kernel

theorem pair_2_15 :
    W 2 15 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 2 15 : ℚ) /
      ((16 * 2 ^ (2 : Fin 3).val : ℚ) ^ 15 * 2 ^ 200)) ≤ (cs75 2 15 : ℚ) :=
  pairBound_of_nat 2 15 0xa29f0878ae30979a9b11a6f43b435ba5a40a7b6ecb9244afc942b96c1f8de871fc072a21f 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_2_15 pair_2_15_nat

#print axioms pair_2_15_nat
#print axioms pair_2_15
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
