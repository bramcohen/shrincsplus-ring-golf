import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q25

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_0_25_nat :
    0x39444abedff2274fb3663c43d291be9b1005e81e49a4f8cdecf509b7d9e5e21dc1c6bd5d * pairY fastJointKernel 0 25 ≤
      cs75 0 25 * (0x923f47dfc80000000000000000000000000000 * ((16 * 2 ^ (0 : Fin 3).val) ^ 25 * 2 ^ 200)) := by
  decide +kernel

theorem pair_0_25 :
    W 0 25 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 0 25 : ℚ) /
      ((16 * 2 ^ (0 : Fin 3).val : ℚ) ^ 25 * 2 ^ 200)) ≤ (cs75 0 25 : ℚ) :=
  pairBound_of_nat 0 25 0x39444abedff2274fb3663c43d291be9b1005e81e49a4f8cdecf509b7d9e5e21dc1c6bd5d 0x923f47dfc80000000000000000000000000000
    (by decide) weight_0_25 pair_0_25_nat

#print axioms pair_0_25_nat
#print axioms pair_0_25
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
