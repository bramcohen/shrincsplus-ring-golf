import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q9

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_2_09_nat :
    0x1383f25ed4d14389c36a90d7d01ba1f589d07a8d096db97c1a0f2953757173be6537c1d08d * pairY fastJointKernel 2 9 ≤
      cs75 2 9 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (2 : Fin 3).val) ^ 9 * 2 ^ 200)) := by
  decide +kernel

theorem pair_2_09 :
    W 2 9 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 2 9 : ℚ) /
      ((16 * 2 ^ (2 : Fin 3).val : ℚ) ^ 9 * 2 ^ 200)) ≤ (cs75 2 9 : ℚ) :=
  pairBound_of_nat 2 9 0x1383f25ed4d14389c36a90d7d01ba1f589d07a8d096db97c1a0f2953757173be6537c1d08d 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_2_9 pair_2_09_nat

#print axioms pair_2_09_nat
#print axioms pair_2_09
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
