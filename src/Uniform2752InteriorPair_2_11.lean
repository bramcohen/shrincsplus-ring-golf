import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q11

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_2_11_nat :
    0x15e22081d0d148affa8ebe807e2493121cc26931dcd2192e8f6ce725b0d5d077b196d5a6ad * pairY fastJointKernel 2 11 ≤
      cs75 2 11 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (2 : Fin 3).val) ^ 11 * 2 ^ 200)) := by
  decide +kernel

theorem pair_2_11 :
    W 2 11 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 2 11 : ℚ) /
      ((16 * 2 ^ (2 : Fin 3).val : ℚ) ^ 11 * 2 ^ 200)) ≤ (cs75 2 11 : ℚ) :=
  pairBound_of_nat 2 11 0x15e22081d0d148affa8ebe807e2493121cc26931dcd2192e8f6ce725b0d5d077b196d5a6ad 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_2_11 pair_2_11_nat

#print axioms pair_2_11_nat
#print axioms pair_2_11
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
