import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q7

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_2_07_nat :
    0xb643c120702e15ba0582522996f0ad358593c50cbe0880446afcf0199147dea50c33141f9 * pairY fastJointKernel 2 7 ≤
      cs75 2 7 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (2 : Fin 3).val) ^ 7 * 2 ^ 200)) := by
  decide +kernel

theorem pair_2_07 :
    W 2 7 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 2 7 : ℚ) /
      ((16 * 2 ^ (2 : Fin 3).val : ℚ) ^ 7 * 2 ^ 200)) ≤ (cs75 2 7 : ℚ) :=
  pairBound_of_nat 2 7 0xb643c120702e15ba0582522996f0ad358593c50cbe0880446afcf0199147dea50c33141f9 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_2_7 pair_2_07_nat

#print axioms pair_2_07_nat
#print axioms pair_2_07
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
