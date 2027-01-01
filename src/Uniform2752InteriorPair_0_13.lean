import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q13

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_0_13_nat :
    0x231e34ff86e1e915ca3bdedc9277f1a5c36039eaf8e894639342d6af39e27c849d54fd10d35 * pairY fastJointKernel 0 13 ≤
      cs75 0 13 * (0x923f47dfc80000000000000000000000000000 * ((16 * 2 ^ (0 : Fin 3).val) ^ 13 * 2 ^ 200)) := by
  decide +kernel

theorem pair_0_13 :
    W 0 13 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 0 13 : ℚ) /
      ((16 * 2 ^ (0 : Fin 3).val : ℚ) ^ 13 * 2 ^ 200)) ≤ (cs75 0 13 : ℚ) :=
  pairBound_of_nat 0 13 0x231e34ff86e1e915ca3bdedc9277f1a5c36039eaf8e894639342d6af39e27c849d54fd10d35 0x923f47dfc80000000000000000000000000000
    (by decide) weight_0_13 pair_0_13_nat

#print axioms pair_0_13_nat
#print axioms pair_0_13
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
