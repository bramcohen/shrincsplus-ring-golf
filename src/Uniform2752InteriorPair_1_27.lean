import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q27

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_1_27_nat :
    0x7bb3737d7bbed53267d0bc0b5b6c146621275f4bb483bd3d1986340840e0738f3b62e6b * pairY fastJointKernel 1 27 ≤
      cs75 1 27 * (0x491fa3efe40000000000000000000000000000 * ((16 * 2 ^ (1 : Fin 3).val) ^ 27 * 2 ^ 200)) := by
  decide +kernel

theorem pair_1_27 :
    W 1 27 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 1 27 : ℚ) /
      ((16 * 2 ^ (1 : Fin 3).val : ℚ) ^ 27 * 2 ^ 200)) ≤ (cs75 1 27 : ℚ) :=
  pairBound_of_nat 1 27 0x7bb3737d7bbed53267d0bc0b5b6c146621275f4bb483bd3d1986340840e0738f3b62e6b 0x491fa3efe40000000000000000000000000000
    (by decide) weight_1_27 pair_1_27_nat

#print axioms pair_1_27_nat
#print axioms pair_1_27
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
