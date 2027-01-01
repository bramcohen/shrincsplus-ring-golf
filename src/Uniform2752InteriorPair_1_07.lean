import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q7

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_1_07_nat :
    0x6128b85d2583ca64c359061b03de17bf526d0f13430140260d905befcd0fd3be22affcd805 * pairY fastJointKernel 1 7 ≤
      cs75 1 7 * (0x491fa3efe40000000000000000000000000000 * ((16 * 2 ^ (1 : Fin 3).val) ^ 7 * 2 ^ 200)) := by
  decide +kernel

theorem pair_1_07 :
    W 1 7 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 1 7 : ℚ) /
      ((16 * 2 ^ (1 : Fin 3).val : ℚ) ^ 7 * 2 ^ 200)) ≤ (cs75 1 7 : ℚ) :=
  pairBound_of_nat 1 7 0x6128b85d2583ca64c359061b03de17bf526d0f13430140260d905befcd0fd3be22affcd805 0x491fa3efe40000000000000000000000000000
    (by decide) weight_1_7 pair_1_07_nat

#print axioms pair_1_07_nat
#print axioms pair_1_07
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
