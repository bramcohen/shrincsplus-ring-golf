import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q4

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_1_04_nat :
    0xf558c44b2d74fcff47fa2627e526af2cdca6f85c4098cba4b6c54e267709871ab96cf36bd * pairY fastJointKernel 1 4 ≤
      cs75 1 4 * (0x491fa3efe40000000000000000000000000000 * ((16 * 2 ^ (1 : Fin 3).val) ^ 4 * 2 ^ 200)) := by
  decide +kernel

theorem pair_1_04 :
    W 1 4 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 1 4 : ℚ) /
      ((16 * 2 ^ (1 : Fin 3).val : ℚ) ^ 4 * 2 ^ 200)) ≤ (cs75 1 4 : ℚ) :=
  pairBound_of_nat 1 4 0xf558c44b2d74fcff47fa2627e526af2cdca6f85c4098cba4b6c54e267709871ab96cf36bd 0x491fa3efe40000000000000000000000000000
    (by decide) weight_1_4 pair_1_04_nat

#print axioms pair_1_04_nat
#print axioms pair_1_04
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
