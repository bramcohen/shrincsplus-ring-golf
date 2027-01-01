import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q5

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_1_05_nat :
    0x21bb4e3ad86bd62ca0c565826bd9c379694644aa924198b746c48eb2ab9ce822e8c602e489 * pairY fastJointKernel 1 5 ≤
      cs75 1 5 * (0x491fa3efe40000000000000000000000000000 * ((16 * 2 ^ (1 : Fin 3).val) ^ 5 * 2 ^ 200)) := by
  decide +kernel

theorem pair_1_05 :
    W 1 5 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 1 5 : ℚ) /
      ((16 * 2 ^ (1 : Fin 3).val : ℚ) ^ 5 * 2 ^ 200)) ≤ (cs75 1 5 : ℚ) :=
  pairBound_of_nat 1 5 0x21bb4e3ad86bd62ca0c565826bd9c379694644aa924198b746c48eb2ab9ce822e8c602e489 0x491fa3efe40000000000000000000000000000
    (by decide) weight_1_5 pair_1_05_nat

#print axioms pair_1_05_nat
#print axioms pair_1_05
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
