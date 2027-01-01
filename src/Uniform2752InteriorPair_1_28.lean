import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q28

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_1_28_nat :
    0x184bdd11206ca343bcf2c24ab015e6de0b6781911382ede289198001bfa64984c076c5b * pairY fastJointKernel 1 28 ≤
      cs75 1 28 * (0x248fd1f7f20000000000000000000000000000 * ((16 * 2 ^ (1 : Fin 3).val) ^ 28 * 2 ^ 200)) := by
  decide +kernel

theorem pair_1_28 :
    W 1 28 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 1 28 : ℚ) /
      ((16 * 2 ^ (1 : Fin 3).val : ℚ) ^ 28 * 2 ^ 200)) ≤ (cs75 1 28 : ℚ) :=
  pairBound_of_nat 1 28 0x184bdd11206ca343bcf2c24ab015e6de0b6781911382ede289198001bfa64984c076c5b 0x248fd1f7f20000000000000000000000000000
    (by decide) weight_1_28 pair_1_28_nat

#print axioms pair_1_28_nat
#print axioms pair_1_28
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
