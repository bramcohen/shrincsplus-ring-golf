import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q23

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_2_23_nat :
    0x79e1daf3fb52bdd754dd4d119fc9ce18acfa070a5645a161d313cc17031362b593cab1b * pairY fastJointKernel 2 23 ≤
      cs75 2 23 * (0x491fa3efe40000000000000000000000000000 * ((16 * 2 ^ (2 : Fin 3).val) ^ 23 * 2 ^ 200)) := by
  decide +kernel

theorem pair_2_23 :
    W 2 23 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 2 23 : ℚ) /
      ((16 * 2 ^ (2 : Fin 3).val : ℚ) ^ 23 * 2 ^ 200)) ≤ (cs75 2 23 : ℚ) :=
  pairBound_of_nat 2 23 0x79e1daf3fb52bdd754dd4d119fc9ce18acfa070a5645a161d313cc17031362b593cab1b 0x491fa3efe40000000000000000000000000000
    (by decide) weight_2_23 pair_2_23_nat

#print axioms pair_2_23_nat
#print axioms pair_2_23
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
