import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q11

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_1_11_nat :
    0xb388d3cb922214eb6ef5d67bd47911c83812ee181722c938045af167c7043451639cc1a98f * pairY fastJointKernel 1 11 ≤
      cs75 1 11 * (0x491fa3efe40000000000000000000000000000 * ((16 * 2 ^ (1 : Fin 3).val) ^ 11 * 2 ^ 200)) := by
  decide +kernel

theorem pair_1_11 :
    W 1 11 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 1 11 : ℚ) /
      ((16 * 2 ^ (1 : Fin 3).val : ℚ) ^ 11 * 2 ^ 200)) ≤ (cs75 1 11 : ℚ) :=
  pairBound_of_nat 1 11 0xb388d3cb922214eb6ef5d67bd47911c83812ee181722c938045af167c7043451639cc1a98f 0x491fa3efe40000000000000000000000000000
    (by decide) weight_1_11 pair_1_11_nat

#print axioms pair_1_11_nat
#print axioms pair_1_11
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
