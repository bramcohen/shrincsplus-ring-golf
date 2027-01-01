import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q14

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_1_14_nat :
    0x6d62de737a0ecaea9322350a24e914b4be46cc1c5982dfdcb2a6364a71664de207614d5c59 * pairY fastJointKernel 1 14 ≤
      cs75 1 14 * (0x491fa3efe40000000000000000000000000000 * ((16 * 2 ^ (1 : Fin 3).val) ^ 14 * 2 ^ 200)) := by
  decide +kernel

theorem pair_1_14 :
    W 1 14 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 1 14 : ℚ) /
      ((16 * 2 ^ (1 : Fin 3).val : ℚ) ^ 14 * 2 ^ 200)) ≤ (cs75 1 14 : ℚ) :=
  pairBound_of_nat 1 14 0x6d62de737a0ecaea9322350a24e914b4be46cc1c5982dfdcb2a6364a71664de207614d5c59 0x491fa3efe40000000000000000000000000000
    (by decide) weight_1_14 pair_1_14_nat

#print axioms pair_1_14_nat
#print axioms pair_1_14
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
