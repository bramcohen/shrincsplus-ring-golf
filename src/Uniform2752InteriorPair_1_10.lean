import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q10

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_1_10_nat :
    0xb38d9da35f532f6031f29888be7b978a7005e1f2abafc1d4b9e322f81a472d1fa31dfb2119 * pairY fastJointKernel 1 10 ≤
      cs75 1 10 * (0x491fa3efe40000000000000000000000000000 * ((16 * 2 ^ (1 : Fin 3).val) ^ 10 * 2 ^ 200)) := by
  decide +kernel

theorem pair_1_10 :
    W 1 10 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 1 10 : ℚ) /
      ((16 * 2 ^ (1 : Fin 3).val : ℚ) ^ 10 * 2 ^ 200)) ≤ (cs75 1 10 : ℚ) :=
  pairBound_of_nat 1 10 0xb38d9da35f532f6031f29888be7b978a7005e1f2abafc1d4b9e322f81a472d1fa31dfb2119 0x491fa3efe40000000000000000000000000000
    (by decide) weight_1_10 pair_1_10_nat

#print axioms pair_1_10_nat
#print axioms pair_1_10
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
