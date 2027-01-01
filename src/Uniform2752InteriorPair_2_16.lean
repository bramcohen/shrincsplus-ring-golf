import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q16

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_2_16_nat :
    0x70e21c9564be5467d7198ca11275eaee590a2616a6474cfe77b780c18f521c7321e0f7d51 * pairY fastJointKernel 2 16 ≤
      cs75 2 16 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (2 : Fin 3).val) ^ 16 * 2 ^ 200)) := by
  decide +kernel

theorem pair_2_16 :
    W 2 16 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 2 16 : ℚ) /
      ((16 * 2 ^ (2 : Fin 3).val : ℚ) ^ 16 * 2 ^ 200)) ≤ (cs75 2 16 : ℚ) :=
  pairBound_of_nat 2 16 0x70e21c9564be5467d7198ca11275eaee590a2616a6474cfe77b780c18f521c7321e0f7d51 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_2_16 pair_2_16_nat

#print axioms pair_2_16_nat
#print axioms pair_2_16
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
