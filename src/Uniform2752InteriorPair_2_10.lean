import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q10

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_2_10_nat :
    0x15ac940a47974be28ef6873b0e20eb8adde3e76ed9930799ad2fcc68118fd96aab98db7ee9 * pairY fastJointKernel 2 10 ≤
      cs75 2 10 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (2 : Fin 3).val) ^ 10 * 2 ^ 200)) := by
  decide +kernel

theorem pair_2_10 :
    W 2 10 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 2 10 : ℚ) /
      ((16 * 2 ^ (2 : Fin 3).val : ℚ) ^ 10 * 2 ^ 200)) ≤ (cs75 2 10 : ℚ) :=
  pairBound_of_nat 2 10 0x15ac940a47974be28ef6873b0e20eb8adde3e76ed9930799ad2fcc68118fd96aab98db7ee9 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_2_10 pair_2_10_nat

#print axioms pair_2_10_nat
#print axioms pair_2_10
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
