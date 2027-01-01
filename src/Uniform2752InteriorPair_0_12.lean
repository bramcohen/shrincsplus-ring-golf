import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q12

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_0_12_nat :
    0x2daf64d05743003d364b5bf3e9573779eef93b2522df72b69d51025c970a8709f4dcda930f1 * pairY fastJointKernel 0 12 ≤
      cs75 0 12 * (0x923f47dfc80000000000000000000000000000 * ((16 * 2 ^ (0 : Fin 3).val) ^ 12 * 2 ^ 200)) := by
  decide +kernel

theorem pair_0_12 :
    W 0 12 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 0 12 : ℚ) /
      ((16 * 2 ^ (0 : Fin 3).val : ℚ) ^ 12 * 2 ^ 200)) ≤ (cs75 0 12 : ℚ) :=
  pairBound_of_nat 0 12 0x2daf64d05743003d364b5bf3e9573779eef93b2522df72b69d51025c970a8709f4dcda930f1 0x923f47dfc80000000000000000000000000000
    (by decide) weight_0_12 pair_0_12_nat

#print axioms pair_0_12_nat
#print axioms pair_0_12
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
