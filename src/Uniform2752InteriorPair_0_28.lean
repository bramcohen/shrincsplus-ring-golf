import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q28

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_0_28_nat :
    0x2e84a2fb5638fc2e4b4364b0b844751e43b87393ddf3546ce5dedf12073923f4d43b9b7 * pairY fastJointKernel 0 28 ≤
      cs75 0 28 * (0x923f47dfc80000000000000000000000000000 * ((16 * 2 ^ (0 : Fin 3).val) ^ 28 * 2 ^ 200)) := by
  decide +kernel

theorem pair_0_28 :
    W 0 28 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 0 28 : ℚ) /
      ((16 * 2 ^ (0 : Fin 3).val : ℚ) ^ 28 * 2 ^ 200)) ≤ (cs75 0 28 : ℚ) :=
  pairBound_of_nat 0 28 0x2e84a2fb5638fc2e4b4364b0b844751e43b87393ddf3546ce5dedf12073923f4d43b9b7 0x923f47dfc80000000000000000000000000000
    (by decide) weight_0_28 pair_0_28_nat

#print axioms pair_0_28_nat
#print axioms pair_0_28
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
