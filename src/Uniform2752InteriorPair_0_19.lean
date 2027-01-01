import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q19

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_0_19_nat :
    0x1ca4b5e5c1e9b31fbf836dbc2ec30e97fbb85cf8ab92598fb9ba15fa7abe6b494d1e1c8b69 * pairY fastJointKernel 0 19 ≤
      cs75 0 19 * (0x923f47dfc80000000000000000000000000000 * ((16 * 2 ^ (0 : Fin 3).val) ^ 19 * 2 ^ 200)) := by
  decide +kernel

theorem pair_0_19 :
    W 0 19 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 0 19 : ℚ) /
      ((16 * 2 ^ (0 : Fin 3).val : ℚ) ^ 19 * 2 ^ 200)) ≤ (cs75 0 19 : ℚ) :=
  pairBound_of_nat 0 19 0x1ca4b5e5c1e9b31fbf836dbc2ec30e97fbb85cf8ab92598fb9ba15fa7abe6b494d1e1c8b69 0x923f47dfc80000000000000000000000000000
    (by decide) weight_0_19 pair_0_19_nat

#print axioms pair_0_19_nat
#print axioms pair_0_19
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
