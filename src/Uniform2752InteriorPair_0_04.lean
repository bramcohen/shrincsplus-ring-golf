import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q4

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_0_04_nat :
    0x92b7f2f00d4d393e17bc4f2b1d148759cab1ae14488334c62a2e16b4612c8df32a1595850d * pairY fastJointKernel 0 4 ≤
      cs75 0 4 * (0x923f47dfc80000000000000000000000000000 * ((16 * 2 ^ (0 : Fin 3).val) ^ 4 * 2 ^ 200)) := by
  decide +kernel

theorem pair_0_04 :
    W 0 4 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 0 4 : ℚ) /
      ((16 * 2 ^ (0 : Fin 3).val : ℚ) ^ 4 * 2 ^ 200)) ≤ (cs75 0 4 : ℚ) :=
  pairBound_of_nat 0 4 0x92b7f2f00d4d393e17bc4f2b1d148759cab1ae14488334c62a2e16b4612c8df32a1595850d 0x923f47dfc80000000000000000000000000000
    (by decide) weight_0_4 pair_0_04_nat

#print axioms pair_0_04_nat
#print axioms pair_0_04
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
