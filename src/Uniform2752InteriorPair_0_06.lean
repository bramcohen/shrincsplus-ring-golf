import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q6

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_0_06_nat :
    0x1e85d22fa01b2ce30821627499262e56f17d19d40f274cedc398229fe7910b422349203e3c9 * pairY fastJointKernel 0 6 ≤
      cs75 0 6 * (0x923f47dfc80000000000000000000000000000 * ((16 * 2 ^ (0 : Fin 3).val) ^ 6 * 2 ^ 200)) := by
  decide +kernel

theorem pair_0_06 :
    W 0 6 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 0 6 : ℚ) /
      ((16 * 2 ^ (0 : Fin 3).val : ℚ) ^ 6 * 2 ^ 200)) ≤ (cs75 0 6 : ℚ) :=
  pairBound_of_nat 0 6 0x1e85d22fa01b2ce30821627499262e56f17d19d40f274cedc398229fe7910b422349203e3c9 0x923f47dfc80000000000000000000000000000
    (by decide) weight_0_6 pair_0_06_nat

#print axioms pair_0_06_nat
#print axioms pair_0_06
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
