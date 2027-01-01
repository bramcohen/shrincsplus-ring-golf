import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q24

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_2_24_nat :
    0xe19c930d4431bf3572054192be385edc438c92b4d2fcad6e30c2cb7949adf62dc648237 * pairY fastJointKernel 2 24 ≤
      cs75 2 24 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (2 : Fin 3).val) ^ 24 * 2 ^ 200)) := by
  decide +kernel

theorem pair_2_24 :
    W 2 24 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 2 24 : ℚ) /
      ((16 * 2 ^ (2 : Fin 3).val : ℚ) ^ 24 * 2 ^ 200)) ≤ (cs75 2 24 : ℚ) :=
  pairBound_of_nat 2 24 0xe19c930d4431bf3572054192be385edc438c92b4d2fcad6e30c2cb7949adf62dc648237 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_2_24 pair_2_24_nat

#print axioms pair_2_24_nat
#print axioms pair_2_24
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
