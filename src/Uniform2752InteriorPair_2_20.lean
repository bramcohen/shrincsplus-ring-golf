import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q20

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_2_20_nat :
    0xec5685042094f3e1401eb8d7580eb5435563b05501b6d7cd5aca4f0e0ae2204fa3b66b99 * pairY fastJointKernel 2 20 ≤
      cs75 2 20 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (2 : Fin 3).val) ^ 20 * 2 ^ 200)) := by
  decide +kernel

theorem pair_2_20 :
    W 2 20 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 2 20 : ℚ) /
      ((16 * 2 ^ (2 : Fin 3).val : ℚ) ^ 20 * 2 ^ 200)) ≤ (cs75 2 20 : ℚ) :=
  pairBound_of_nat 2 20 0xec5685042094f3e1401eb8d7580eb5435563b05501b6d7cd5aca4f0e0ae2204fa3b66b99 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_2_20 pair_2_20_nat

#print axioms pair_2_20_nat
#print axioms pair_2_20
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
