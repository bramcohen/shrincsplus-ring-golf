import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q11

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_0_11_nat :
    0xdb70ea71d404cc2bcf7c5b09758a4219370b1ea71790552a80da014c2c00805f3e71e600ff * pairY fastJointKernel 0 11 ≤
      cs75 0 11 * (0x248fd1f7f20000000000000000000000000000 * ((16 * 2 ^ (0 : Fin 3).val) ^ 11 * 2 ^ 200)) := by
  decide +kernel

theorem pair_0_11 :
    W 0 11 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 0 11 : ℚ) /
      ((16 * 2 ^ (0 : Fin 3).val : ℚ) ^ 11 * 2 ^ 200)) ≤ (cs75 0 11 : ℚ) :=
  pairBound_of_nat 0 11 0xdb70ea71d404cc2bcf7c5b09758a4219370b1ea71790552a80da014c2c00805f3e71e600ff 0x248fd1f7f20000000000000000000000000000
    (by decide) weight_0_11 pair_0_11_nat

#print axioms pair_0_11_nat
#print axioms pair_0_11
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
