import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q24

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_0_24_nat :
    0x11e886ac4ae5c5c6404f25dee659e977dc12465ad3b452337e02efa3b150153dcdc8e8ca9 * pairY fastJointKernel 0 24 ≤
      cs75 0 24 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (0 : Fin 3).val) ^ 24 * 2 ^ 200)) := by
  decide +kernel

theorem pair_0_24 :
    W 0 24 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 0 24 : ℚ) /
      ((16 * 2 ^ (0 : Fin 3).val : ℚ) ^ 24 * 2 ^ 200)) ≤ (cs75 0 24 : ℚ) :=
  pairBound_of_nat 0 24 0x11e886ac4ae5c5c6404f25dee659e977dc12465ad3b452337e02efa3b150153dcdc8e8ca9 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_0_24 pair_0_24_nat

#print axioms pair_0_24_nat
#print axioms pair_0_24
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
