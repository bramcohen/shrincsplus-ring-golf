import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q4

/-! Timed probe module for `(k = 2, q = 4)` (`cs75 2 4 = 2`) evaluating
`fastJointKernel = Dated.kernel (supplyOf jointLedgers)` in the kernel. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

set_option profiler true in
theorem pair_2_04_nat :
    0xdf859916e67fe9c952c18970f8f594d4b929b6fac5f5a374dec546d023cb6be534990b2d *
      pairY fastJointKernel 2 4 ≤
    cs75 2 4 * (0x923f47dfc80000000000000000000000000000 * ((16 * 2 ^ (2 : Fin 3).val) ^ 4 * 2 ^ 200)) := by
  decide +kernel

theorem pair_2_04 :
    W 2 4 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 2 4 : ℚ) /
      ((16 * 2 ^ (2 : Fin 3).val : ℚ) ^ 4 * 2 ^ 200)) ≤ (cs75 2 4 : ℚ) :=
  pairBound_of_nat 2 4
    0xdf859916e67fe9c952c18970f8f594d4b929b6fac5f5a374dec546d023cb6be534990b2d
    0x923f47dfc80000000000000000000000000000
    (by decide) weight_2_4 pair_2_04_nat

#print axioms pair_2_04_nat
#print axioms pair_2_04
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
