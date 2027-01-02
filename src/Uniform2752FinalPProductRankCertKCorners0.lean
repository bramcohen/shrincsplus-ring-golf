import Uniform2752FinalPProductRankCertKCornerBridge
import Uniform2752FinalPProductRankCertKCornersCheck0

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): `cornersAt 0 x = CK_0_x_0 ++ CK_0_x_1 ++ ⋯` for
`x = 0..8` (`cornersAtK_0_x`), from the light evaluations of `Uniform2752FinalPProductRankCertKCornersCheck0` through
`cornersAt_eq_gen`. Shared by every packed slice certificate of shape 0. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

theorem cornersAtK_0_0 : cornersAt 0 0 = CK_0_0_0 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_0_0
#print axioms cornersAtK_0_0

theorem cornersAtK_0_1 : cornersAt 0 1 = CK_0_1_0 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_0_1
#print axioms cornersAtK_0_1

theorem cornersAtK_0_2 : cornersAt 0 2 = CK_0_2_0 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_0_2
#print axioms cornersAtK_0_2

theorem cornersAtK_0_3 : cornersAt 0 3 = CK_0_3_0 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_0_3
#print axioms cornersAtK_0_3

theorem cornersAtK_0_4 : cornersAt 0 4 = CK_0_4_0 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_0_4
#print axioms cornersAtK_0_4

theorem cornersAtK_0_5 : cornersAt 0 5 = CK_0_5_0 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_0_5
#print axioms cornersAtK_0_5

theorem cornersAtK_0_6 : cornersAt 0 6 = CK_0_6_0 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_0_6
#print axioms cornersAtK_0_6

theorem cornersAtK_0_7 : cornersAt 0 7 = CK_0_7_0 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_0_7
#print axioms cornersAtK_0_7

theorem cornersAtK_0_8 : cornersAt 0 8 = CK_0_8_0 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_0_8
#print axioms cornersAtK_0_8


end Uniform2754.ChainDetailed.Product.RankCert
