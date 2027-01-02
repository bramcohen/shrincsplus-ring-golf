import Uniform2752FinalPProductRankCertKCornerBridge
import Uniform2752FinalPProductRankCertKCornersCheck2

/-! Statement and proofs; built by the lead before landing.

`cornersAt 2 x = CK_2_x_0 ++ ⋯` for `x = 0..7` (`cornersAtK_2_x`), from the light evaluations of
`Uniform2752FinalPProductRankCertKCornersCheck2` through `cornersAt_eq_gen`. Shared by every packed slice certificate of
shape 2. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

theorem cornersAtK_2_0 : cornersAt 2 0 = CK_2_0_0 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_2_0

theorem cornersAtK_2_1 : cornersAt 2 1 = CK_2_1_0 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_2_1

theorem cornersAtK_2_2 : cornersAt 2 2 = CK_2_2_0 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_2_2

theorem cornersAtK_2_3 : cornersAt 2 3 = CK_2_3_0 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_2_3

theorem cornersAtK_2_4 : cornersAt 2 4 = CK_2_4_0 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_2_4

theorem cornersAtK_2_5 : cornersAt 2 5 = CK_2_5_0 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_2_5

theorem cornersAtK_2_6 : cornersAt 2 6 = CK_2_6_0 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_2_6

theorem cornersAtK_2_7 : cornersAt 2 7 = CK_2_7_0 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_2_7


end Uniform2754.ChainDetailed.Product.RankCert
