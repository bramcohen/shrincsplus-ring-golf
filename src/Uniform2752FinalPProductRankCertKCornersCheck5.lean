import Uniform2752FinalPProductRankCertKCornersData5

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart), on the light core: `Gen.cornersAt 5 x = CK_5_x_0 ++ CK_5_x_1 ++ ⋯`
for `x = 0..8` (`gcornersAtK_5_x`, one kernel evaluation each) against the literal pieces of
`Uniform2752FinalPProductRankCertKCornersData5`. Transported to `cornersAt` in
`Uniform2752FinalPProductRankCertKCorners5`. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

theorem gcornersAtK_5_0 : Gen.cornersAt 5 0 = CK_5_0_0 ++ CK_5_0_1 := by
  decide +kernel

theorem gcornersAtK_5_1 : Gen.cornersAt 5 1 = CK_5_1_0 ++ CK_5_1_1 ++ CK_5_1_2 := by
  decide +kernel

theorem gcornersAtK_5_2 : Gen.cornersAt 5 2 = CK_5_2_0 ++ CK_5_2_1 ++ CK_5_2_2 := by
  decide +kernel

theorem gcornersAtK_5_3 : Gen.cornersAt 5 3 = CK_5_3_0 ++ CK_5_3_1 ++ CK_5_3_2 := by
  decide +kernel

theorem gcornersAtK_5_4 : Gen.cornersAt 5 4 = CK_5_4_0 ++ CK_5_4_1 ++ CK_5_4_2 := by
  decide +kernel

theorem gcornersAtK_5_5 : Gen.cornersAt 5 5 = CK_5_5_0 ++ CK_5_5_1 ++ CK_5_5_2 ++ CK_5_5_3 := by
  decide +kernel

theorem gcornersAtK_5_6 : Gen.cornersAt 5 6 = CK_5_6_0 ++ CK_5_6_1 ++ CK_5_6_2 ++ CK_5_6_3 := by
  decide +kernel

theorem gcornersAtK_5_7 : Gen.cornersAt 5 7 = CK_5_7_0 ++ CK_5_7_1 ++ CK_5_7_2 ++ CK_5_7_3 := by
  decide +kernel

theorem gcornersAtK_5_8 : Gen.cornersAt 5 8 = CK_5_8_0 ++ CK_5_8_1 ++ CK_5_8_2 ++ CK_5_8_3 := by
  decide +kernel


end Uniform2754.ChainDetailed.Product.RankCert
