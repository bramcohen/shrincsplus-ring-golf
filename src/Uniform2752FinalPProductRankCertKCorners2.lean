import Uniform2752FinalPProductRankCertKCornersData2
import Uniform2752FinalPProductRankCertKCornerBridge

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false

set_option maxRecDepth 64000

theorem gcornersAtK_2_0 : Gen.cornersAt 2 0 = CK_2_0_0 := by
  decide +kernel

theorem gcornersAtK_2_1 : Gen.cornersAt 2 1 = CK_2_1_0 := by
  decide +kernel

theorem gcornersAtK_2_2 : Gen.cornersAt 2 2 = CK_2_2_0 := by
  decide +kernel

theorem gcornersAtK_2_3 : Gen.cornersAt 2 3 = CK_2_3_0 := by
  decide +kernel

theorem gcornersAtK_2_4 : Gen.cornersAt 2 4 = CK_2_4_0 := by
  decide +kernel

theorem gcornersAtK_2_5 : Gen.cornersAt 2 5 = CK_2_5_0 := by
  decide +kernel

theorem gcornersAtK_2_6 : Gen.cornersAt 2 6 = CK_2_6_0 := by
  decide +kernel

theorem gcornersAtK_2_7 : Gen.cornersAt 2 7 = CK_2_7_0 := by
  decide +kernel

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
