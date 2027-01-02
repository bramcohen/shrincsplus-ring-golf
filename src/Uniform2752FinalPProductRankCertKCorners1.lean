import Uniform2752FinalPProductRankCertKCornersData1
import Uniform2752FinalPProductRankCertKCornerBridge

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false

set_option maxRecDepth 64000

theorem gcornersAtK_1_0 : Gen.cornersAt 1 0 = CK_1_0_0 := by
  decide +kernel

theorem gcornersAtK_1_1 : Gen.cornersAt 1 1 = CK_1_1_0 := by
  decide +kernel

theorem gcornersAtK_1_2 : Gen.cornersAt 1 2 = CK_1_2_0 := by
  decide +kernel

theorem gcornersAtK_1_3 : Gen.cornersAt 1 3 = CK_1_3_0 := by
  decide +kernel

theorem gcornersAtK_1_4 : Gen.cornersAt 1 4 = CK_1_4_0 := by
  decide +kernel

theorem gcornersAtK_1_5 : Gen.cornersAt 1 5 = CK_1_5_0 := by
  decide +kernel

theorem gcornersAtK_1_6 : Gen.cornersAt 1 6 = CK_1_6_0 := by
  decide +kernel

theorem gcornersAtK_1_7 : Gen.cornersAt 1 7 = CK_1_7_0 := by
  decide +kernel

theorem cornersAtK_1_0 : cornersAt 1 0 = CK_1_0_0 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_1_0

theorem cornersAtK_1_1 : cornersAt 1 1 = CK_1_1_0 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_1_1

theorem cornersAtK_1_2 : cornersAt 1 2 = CK_1_2_0 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_1_2

theorem cornersAtK_1_3 : cornersAt 1 3 = CK_1_3_0 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_1_3

theorem cornersAtK_1_4 : cornersAt 1 4 = CK_1_4_0 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_1_4

theorem cornersAtK_1_5 : cornersAt 1 5 = CK_1_5_0 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_1_5

theorem cornersAtK_1_6 : cornersAt 1 6 = CK_1_6_0 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_1_6

theorem cornersAtK_1_7 : cornersAt 1 7 = CK_1_7_0 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_1_7

end Uniform2754.ChainDetailed.Product.RankCert
