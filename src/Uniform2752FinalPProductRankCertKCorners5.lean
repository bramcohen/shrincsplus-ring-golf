import Uniform2752FinalPProductRankCertKCornersData5
import Uniform2752FinalPProductRankCertKCornerBridge

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false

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

theorem cornersAtK_5_0 : cornersAt 5 0 = CK_5_0_0 ++ CK_5_0_1 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_5_0

theorem cornersAtK_5_1 : cornersAt 5 1 = CK_5_1_0 ++ CK_5_1_1 ++ CK_5_1_2 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_5_1

theorem cornersAtK_5_2 : cornersAt 5 2 = CK_5_2_0 ++ CK_5_2_1 ++ CK_5_2_2 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_5_2

theorem cornersAtK_5_3 : cornersAt 5 3 = CK_5_3_0 ++ CK_5_3_1 ++ CK_5_3_2 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_5_3

theorem cornersAtK_5_4 : cornersAt 5 4 = CK_5_4_0 ++ CK_5_4_1 ++ CK_5_4_2 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_5_4

theorem cornersAtK_5_5 : cornersAt 5 5 = CK_5_5_0 ++ CK_5_5_1 ++ CK_5_5_2 ++ CK_5_5_3 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_5_5

theorem cornersAtK_5_6 : cornersAt 5 6 = CK_5_6_0 ++ CK_5_6_1 ++ CK_5_6_2 ++ CK_5_6_3 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_5_6

theorem cornersAtK_5_7 : cornersAt 5 7 = CK_5_7_0 ++ CK_5_7_1 ++ CK_5_7_2 ++ CK_5_7_3 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_5_7

theorem cornersAtK_5_8 : cornersAt 5 8 = CK_5_8_0 ++ CK_5_8_1 ++ CK_5_8_2 ++ CK_5_8_3 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_5_8

end Uniform2754.ChainDetailed.Product.RankCert
