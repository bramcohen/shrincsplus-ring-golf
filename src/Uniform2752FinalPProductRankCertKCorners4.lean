import Uniform2752FinalPProductRankCertKCornersData4
import Uniform2752FinalPProductRankCertKCornerBridge

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false

set_option maxRecDepth 64000

theorem gcornersAtK_4_0 : Gen.cornersAt 4 0 = CK_4_0_0 ++ CK_4_0_1 ++ CK_4_0_2 ++ CK_4_0_3 := by
  decide +kernel

theorem gcornersAtK_4_1 : Gen.cornersAt 4 1 = CK_4_1_0 ++ CK_4_1_1 ++ CK_4_1_2 ++ CK_4_1_3 := by
  decide +kernel

theorem gcornersAtK_4_2 : Gen.cornersAt 4 2 = CK_4_2_0 ++ CK_4_2_1 ++ CK_4_2_2 ++ CK_4_2_3 := by
  decide +kernel

theorem gcornersAtK_4_3 : Gen.cornersAt 4 3 = CK_4_3_0 ++ CK_4_3_1 ++ CK_4_3_2 ++ CK_4_3_3 ++ CK_4_3_4 := by
  decide +kernel

theorem gcornersAtK_4_4 : Gen.cornersAt 4 4 = CK_4_4_0 ++ CK_4_4_1 ++ CK_4_4_2 ++ CK_4_4_3 ++ CK_4_4_4 := by
  decide +kernel

theorem gcornersAtK_4_5 : Gen.cornersAt 4 5 = CK_4_5_0 ++ CK_4_5_1 ++ CK_4_5_2 ++ CK_4_5_3 ++ CK_4_5_4 := by
  decide +kernel

theorem gcornersAtK_4_6 : Gen.cornersAt 4 6 = CK_4_6_0 ++ CK_4_6_1 ++ CK_4_6_2 ++ CK_4_6_3 ++ CK_4_6_4 := by
  decide +kernel

theorem gcornersAtK_4_7 : Gen.cornersAt 4 7 = CK_4_7_0 ++ CK_4_7_1 ++ CK_4_7_2 ++ CK_4_7_3 ++ CK_4_7_4 := by
  decide +kernel

theorem gcornersAtK_4_8 : Gen.cornersAt 4 8 = CK_4_8_0 ++ CK_4_8_1 ++ CK_4_8_2 ++ CK_4_8_3 := by
  decide +kernel

theorem gcornersAtK_4_9 : Gen.cornersAt 4 9 = CK_4_9_0 ++ CK_4_9_1 ++ CK_4_9_2 ++ CK_4_9_3 ++ CK_4_9_4 := by
  decide +kernel

theorem cornersAtK_4_0 : cornersAt 4 0 = CK_4_0_0 ++ CK_4_0_1 ++ CK_4_0_2 ++ CK_4_0_3 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_4_0

theorem cornersAtK_4_1 : cornersAt 4 1 = CK_4_1_0 ++ CK_4_1_1 ++ CK_4_1_2 ++ CK_4_1_3 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_4_1

theorem cornersAtK_4_2 : cornersAt 4 2 = CK_4_2_0 ++ CK_4_2_1 ++ CK_4_2_2 ++ CK_4_2_3 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_4_2

theorem cornersAtK_4_3 : cornersAt 4 3 = CK_4_3_0 ++ CK_4_3_1 ++ CK_4_3_2 ++ CK_4_3_3 ++ CK_4_3_4 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_4_3

theorem cornersAtK_4_4 : cornersAt 4 4 = CK_4_4_0 ++ CK_4_4_1 ++ CK_4_4_2 ++ CK_4_4_3 ++ CK_4_4_4 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_4_4

theorem cornersAtK_4_5 : cornersAt 4 5 = CK_4_5_0 ++ CK_4_5_1 ++ CK_4_5_2 ++ CK_4_5_3 ++ CK_4_5_4 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_4_5

theorem cornersAtK_4_6 : cornersAt 4 6 = CK_4_6_0 ++ CK_4_6_1 ++ CK_4_6_2 ++ CK_4_6_3 ++ CK_4_6_4 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_4_6

theorem cornersAtK_4_7 : cornersAt 4 7 = CK_4_7_0 ++ CK_4_7_1 ++ CK_4_7_2 ++ CK_4_7_3 ++ CK_4_7_4 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_4_7

theorem cornersAtK_4_8 : cornersAt 4 8 = CK_4_8_0 ++ CK_4_8_1 ++ CK_4_8_2 ++ CK_4_8_3 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_4_8

theorem cornersAtK_4_9 : cornersAt 4 9 = CK_4_9_0 ++ CK_4_9_1 ++ CK_4_9_2 ++ CK_4_9_3 ++ CK_4_9_4 := by
  rw [← cornersAt_eq_gen]
  exact gcornersAtK_4_9

end Uniform2754.ChainDetailed.Product.RankCert
