import Uniform2752FinalPProductRankCertKCornerGen

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): data only, on the light core. Literal corner pieces `CK_5_x_j` of
shape 5 (at most 200 corners each), made by `eval%` from the copy `Gen.cornersAt` of
`Uniform2752FinalPProductRankCertKCornerGen`. Nothing here is assumed: every piece is checked
against the original `cornersAt` in `Uniform2752FinalPProductRankCertKCorners5` (`cornersAtK_5_x`). -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

def PCK_5_0_0 : List Corner := ((Gen.cornersAt 5 0).drop 0).take 190
noncomputable def CK_5_0_0 : List Corner := eval% PCK_5_0_0
def PCK_5_0_1 : List Corner := ((Gen.cornersAt 5 0).drop 190).take 190
noncomputable def CK_5_0_1 : List Corner := eval% PCK_5_0_1
def PCK_5_1_0 : List Corner := ((Gen.cornersAt 5 1).drop 0).take 148
noncomputable def CK_5_1_0 : List Corner := eval% PCK_5_1_0
def PCK_5_1_1 : List Corner := ((Gen.cornersAt 5 1).drop 148).take 148
noncomputable def CK_5_1_1 : List Corner := eval% PCK_5_1_1
def PCK_5_1_2 : List Corner := ((Gen.cornersAt 5 1).drop 296).take 147
noncomputable def CK_5_1_2 : List Corner := eval% PCK_5_1_2
def PCK_5_2_0 : List Corner := ((Gen.cornersAt 5 2).drop 0).take 168
noncomputable def CK_5_2_0 : List Corner := eval% PCK_5_2_0
def PCK_5_2_1 : List Corner := ((Gen.cornersAt 5 2).drop 168).take 168
noncomputable def CK_5_2_1 : List Corner := eval% PCK_5_2_1
def PCK_5_2_2 : List Corner := ((Gen.cornersAt 5 2).drop 336).take 167
noncomputable def CK_5_2_2 : List Corner := eval% PCK_5_2_2
def PCK_5_3_0 : List Corner := ((Gen.cornersAt 5 3).drop 0).take 186
noncomputable def CK_5_3_0 : List Corner := eval% PCK_5_3_0
def PCK_5_3_1 : List Corner := ((Gen.cornersAt 5 3).drop 186).take 186
noncomputable def CK_5_3_1 : List Corner := eval% PCK_5_3_1
def PCK_5_3_2 : List Corner := ((Gen.cornersAt 5 3).drop 372).take 186
noncomputable def CK_5_3_2 : List Corner := eval% PCK_5_3_2
def PCK_5_4_0 : List Corner := ((Gen.cornersAt 5 4).drop 0).take 200
noncomputable def CK_5_4_0 : List Corner := eval% PCK_5_4_0
def PCK_5_4_1 : List Corner := ((Gen.cornersAt 5 4).drop 200).take 200
noncomputable def CK_5_4_1 : List Corner := eval% PCK_5_4_1
def PCK_5_4_2 : List Corner := ((Gen.cornersAt 5 4).drop 400).take 200
noncomputable def CK_5_4_2 : List Corner := eval% PCK_5_4_2
def PCK_5_5_0 : List Corner := ((Gen.cornersAt 5 5).drop 0).take 159
noncomputable def CK_5_5_0 : List Corner := eval% PCK_5_5_0
def PCK_5_5_1 : List Corner := ((Gen.cornersAt 5 5).drop 159).take 159
noncomputable def CK_5_5_1 : List Corner := eval% PCK_5_5_1
def PCK_5_5_2 : List Corner := ((Gen.cornersAt 5 5).drop 318).take 159
noncomputable def CK_5_5_2 : List Corner := eval% PCK_5_5_2
def PCK_5_5_3 : List Corner := ((Gen.cornersAt 5 5).drop 477).take 158
noncomputable def CK_5_5_3 : List Corner := eval% PCK_5_5_3
def PCK_5_6_0 : List Corner := ((Gen.cornersAt 5 6).drop 0).take 162
noncomputable def CK_5_6_0 : List Corner := eval% PCK_5_6_0
def PCK_5_6_1 : List Corner := ((Gen.cornersAt 5 6).drop 162).take 162
noncomputable def CK_5_6_1 : List Corner := eval% PCK_5_6_1
def PCK_5_6_2 : List Corner := ((Gen.cornersAt 5 6).drop 324).take 162
noncomputable def CK_5_6_2 : List Corner := eval% PCK_5_6_2
def PCK_5_6_3 : List Corner := ((Gen.cornersAt 5 6).drop 486).take 162
noncomputable def CK_5_6_3 : List Corner := eval% PCK_5_6_3
def PCK_5_7_0 : List Corner := ((Gen.cornersAt 5 7).drop 0).take 162
noncomputable def CK_5_7_0 : List Corner := eval% PCK_5_7_0
def PCK_5_7_1 : List Corner := ((Gen.cornersAt 5 7).drop 162).take 162
noncomputable def CK_5_7_1 : List Corner := eval% PCK_5_7_1
def PCK_5_7_2 : List Corner := ((Gen.cornersAt 5 7).drop 324).take 162
noncomputable def CK_5_7_2 : List Corner := eval% PCK_5_7_2
def PCK_5_7_3 : List Corner := ((Gen.cornersAt 5 7).drop 486).take 162
noncomputable def CK_5_7_3 : List Corner := eval% PCK_5_7_3
def PCK_5_8_0 : List Corner := ((Gen.cornersAt 5 8).drop 0).take 166
noncomputable def CK_5_8_0 : List Corner := eval% PCK_5_8_0
def PCK_5_8_1 : List Corner := ((Gen.cornersAt 5 8).drop 166).take 166
noncomputable def CK_5_8_1 : List Corner := eval% PCK_5_8_1
def PCK_5_8_2 : List Corner := ((Gen.cornersAt 5 8).drop 332).take 166
noncomputable def CK_5_8_2 : List Corner := eval% PCK_5_8_2
def PCK_5_8_3 : List Corner := ((Gen.cornersAt 5 8).drop 498).take 166
noncomputable def CK_5_8_3 : List Corner := eval% PCK_5_8_3

end Uniform2754.ChainDetailed.Product.RankCert
