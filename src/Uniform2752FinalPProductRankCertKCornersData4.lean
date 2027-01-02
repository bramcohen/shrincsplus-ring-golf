import Uniform2752FinalPProductRankCertKCornerGen

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): data only, on the light core. Literal corner pieces `CK_4_x_j` of
shape 4 (at most 200 corners each), made by `eval%` from the copy `Gen.cornersAt` of
`Uniform2752FinalPProductRankCertKCornerGen`. Nothing here is assumed: every piece is checked
against the original `cornersAt` in `Uniform2752FinalPProductRankCertKCorners4` and `...4b`. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

def PCK_4_0_0 : List Corner := ((Gen.cornersAt 4 0).drop 0).take 151
noncomputable def CK_4_0_0 : List Corner := eval% PCK_4_0_0
def PCK_4_0_1 : List Corner := ((Gen.cornersAt 4 0).drop 151).take 151
noncomputable def CK_4_0_1 : List Corner := eval% PCK_4_0_1
def PCK_4_0_2 : List Corner := ((Gen.cornersAt 4 0).drop 302).take 151
noncomputable def CK_4_0_2 : List Corner := eval% PCK_4_0_2
def PCK_4_0_3 : List Corner := ((Gen.cornersAt 4 0).drop 453).take 150
noncomputable def CK_4_0_3 : List Corner := eval% PCK_4_0_3
def PCK_4_1_0 : List Corner := ((Gen.cornersAt 4 1).drop 0).take 171
noncomputable def CK_4_1_0 : List Corner := eval% PCK_4_1_0
def PCK_4_1_1 : List Corner := ((Gen.cornersAt 4 1).drop 171).take 170
noncomputable def CK_4_1_1 : List Corner := eval% PCK_4_1_1
def PCK_4_1_2 : List Corner := ((Gen.cornersAt 4 1).drop 341).take 170
noncomputable def CK_4_1_2 : List Corner := eval% PCK_4_1_2
def PCK_4_1_3 : List Corner := ((Gen.cornersAt 4 1).drop 511).take 170
noncomputable def CK_4_1_3 : List Corner := eval% PCK_4_1_3
def PCK_4_2_0 : List Corner := ((Gen.cornersAt 4 2).drop 0).take 188
noncomputable def CK_4_2_0 : List Corner := eval% PCK_4_2_0
def PCK_4_2_1 : List Corner := ((Gen.cornersAt 4 2).drop 188).take 188
noncomputable def CK_4_2_1 : List Corner := eval% PCK_4_2_1
def PCK_4_2_2 : List Corner := ((Gen.cornersAt 4 2).drop 376).take 188
noncomputable def CK_4_2_2 : List Corner := eval% PCK_4_2_2
def PCK_4_2_3 : List Corner := ((Gen.cornersAt 4 2).drop 564).take 187
noncomputable def CK_4_2_3 : List Corner := eval% PCK_4_2_3
def PCK_4_3_0 : List Corner := ((Gen.cornersAt 4 3).drop 0).take 163
noncomputable def CK_4_3_0 : List Corner := eval% PCK_4_3_0
def PCK_4_3_1 : List Corner := ((Gen.cornersAt 4 3).drop 163).take 163
noncomputable def CK_4_3_1 : List Corner := eval% PCK_4_3_1
def PCK_4_3_2 : List Corner := ((Gen.cornersAt 4 3).drop 326).take 162
noncomputable def CK_4_3_2 : List Corner := eval% PCK_4_3_2
def PCK_4_3_3 : List Corner := ((Gen.cornersAt 4 3).drop 488).take 162
noncomputable def CK_4_3_3 : List Corner := eval% PCK_4_3_3
def PCK_4_3_4 : List Corner := ((Gen.cornersAt 4 3).drop 650).take 162
noncomputable def CK_4_3_4 : List Corner := eval% PCK_4_3_4
def PCK_4_4_0 : List Corner := ((Gen.cornersAt 4 4).drop 0).take 173
noncomputable def CK_4_4_0 : List Corner := eval% PCK_4_4_0
def PCK_4_4_1 : List Corner := ((Gen.cornersAt 4 4).drop 173).take 173
noncomputable def CK_4_4_1 : List Corner := eval% PCK_4_4_1
def PCK_4_4_2 : List Corner := ((Gen.cornersAt 4 4).drop 346).take 173
noncomputable def CK_4_4_2 : List Corner := eval% PCK_4_4_2
def PCK_4_4_3 : List Corner := ((Gen.cornersAt 4 4).drop 519).take 172
noncomputable def CK_4_4_3 : List Corner := eval% PCK_4_4_3
def PCK_4_4_4 : List Corner := ((Gen.cornersAt 4 4).drop 691).take 172
noncomputable def CK_4_4_4 : List Corner := eval% PCK_4_4_4
def PCK_4_5_0 : List Corner := ((Gen.cornersAt 4 5).drop 0).take 170
noncomputable def CK_4_5_0 : List Corner := eval% PCK_4_5_0
def PCK_4_5_1 : List Corner := ((Gen.cornersAt 4 5).drop 170).take 170
noncomputable def CK_4_5_1 : List Corner := eval% PCK_4_5_1
def PCK_4_5_2 : List Corner := ((Gen.cornersAt 4 5).drop 340).take 170
noncomputable def CK_4_5_2 : List Corner := eval% PCK_4_5_2
def PCK_4_5_3 : List Corner := ((Gen.cornersAt 4 5).drop 510).take 170
noncomputable def CK_4_5_3 : List Corner := eval% PCK_4_5_3
def PCK_4_5_4 : List Corner := ((Gen.cornersAt 4 5).drop 680).take 169
noncomputable def CK_4_5_4 : List Corner := eval% PCK_4_5_4
def PCK_4_6_0 : List Corner := ((Gen.cornersAt 4 6).drop 0).take 169
noncomputable def CK_4_6_0 : List Corner := eval% PCK_4_6_0
def PCK_4_6_1 : List Corner := ((Gen.cornersAt 4 6).drop 169).take 168
noncomputable def CK_4_6_1 : List Corner := eval% PCK_4_6_1
def PCK_4_6_2 : List Corner := ((Gen.cornersAt 4 6).drop 337).take 168
noncomputable def CK_4_6_2 : List Corner := eval% PCK_4_6_2
def PCK_4_6_3 : List Corner := ((Gen.cornersAt 4 6).drop 505).take 168
noncomputable def CK_4_6_3 : List Corner := eval% PCK_4_6_3
def PCK_4_6_4 : List Corner := ((Gen.cornersAt 4 6).drop 673).take 168
noncomputable def CK_4_6_4 : List Corner := eval% PCK_4_6_4
def PCK_4_7_0 : List Corner := ((Gen.cornersAt 4 7).drop 0).take 168
noncomputable def CK_4_7_0 : List Corner := eval% PCK_4_7_0
def PCK_4_7_1 : List Corner := ((Gen.cornersAt 4 7).drop 168).take 168
noncomputable def CK_4_7_1 : List Corner := eval% PCK_4_7_1
def PCK_4_7_2 : List Corner := ((Gen.cornersAt 4 7).drop 336).take 168
noncomputable def CK_4_7_2 : List Corner := eval% PCK_4_7_2
def PCK_4_7_3 : List Corner := ((Gen.cornersAt 4 7).drop 504).take 168
noncomputable def CK_4_7_3 : List Corner := eval% PCK_4_7_3
def PCK_4_7_4 : List Corner := ((Gen.cornersAt 4 7).drop 672).take 168
noncomputable def CK_4_7_4 : List Corner := eval% PCK_4_7_4
def PCK_4_8_0 : List Corner := ((Gen.cornersAt 4 8).drop 0).take 194
noncomputable def CK_4_8_0 : List Corner := eval% PCK_4_8_0
def PCK_4_8_1 : List Corner := ((Gen.cornersAt 4 8).drop 194).take 194
noncomputable def CK_4_8_1 : List Corner := eval% PCK_4_8_1
def PCK_4_8_2 : List Corner := ((Gen.cornersAt 4 8).drop 388).take 193
noncomputable def CK_4_8_2 : List Corner := eval% PCK_4_8_2
def PCK_4_8_3 : List Corner := ((Gen.cornersAt 4 8).drop 581).take 193
noncomputable def CK_4_8_3 : List Corner := eval% PCK_4_8_3
def PCK_4_9_0 : List Corner := ((Gen.cornersAt 4 9).drop 0).take 167
noncomputable def CK_4_9_0 : List Corner := eval% PCK_4_9_0
def PCK_4_9_1 : List Corner := ((Gen.cornersAt 4 9).drop 167).take 167
noncomputable def CK_4_9_1 : List Corner := eval% PCK_4_9_1
def PCK_4_9_2 : List Corner := ((Gen.cornersAt 4 9).drop 334).take 167
noncomputable def CK_4_9_2 : List Corner := eval% PCK_4_9_2
def PCK_4_9_3 : List Corner := ((Gen.cornersAt 4 9).drop 501).take 166
noncomputable def CK_4_9_3 : List Corner := eval% PCK_4_9_3
def PCK_4_9_4 : List Corner := ((Gen.cornersAt 4 9).drop 667).take 166
noncomputable def CK_4_9_4 : List Corner := eval% PCK_4_9_4

end Uniform2754.ChainDetailed.Product.RankCert
