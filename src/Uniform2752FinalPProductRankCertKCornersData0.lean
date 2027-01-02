import Uniform2752FinalPProductRankCertKCornerGen

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): data only, on the light core. Literal corner pieces `CK_0_x_j` of
shape 0 (at most 700 corners each), made by `eval%` from the copy `Gen.cornersAt` of
`Uniform2752FinalPProductRankCertKCornerGen`. Nothing here is assumed: every piece is checked
against the original `cornersAt` in `Uniform2752FinalPProductRankCertKCorners0` (`cornersAtK_0_x`). -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

def PCK_0_0_0 : List Corner := ((Gen.cornersAt 0 0).drop 0).take 552
noncomputable def CK_0_0_0 : List Corner := eval% PCK_0_0_0
def PCK_0_1_0 : List Corner := ((Gen.cornersAt 0 1).drop 0).take 609
noncomputable def CK_0_1_0 : List Corner := eval% PCK_0_1_0
def PCK_0_2_0 : List Corner := ((Gen.cornersAt 0 2).drop 0).take 629
noncomputable def CK_0_2_0 : List Corner := eval% PCK_0_2_0
def PCK_0_3_0 : List Corner := ((Gen.cornersAt 0 3).drop 0).take 626
noncomputable def CK_0_3_0 : List Corner := eval% PCK_0_3_0
def PCK_0_4_0 : List Corner := ((Gen.cornersAt 0 4).drop 0).take 626
noncomputable def CK_0_4_0 : List Corner := eval% PCK_0_4_0
def PCK_0_5_0 : List Corner := ((Gen.cornersAt 0 5).drop 0).take 598
noncomputable def CK_0_5_0 : List Corner := eval% PCK_0_5_0
def PCK_0_6_0 : List Corner := ((Gen.cornersAt 0 6).drop 0).take 562
noncomputable def CK_0_6_0 : List Corner := eval% PCK_0_6_0
def PCK_0_7_0 : List Corner := ((Gen.cornersAt 0 7).drop 0).take 543
noncomputable def CK_0_7_0 : List Corner := eval% PCK_0_7_0
def PCK_0_8_0 : List Corner := ((Gen.cornersAt 0 8).drop 0).take 523
noncomputable def CK_0_8_0 : List Corner := eval% PCK_0_8_0

end Uniform2754.ChainDetailed.Product.RankCert
