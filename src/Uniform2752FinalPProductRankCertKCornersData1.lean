import Uniform2752FinalPProductRankCertKCornerGen

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): data only, on the light core. Literal corner pieces `CK_1_x_j` of
shape 1, made by `eval%` from the copy `Gen.cornersAt` of `Uniform2752FinalPProductRankCertKCornerGen`. Nothing here is
assumed: `Uniform2752FinalPProductRankCertKCornersCheck1` evaluates `Gen.cornersAt 1 x` against them and
`Uniform2752FinalPProductRankCertKCorners1` transports that to `cornersAt`. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

def PCK_1_0_0 : List Corner := ((Gen.cornersAt 1 0).drop 0).take 331
noncomputable def CK_1_0_0 : List Corner := eval% PCK_1_0_0
def PCK_1_1_0 : List Corner := ((Gen.cornersAt 1 1).drop 0).take 376
noncomputable def CK_1_1_0 : List Corner := eval% PCK_1_1_0
def PCK_1_2_0 : List Corner := ((Gen.cornersAt 1 2).drop 0).take 425
noncomputable def CK_1_2_0 : List Corner := eval% PCK_1_2_0
def PCK_1_3_0 : List Corner := ((Gen.cornersAt 1 3).drop 0).take 454
noncomputable def CK_1_3_0 : List Corner := eval% PCK_1_3_0
def PCK_1_4_0 : List Corner := ((Gen.cornersAt 1 4).drop 0).take 464
noncomputable def CK_1_4_0 : List Corner := eval% PCK_1_4_0
def PCK_1_5_0 : List Corner := ((Gen.cornersAt 1 5).drop 0).take 454
noncomputable def CK_1_5_0 : List Corner := eval% PCK_1_5_0
def PCK_1_6_0 : List Corner := ((Gen.cornersAt 1 6).drop 0).take 429
noncomputable def CK_1_6_0 : List Corner := eval% PCK_1_6_0
def PCK_1_7_0 : List Corner := ((Gen.cornersAt 1 7).drop 0).take 449
noncomputable def CK_1_7_0 : List Corner := eval% PCK_1_7_0

end Uniform2754.ChainDetailed.Product.RankCert
