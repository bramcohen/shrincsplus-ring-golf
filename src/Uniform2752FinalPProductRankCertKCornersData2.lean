import Uniform2752FinalPProductRankCertKCornerGen

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): data only, on the light core. Literal corner pieces `CK_2_x_j` of
shape 2, made by `eval%` from the copy `Gen.cornersAt` of `Uniform2752FinalPProductRankCertKCornerGen`. Nothing here is
assumed: `Uniform2752FinalPProductRankCertKCornersCheck2` evaluates `Gen.cornersAt 2 x` against them and
`Uniform2752FinalPProductRankCertKCorners2` transports that to `cornersAt`. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

def PCK_2_0_0 : List Corner := ((Gen.cornersAt 2 0).drop 0).take 331
noncomputable def CK_2_0_0 : List Corner := eval% PCK_2_0_0
def PCK_2_1_0 : List Corner := ((Gen.cornersAt 2 1).drop 0).take 376
noncomputable def CK_2_1_0 : List Corner := eval% PCK_2_1_0
def PCK_2_2_0 : List Corner := ((Gen.cornersAt 2 2).drop 0).take 425
noncomputable def CK_2_2_0 : List Corner := eval% PCK_2_2_0
def PCK_2_3_0 : List Corner := ((Gen.cornersAt 2 3).drop 0).take 454
noncomputable def CK_2_3_0 : List Corner := eval% PCK_2_3_0
def PCK_2_4_0 : List Corner := ((Gen.cornersAt 2 4).drop 0).take 464
noncomputable def CK_2_4_0 : List Corner := eval% PCK_2_4_0
def PCK_2_5_0 : List Corner := ((Gen.cornersAt 2 5).drop 0).take 454
noncomputable def CK_2_5_0 : List Corner := eval% PCK_2_5_0
def PCK_2_6_0 : List Corner := ((Gen.cornersAt 2 6).drop 0).take 429
noncomputable def CK_2_6_0 : List Corner := eval% PCK_2_6_0
def PCK_2_7_0 : List Corner := ((Gen.cornersAt 2 7).drop 0).take 449
noncomputable def CK_2_7_0 : List Corner := eval% PCK_2_7_0

end Uniform2754.ChainDetailed.Product.RankCert
