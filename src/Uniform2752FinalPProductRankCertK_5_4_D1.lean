import Uniform2752FinalPProductRankCertKFastStep
import Uniform2752FinalPProductRankCertKCornersData5

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): data only. `SK_5_4_1` is the list of packed states (stored decoded, see
`encS`) after corner runs 18..29 (chunk 1 of 2) of the 30 corner runs of the packed certificate for
`checkShapeSlice 5 4 0 4`, made a literal by one `eval%` of a scan (computed with `stepKF`, written with `FastLit`). Nothing here is assumed:
each entry is used only through the kernel-checked equalities `foldK_5_4_r`. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

def PSK_5_4_1 : List StoreK :=
  (([(PCK_5_0_0), (PCK_5_0_1), (PCK_5_1_0), (PCK_5_1_1), (PCK_5_1_2), (PCK_5_2_0), (PCK_5_2_1), (PCK_5_2_2), (PCK_5_3_0), (PCK_5_3_1), (PCK_5_3_2), (PCK_5_4_0), (PCK_5_4_1), (PCK_5_4_2), (PCK_5_5_0), (PCK_5_5_1), (PCK_5_5_2), (PCK_5_5_3), (PCK_5_6_0), (PCK_5_6_1), (PCK_5_6_2), (PCK_5_6_3), (PCK_5_7_0), (PCK_5_7_1), (PCK_5_7_2), (PCK_5_7_3), (PCK_5_8_0), (PCK_5_8_1), (PCK_5_8_2), (PCK_5_8_3)].scanl
    (fun s c => c.foldl (stepKF 160 3048 5 4 0 4) s) (initK 5 4 0 4)).drop 19).map (decS 160 3048 129)
open FastLit in
noncomputable def SK_5_4_1 : List StoreK := eval% PSK_5_4_1

end Uniform2754.ChainDetailed.Product.RankCert
