import Uniform2752FinalPProductRankCertKFastStep
import Uniform2752FinalPProductRankCertKCornersData4

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): data only. `SK_4_3_2` is the list of packed states (stored decoded, see
`encS`) after corner runs 36..45 (chunk 2 of 3) of the 46 corner runs of the packed certificate for
`checkShapeSlice 4 3 0 5`, made a literal by one `eval%` of a scan (computed with `stepKF`, written with `FastLit`). Nothing here is assumed:
each entry is used only through the kernel-checked equalities `foldK_4_3_r`. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

def PSK_4_3_2 : List StoreK :=
  (([(PCK_4_0_0), (PCK_4_0_1), (PCK_4_0_2), (PCK_4_0_3), (PCK_4_1_0), (PCK_4_1_1), (PCK_4_1_2), (PCK_4_1_3), (PCK_4_2_0), (PCK_4_2_1), (PCK_4_2_2), (PCK_4_2_3), (PCK_4_3_0), (PCK_4_3_1), (PCK_4_3_2), (PCK_4_3_3), (PCK_4_3_4), (PCK_4_4_0), (PCK_4_4_1), (PCK_4_4_2), (PCK_4_4_3), (PCK_4_4_4), (PCK_4_5_0), (PCK_4_5_1), (PCK_4_5_2), (PCK_4_5_3), (PCK_4_5_4), (PCK_4_6_0), (PCK_4_6_1), (PCK_4_6_2), (PCK_4_6_3), (PCK_4_6_4), (PCK_4_7_0), (PCK_4_7_1), (PCK_4_7_2), (PCK_4_7_3), (PCK_4_7_4), (PCK_4_8_0), (PCK_4_8_1), (PCK_4_8_2), (PCK_4_8_3), (PCK_4_9_0), (PCK_4_9_1), (PCK_4_9_2), (PCK_4_9_3), (PCK_4_9_4)].scanl
    (fun s c => c.foldl (stepKF 152 2824 4 3 0 5) s) (initK 4 3 0 5)).drop 37).map (decS 152 2824 129)
open FastLit in
noncomputable def SK_4_3_2 : List StoreK := eval% PSK_4_3_2

end Uniform2754.ChainDetailed.Product.RankCert
