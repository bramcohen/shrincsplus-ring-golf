import Uniform2752FinalPProductRankCertKFastStep
import Uniform2752FinalPProductRankCertKCornersData2

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): data only. `SK_2_2` is the list of packed states (stored decoded, see
`encS`) after each of the 8 corner runs of the packed certificate for
`checkShapeSlice 2 2 0 6`, made a literal by one `eval%` of a scan (computed with `stepKF`, written with `FastLit`). Nothing here is assumed:
each entry is used only through the kernel-checked equalities `foldK_2_2_r`. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

def PSK_2_2 : List StoreK :=
  (([(PCK_2_0_0), (PCK_2_1_0), (PCK_2_2_0), (PCK_2_3_0), (PCK_2_4_0), (PCK_2_5_0), (PCK_2_6_0), (PCK_2_7_0)].scanl
    (fun s c => c.foldl (stepKF 120 2344 2 2 0 6) s) (initK 2 2 0 6)).drop 1).map (decS 120 2344 129)
open FastLit in
noncomputable def SK_2_2 : List StoreK := eval% PSK_2_2

end Uniform2754.ChainDetailed.Product.RankCert
