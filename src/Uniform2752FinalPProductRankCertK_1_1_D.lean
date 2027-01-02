import Uniform2752FinalPProductRankCertKFastStep
import Uniform2752FinalPProductRankCertKCornersData1

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): data only. `SK_1_1` is the list of packed states (stored decoded, see
`encS`) after each of the 8 corner runs of the packed certificate for
`checkShapeSlice 1 1 0 7`, made a literal by one `eval%` of a scan (computed with `stepKF`, written with `FastLit`). Nothing here is assumed:
each entry is used only through the kernel-checked equalities `foldK_1_1_r`. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

def PSK_1_1 : List StoreK :=
  (([(PCK_1_0_0), (PCK_1_1_0), (PCK_1_2_0), (PCK_1_3_0), (PCK_1_4_0), (PCK_1_5_0), (PCK_1_6_0), (PCK_1_7_0)].scanl
    (fun s c => c.foldl (stepKF 120 2120 1 1 0 7) s) (initK 1 1 0 7)).drop 1).map (decS 120 2120 129)
open FastLit in
noncomputable def SK_1_1 : List StoreK := eval% PSK_1_1

end Uniform2754.ChainDetailed.Product.RankCert
