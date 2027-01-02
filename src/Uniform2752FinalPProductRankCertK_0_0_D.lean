import Uniform2752FinalPProductRankCertKCornersData0

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): data only. `SK_0_0` is the list of packed states (stored decoded, see
`encS`) after each of the 9 corner runs of the packed certificate for
`checkShapeSlice 0 0 0 8`, made a literal by one `eval%` of a scan. Nothing here is assumed:
each entry is used only through the kernel-checked equalities `foldK_0_0_r`. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

def PSK_0_0 : List StoreK :=
  (([(PCK_0_0_0), (PCK_0_1_0), (PCK_0_2_0), (PCK_0_3_0), (PCK_0_4_0), (PCK_0_5_0), (PCK_0_6_0), (PCK_0_7_0), (PCK_0_8_0)].scanl
    (fun s c => c.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 1816)) (Int.ofNat (2 ^ (16 * 1816))) 0 0 0 8) s) (initK 0 0 0 8)).drop 1).map (decS 120 1816 129)
noncomputable def SK_0_0 : List StoreK := eval% PSK_0_0

end Uniform2754.ChainDetailed.Product.RankCert
