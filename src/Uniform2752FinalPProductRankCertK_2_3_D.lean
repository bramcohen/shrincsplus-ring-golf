import Uniform2752FinalPProductRankCertKFastStep
import Uniform2752FinalPProductRankCertKCornersData2
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
def PSK_2_3 : List StoreK :=
 (([(PCK_2_0_0), (PCK_2_1_0), (PCK_2_2_0), (PCK_2_3_0), (PCK_2_4_0), (PCK_2_5_0), (PCK_2_6_0), (PCK_2_7_0)].scanl
   (fun s c => c.foldl (stepKF 128 2568 2 3 0 5) s) (initK 2 3 0 5)).drop 1).map (decS 128 2568 129)
open FastLit in
noncomputable def SK_2_3 : List StoreK := eval% PSK_2_3
end Uniform2754.ChainDetailed.Product.RankCert
