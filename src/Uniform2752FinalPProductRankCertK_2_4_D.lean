import Uniform2752FinalPProductRankCertKFastStep
import Uniform2752FinalPProductRankCertKCornersData2
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
def PSK_2_4 : List StoreK :=
 (([(PCK_2_0_0), (PCK_2_1_0), (PCK_2_2_0), (PCK_2_3_0), (PCK_2_4_0), (PCK_2_5_0), (PCK_2_6_0), (PCK_2_7_0)].scanl
   (fun s c => c.foldl (stepKF 128 2792 2 4 0 4) s) (initK 2 4 0 4)).drop 1).map (decS 128 2792 129)
open FastLit in
noncomputable def SK_2_4 : List StoreK := eval% PSK_2_4
end Uniform2754.ChainDetailed.Product.RankCert
