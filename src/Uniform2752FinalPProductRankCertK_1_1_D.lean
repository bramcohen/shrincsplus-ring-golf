import Uniform2752FinalPProductRankCertKFastStep
import Uniform2752FinalPProductRankCertKCornersData1
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
def PSK_1_1 : List StoreK :=
 (([(PCK_1_0_0), (PCK_1_1_0), (PCK_1_2_0), (PCK_1_3_0), (PCK_1_4_0), (PCK_1_5_0), (PCK_1_6_0), (PCK_1_7_0)].scanl
   (fun s c => c.foldl (stepKF 120 2120 1 1 0 7) s) (initK 1 1 0 7)).drop 1).map (decS 120 2120 129)
open FastLit in
noncomputable def SK_1_1 : List StoreK := eval% PSK_1_1
end Uniform2754.ChainDetailed.Product.RankCert
