import Uniform2752FinalPProductRankCertKFastStep
import Uniform2752FinalPProductRankCertKCornersData4
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
def PSK_4_4_2 : List StoreK :=
 (([(PCK_4_0_0), (PCK_4_0_1), (PCK_4_0_2), (PCK_4_0_3), (PCK_4_1_0), (PCK_4_1_1), (PCK_4_1_2), (PCK_4_1_3), (PCK_4_2_0), (PCK_4_2_1), (PCK_4_2_2), (PCK_4_2_3), (PCK_4_3_0), (PCK_4_3_1), (PCK_4_3_2), (PCK_4_3_3), (PCK_4_3_4), (PCK_4_4_0), (PCK_4_4_1), (PCK_4_4_2), (PCK_4_4_3), (PCK_4_4_4), (PCK_4_5_0), (PCK_4_5_1), (PCK_4_5_2), (PCK_4_5_3), (PCK_4_5_4), (PCK_4_6_0), (PCK_4_6_1), (PCK_4_6_2), (PCK_4_6_3), (PCK_4_6_4), (PCK_4_7_0), (PCK_4_7_1), (PCK_4_7_2), (PCK_4_7_3), (PCK_4_7_4), (PCK_4_8_0), (PCK_4_8_1), (PCK_4_8_2), (PCK_4_8_3), (PCK_4_9_0), (PCK_4_9_1), (PCK_4_9_2), (PCK_4_9_3), (PCK_4_9_4)].scanl
   (fun s c => c.foldl (stepKF 152 3048 4 4 0 4) s) (initK 4 4 0 4)).drop 37).map (decS 152 3048 129)
open FastLit in
noncomputable def SK_4_4_2 : List StoreK := eval% PSK_4_4_2
end Uniform2754.ChainDetailed.Product.RankCert
