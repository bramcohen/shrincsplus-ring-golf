import Uniform2752FinalPProductRankCertKCornersData0
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
def PSK_0_0 : List StoreK :=
 (([(PCK_0_0_0), (PCK_0_1_0), (PCK_0_2_0), (PCK_0_3_0), (PCK_0_4_0), (PCK_0_5_0), (PCK_0_6_0), (PCK_0_7_0), (PCK_0_8_0)].scanl
   (fun s c => c.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 1816)) (Int.ofNat (2 ^ (16 * 1816))) 0 0 0 8) s) (initK 0 0 0 8)).drop 1).map (decS 120 1816 129)
noncomputable def SK_0_0 : List StoreK := eval% PSK_0_0
end Uniform2754.ChainDetailed.Product.RankCert
