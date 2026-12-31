import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell6_16Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `6_16`. -/
def valT_6_16 (b k' : ℕ) : ℕ :=
  if natLeBool (b + 1) 12 then
    if natLeBool 6 b then
      if natLeBool 9 b then
        if natLeBool 10 b then
          if natLeBool 11 b then
            if natLeBool (k' + 1) 7 then
              if natLeBool 3 k' then
                if natLeBool 5 k' then
                  if natLeBool 6 k' then
                    0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    0x10000000000000000000000000000000000000000000000000000000000000
                else
                  if natLeBool 4 k' then
                    0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    0x330d49082aff26a0734c0e69578bc92742574ba156b1f91521e94a8da24b4
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x1325bbc0e0da584b7d0f8bcabf3fd06c4fc1de5f674a58a7dcf614454d714
                  else
                    0xb655641bc6b65e3ca54c79a5fb05cf9ccdf0f4af1c5107965bd7c86dfd5
                else
                  0x8f1ffe6955c64ccc3710102b4e6b7f4aa13bf2e4cb213441d78b9c382
            else 0
          else
            if natLeBool (k' + 1) 7 then
              if natLeBool 3 k' then
                if natLeBool 5 k' then
                  if natLeBool 6 k' then
                    0x1cf6ef575a14dbb46d25cc47a9060af143077c0be1a3209f2e40205c635f
                  else
                    0xedc4550ebd72673f0a84f0001d1252fe398d21d03a61d053dd6d48e70dc
                else
                  if natLeBool 4 k' then
                    0x6a532cd13be4e65e28828f8224617f66abbba972096166dd105ffe9f9f9
                  else
                    0x24a60d663d8538cb2d6cb337618bca512b3bbdf3c883e794fb062a9691e
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x6b350681ac2d0b87e70995d64cace2ef1382a3ba835c0e1ca284cc7c1b
                  else
                    0x226edad08f1ac6f7a6d8b421a9a4c541507dae5b9f4a1427a7d080037
                else
                  0x4e2593b0630d8670c66be0e73eed955102695eaca272dac8d329e4
            else 0
        else
          if natLeBool (k' + 1) 7 then
            if natLeBool 3 k' then
              if natLeBool 5 k' then
                if natLeBool 6 k' then
                  0xaf58bfd61e2c1b84f4fa7e349945393c2550b13d633fb62bf5928b699
                else
                  0x555a0a4d87bd378d9721e6872c47de621c83970f1900eb93602d89508
              else
                if natLeBool 4 k' then
                  0x23ac88b7d84bb949f6fe68910e0ec8fc06a12980754726f081e5dd812
                else
                  0xb31f13ee7871c029644a3d2d6c306ca5f18c6e9ab68728e4c3478bdd
            else
              if natLeBool 1 k' then
                if natLeBool 2 k' then
                  0x1c69b85cd7be48c1f4a44a1d2c6c567452d57dd2c7435006b64bd286
                else
                  0x87d447ffb1cd042762ee73459774fb3ab1184b1be97d54aab0fbc7
              else
                0x11524ddca0946374ccc3a548631a23f1f92c672133fcbe2b70cf
          else 0
      else
        if natLeBool 7 b then
          if natLeBool 8 b then
            if natLeBool (k' + 1) 7 then
              if natLeBool 3 k' then
                if natLeBool 5 k' then
                  if natLeBool 6 k' then
                    0x3084f1034f14c76592c99e04f50e3803e05749f654b306276732ec5
                  else
                    0x174d324b880278d165d0e846b827dd05831ff10e89e48d09c229fbd
                else
                  if natLeBool 4 k' then
                    0x9973d694178949ff32924fe0d25aaad23afa7bd61b7b219b10a739
                  else
                    0x2f4afaa5164544fc94c0edcd30c855e0823f680d74171cfe26fef5
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x75a69056a6bb3d13519fa251a8b0e1edf0614473be1a86e0b7cb2
                  else
                    0x22ea6afad73dc325a6c0d2e6dc9c9a7fbbb8ab773cce99ac43d0
                else
                  0x4616e54e19799561a7d80ab1948327524706b741525ab4026
            else 0
          else
            if natLeBool (k' + 1) 7 then
              if natLeBool 3 k' then
                if natLeBool 5 k' then
                  if natLeBool 6 k' then
                    0xc6ce78a781c73715001a3da7a7870b30a36e5e09d96402e0f20a
                  else
                    0x5ed95e6cc75dceb5b0bb1355ccfe6e9ecb618ec3d094e533c1cb
                else
                  if natLeBool 4 k' then
                    0x26a7f89b8ff2de3043c6885c12f5379c98974e744352856fe80c
                  else
                    0xbb3e14080ea39e6939d89cc215366fc55f7031824e81e973bdc
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x1be43f1a69d3b5fa6a9bb1205048a25ff03ae50c89963470024
                  else
                    0x84343a73c041ed9f3ae94b36c02565df720b281ed67c2310c
                else
                  0x117821637fc9f4810cf0ae871a84fa2cde6374c06a49353
            else 0
        else
          if natLeBool (k' + 1) 7 then
            if natLeBool 3 k' then
              if natLeBool 5 k' then
                if natLeBool 6 k' then
                  0x2fdba441bd2cddc944f3e289008a4c66db281841c5edc1c8ee
                else
                  0x16bfd96e0fc211cab8f71544b107d7389567e9659f0a83224a
              else
                if natLeBool 4 k' then
                  0x93bdd637c7176d193d0e76ffb94218c1b790dc70eec8b03cb
                else
                  0x2c87d54566dc489423ae1360221365a775a304a8a14f0fc55
            else
              if natLeBool 1 k' then
                if natLeBool 2 k' then
                  0x69d72f5767b79e1723a7d1e6222e42c2e184c0ae150d787a
                else
                  0x1f597574dccf6193a0f56a9f3d427c1d88d2af6d7b9dd95
              else
                0x4236391a96d67c6e14a7e9ef1f75038d257128cbcc3f
          else 0
    else
      if natLeBool 3 b then
        if natLeBool 4 b then
          if natLeBool 5 b then
            if natLeBool (k' + 1) 7 then
              if natLeBool 3 k' then
                if natLeBool 5 k' then
                  if natLeBool 6 k' then
                    0xb5d0b3f990e98bbc2e73b5e0a9d44808cf3eaaa9522dd2a
                  else
                    0x56663a41ce492009b3b78fed9666bf4814dbf09956e5be7
                else
                  if natLeBool 4 k' then
                    0x230ec96089f03528c8407867a4a93fb7ecb948546ce042c
                  else
                    0xa903c2c96b87fdf3d4d187012abd7289bbdf13213654ee
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x191a3004c025daa3504fe47566dafb069f5d7985dbfacd
                  else
                    0x76f59687ef7e0a99f29b0be638078d9dc23e8b114fc3
                else
                  0xfb3b5d67052e86e5770b4348b2c3d6ece709ebc6c
            else 0
          else
            if natLeBool (k' + 1) 7 then
              if natLeBool 3 k' then
                if natLeBool 5 k' then
                  if natLeBool 6 k' then
                    0x2b1fee4391fcc2a9473b7564705ab293f79fa8a7fb9bb
                  else
                    0x147e31875e42120ea071c15c82e093f4946e04f5dca0c
                else
                  if natLeBool 4 k' then
                    0x850b7651503dfdce4dd7e35a42c3f9645785da820009
                  else
                    0x2816c77eab83e5de664fd6dcd694c8f72c6044de4c41
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x5f456b2bcd0f63024417312477c99f453a7a11ae065
                  else
                    0x1c36a37ba99b9d3db6bf6aa4b0549c1de70a770684
                else
                  0x3b9575ad8094f069f64368da98d0857cf4804d6
            else 0
        else
          if natLeBool (k' + 1) 7 then
            if natLeBool 3 k' then
              if natLeBool 5 k' then
                if natLeBool 6 k' then
                  0xa3aa9fd135058d03772906c55737a5161b91db3f89
                else
                  0x4dcba3d139d60d16428c42b5507aabf09449ef7eda
              else
                if natLeBool 4 k' then
                  0x1f93c9c99a5af37e7ebe8876c9489684bbb896845a
                else
                  0x98539685cc606ddc7da95d33384b1fee8df3fb968
            else
              if natLeBool 1 k' then
                if natLeBool 2 k' then
                  0x16a6ddbb7edfa9f45f2e85ad7b2f9e8970380251a
                else
                  0x6b125d05f25a915f4d67475e8d4017925fb0de1
              else
                0xe21d8a8a36d45ccd2c9d72fcfc91fad94307
          else 0
      else
        if natLeBool 1 b then
          if natLeBool 2 b then
            if natLeBool (k' + 1) 7 then
              if natLeBool 3 k' then
                if natLeBool 5 k' then
                  if natLeBool 6 k' then
                    0x26e3eefd6a25a2944dacf3320550c1c597dfa88c
                  else
                    0x127dec0bdf0c7259326b903a4add9304ec229bf1
                else
                  if natLeBool 4 k' then
                    0x7823f5b4670af9f3978d78e06970e50931f77dd
                  else
                    0x243e1a31ec6370537b55d55c13f5b944ca5b1c5
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x564f6c5c47e5966218994a5beb2470e8384516
                  else
                    0x196df3884cab5163c34cd6c4ddb1fc272ff86
                else
                  0x35ad4ca056ae1ec8605ea7fb34bf5de1f0
            else 0
          else
            if natLeBool (k' + 1) 7 then
              if natLeBool 3 k' then
                if natLeBool 5 k' then
                  if natLeBool 6 k' then
                    0x979c415dfba58ebbe34855478a179c73255b7
                  else
                    0x4821e612f203e59f56054fb843710f831ad43
                else
                  if natLeBool 4 k' then
                    0x1d5f099081f396d51199161e462d5717054aa
                  else
                    0x8ee694a5324d1b74c26ff4ca1d36854a206e
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x159b755d784075974d6e76b3b2c85e65e383
                  else
                    0x32b4ed647d36f726a4c4294508c20b7de0
                else
                  0x0
            else 0
        else
          if natLeBool (k' + 1) 7 then
            if natLeBool 3 k' then
              if natLeBool 5 k' then
                if natLeBool 6 k' then
                  0x23bd9e62ce76c985b64fdd8f9d746d50bb8
                else
                  0x10aeb0542af987aab87f4f7bbb381fbb272
              else
                if natLeBool 4 k' then
                  0x693f0fbc6314294721dccbfcf87d20ec2e
                else
                  0x1df7250eb98bff4495145176bb61e41642
            else
              if natLeBool 1 k' then
                if natLeBool 2 k' then
                  0x3b72e48239881a53250cc01a4025065c6
                else
                  0x73fc230f0b351df178f19beff0d2178
              else
                0x0
          else 0
  else 0

theorem seed_ok_6_16 :
    ((List.range (6 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (6 - k')) (valT_6_16 11 k')) = true := by
  decide +kernel

theorem blk0_ok_6_16 :
    checkBlockStep fullLow 6 16 0 (valT_6_16 0) (valT_6_16 1) = true := by
  decide +kernel

theorem blk1_ok_6_16 :
    checkBlockStep fullLow 6 16 1 (valT_6_16 1) (valT_6_16 2) = true := by
  decide +kernel

theorem blk2_ok_6_16 :
    checkBlockStep fullLow 6 16 2 (valT_6_16 2) (valT_6_16 3) = true := by
  decide +kernel

theorem blk3_ok_6_16 :
    checkBlockStep fullLow 6 16 3 (valT_6_16 3) (valT_6_16 4) = true := by
  decide +kernel

theorem blk4_ok_6_16 :
    checkBlockStep fullLow 6 16 4 (valT_6_16 4) (valT_6_16 5) = true := by
  decide +kernel

theorem blk5_ok_6_16 :
    checkBlockStep fullLow 6 16 5 (valT_6_16 5) (valT_6_16 6) = true := by
  decide +kernel

theorem blk6_ok_6_16 :
    checkBlockStep fullLow 6 16 6 (valT_6_16 6) (valT_6_16 7) = true := by
  decide +kernel

theorem blk7_ok_6_16 :
    checkBlockStep fullLow 6 16 7 (valT_6_16 7) (valT_6_16 8) = true := by
  decide +kernel

theorem blk8_ok_6_16 :
    checkBlockStep fullLow 6 16 8 (valT_6_16 8) (valT_6_16 9) = true := by
  decide +kernel

theorem blk9_ok_6_16 :
    checkBlockStep fullLow 6 16 9 (valT_6_16 9) (valT_6_16 10) = true := by
  decide +kernel

theorem blk10_ok_6_16 :
    checkBlockStep fullLow 6 16 10 (valT_6_16 10) (valT_6_16 11) = true := by
  decide +kernel

theorem blk_all_ok_6_16 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 6 16 b (valT_6_16 b) (valT_6_16 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_6_16
  · exact blk1_ok_6_16
  · exact blk2_ok_6_16
  · exact blk3_ok_6_16
  · exact blk4_ok_6_16
  · exact blk5_ok_6_16
  · exact blk6_ok_6_16
  · exact blk7_ok_6_16
  · exact blk8_ok_6_16
  · exact blk9_ok_6_16
  · exact blk10_ok_6_16

theorem root_ok_6_16 :
    ((List.range (6 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_6_16 0 k') ((fun _ => 0) k') else true) = true := by
  decide +kernel

theorem rad_ok_6_16 :
    checkCellRadii fullLow 6 16 valT_6_16 Cell6_16.rad6_16 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(6, 16)`. -/
theorem cellScalar_ok_6_16 :
    checkCellScalar fullLow 6 16 valT_6_16 (fun _ => 0) Cell6_16.rad6_16 = true :=
  cellScalar_of_parts seed_ok_6_16 blk_all_ok_6_16 root_ok_6_16 rad_ok_6_16

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell6_16.rad6_16` for Product cell `(6, 16)`. -/
theorem fullRadius_6_16 {b : ℕ} (hb : b < 11)
    (s : Fin 6 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_6_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell6_16.rad6_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 6 ≤ 28)
    cellScalar_ok_6_16 hb s hk8

end

#print axioms seed_ok_6_16
#print axioms blk0_ok_6_16
#print axioms blk1_ok_6_16
#print axioms blk2_ok_6_16
#print axioms blk3_ok_6_16
#print axioms blk4_ok_6_16
#print axioms blk5_ok_6_16
#print axioms blk6_ok_6_16
#print axioms blk7_ok_6_16
#print axioms blk8_ok_6_16
#print axioms blk9_ok_6_16
#print axioms blk10_ok_6_16
#print axioms blk_all_ok_6_16
#print axioms root_ok_6_16
#print axioms rad_ok_6_16
#print axioms cellScalar_ok_6_16
#print axioms fullRadius_6_16
end Uniform2754.ChainDetailed.Product
