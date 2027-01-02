import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell10_32Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `10_32`. -/
def valT_10_32 (b k' : ℕ) : ℕ :=
  if natLeBool (b + 1) 12 then
    if natLeBool 6 b then
      if natLeBool 9 b then
        if natLeBool 10 b then
          if natLeBool 11 b then
            if natLeBool (k' + 1) 11 then
              if natLeBool 5 k' then
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    0x10000000000000000000000000000000000000000000000000000000000000
                else
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    0x10000000000000000000000000000000000000000000000000000000000000
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x333346f11a7d11ec6fdcf66eca884bba61df47d2c49b7ce494c7a1e6edd81
                  else
                    0x134cc8cdcc7e74356fd19cc4b22c4d1c587fd97e625d33a05d2bdf64cc527
                else
                  if natLeBool 1 k' then
                    0xc182c9125f766f552bd3199a2327bf009625f4e199f7384e719b81a4b08
                  else
                    0x24ee3a3ef5fa8d501ceb577b16c1368c3cf631358596eecb32dbdddf6e
            else 0
          else
            if natLeBool (k' + 1) 11 then
              if natLeBool 5 k' then
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0xe682f635160f37fc3b62c690d1a61ff1262670a12efe2c89434aa75f21c5
                    else
                      0x932b655b616e8abe60138b3dbaecdf3c503f9adc6b6443ee373305361b45
                  else
                    0x5b08a98a832e0a219d94d32bb9972c425bbb71e8bed70a51475f51767f99
                else
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x3606b35ab9e3a864320317072da9677639772759538e71bbe78702b31f22
                    else
                      0x1e4ae53d3d69fc4c1f1250eeab89693c0251ab1331d5aafb35893b489c2f
                  else
                    0xfa0f15c910151f0557c2d276be037c0ff7a238414aebe21b550d8725bf9
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x70c66a73cbfa7a9b0f93c25619c219dbea39c16d8eb234afe8829177dab
                    else
                      0x277f2655936590497f6ea7bfc7047394455ce973364ec54f16322815436
                  else
                    0x787b4415df0e95c5de35112c9ac1536936f4d30a1eaeff168c881b7260
                else
                  if natLeBool 1 k' then
                    0x323c828cf522099470f891184b1e7d90e85534bd4b7402f56e424c296
                  else
                    0xf2ef3576b674a2a4a2584761ec68f13a02d3cf536799db21f9b649
            else 0
        else
          if natLeBool (k' + 1) 11 then
            if natLeBool 5 k' then
              if natLeBool 8 k' then
                if natLeBool 9 k' then
                  if natLeBool 10 k' then
                    0x6def9ad6e6f8362c77a133c7cf61f93b01e8d9619aa22c0e8d0c46e04b
                  else
                    0x448974d826995ac55df30793585b22402605d9cb1c9b59bfdd42ba4d36
                else
                  0x29418678cc4d5f38b02cc7c087904e3128a8eb991e35dee6b2284f9044
              else
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0x17b9370f76a8475976ba17b4b67d1428e59ca63faa82eeeb33911454d7
                  else
                    0xcd0bc4b0f8136ae6f11e58f6a05fa604e6ccaa7fb56d76ed1bdf8b790
                else
                  0x651fcfff49cd0156d3e7cd1d8b7d8e98081977699ea35a124c712353c
            else
              if natLeBool 2 k' then
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    0x2b16e2da4b37743d7b779d761991718d35aac32ad777b8db759421bf5
                  else
                    0xdfd21019ec0e5e630a67fc30cb4dd019dd4c8204495af101c6adf6ca
                else
                  0x267d43bfaf55c1cdcd416c87cfae1afbb9163292f660ab83a221d2d5
              else
                if natLeBool 1 k' then
                  0xee7c537b807a93322be4058e3130a0ef9a667ba22a6bdb2ab0fc2d
                else
                  0x47fcf13efe2118938f911298006acf4b5b8290e704174f268bcb
          else 0
      else
        if natLeBool 7 b then
          if natLeBool 8 b then
            if natLeBool (k' + 1) 11 then
              if natLeBool 5 k' then
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0x254a4f4a4eb8768d1b7ae147f08af4139e203e84239a742b5ec6f059
                    else
                      0x1712ef66f3ce6469c1c3cb9461681383a76fab51b38b2a4741cd0b30
                  else
                    0xdc775bf96737ae029725e757aba75ef677d6db99784ca9de65d24b1
                else
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x7db1f4e3aa7354cf6a03a2c7802461048c4714da92f03c6e844d52f
                    else
                      0x434537d1825467aedefb0a2574e6c092827440c2678cc9d677e1bee
                  else
                    0x20d5646d5de0fec6b648e70f9f72869d73bb610b72b876871cf9089
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0xdd2d865e3e4ec39892d6438c75e17019d14b3448789c7280704590
                    else
                      0x46c563059501e0bcc2455a1562301a3796388a96603bdb427feb72
                  else
                    0xbf58895afed8111631adfa2fdedce41aa034ba9e71aeeed314085
                else
                  if natLeBool 1 k' then
                    0x49f9223e85ea6a0adfefaf618e8cbae06c3d3ec41e6d72ed48d5
                  else
                    0x161899f97516ed637424bb6eef47aa73af9cfd973c0c6498fc
            else 0
          else
            if natLeBool (k' + 1) 11 then
              if natLeBool 5 k' then
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0xb9d2a8f0771a5b338b44a226986b17b17b98c22e5d051b55048e0
                    else
                      0x72af48bbd4946bf05abb1cfd88987d40627dcfb93bc5fd0d3170d
                  else
                    0x444891f8fb586504626a3ba8527fbcb960dd906adf56fe17fd3d1
                else
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x26cb1f376ea918a08fbad4134a1a4f177fbc936c9cad3c94275b2
                    else
                      0x14aba79d917744b85e80ae556eb030af9398b77828f006dd9e04a
                  else
                    0xa07980755ef5a416d5e842f4b82eee9c16df31630c1d4658883f
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x42f8a5817e4c839cc754b6f2354119104031f919355aea49e0ba
                    else
                      0x1518b873fb379d47cf4939c8c19a84f07780399710f5c128ee96
                  else
                    0x3710875460996c7af1f54a1f5a1a9d418ce602fbb6e2c7832d7
                else
                  if natLeBool 1 k' then
                    0x155b7e72fabf8a3012334ef5be5541d6728e9bb4db0cc97f89
                  else
                    0x6a372e71f97879e2afecd171cc322187c52f49863acc69e
            else 0
        else
          if natLeBool (k' + 1) 11 then
            if natLeBool 5 k' then
              if natLeBool 8 k' then
                if natLeBool 9 k' then
                  if natLeBool 10 k' then
                    0x36a028bf8e7e891ab8cf66900fc31fb9dc7ea9a1bae259336a2
                  else
                    0x21a4dda23fa0d1f3e605cf40b33a5582832e5949019c0568b99
                else
                  0x13fcd6d1126e8f75ded364bbcd7e72ea0c28a724a7296e86b51
              else
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0xb54251fdfe45cd3dc17014fd38f36ccec5e13874ea998753e9
                  else
                    0x60561c8c07a9f13fbe3687e800c4da426cd2c11410884109d0
                else
                  0x2e9db5e6dae2386e3b6c70815471ea86a84e8dab238af9ad06
            else
              if natLeBool 2 k' then
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    0x1365bd3f0516933a8ade94a43b2bb3f649ff4597a085397186
                  else
                    0x617c4b04bb5c849ff21008db22a2a9d34d7eb29dd702a9393
                else
                  0xfe31ffe771606bb12f8b28bd9cef6b99cfd48d917167deaf
              else
                if natLeBool 1 k' then
                  0x62a1299ce46f2b8e37728e78ef7fcfc9d46e0aff4916361
                else
                  0x1ea56ea83133bbc5256cecf91e18c64f48657398a8ae8
          else 0
    else
      if natLeBool 3 b then
        if natLeBool 4 b then
          if natLeBool 5 b then
            if natLeBool (k' + 1) 11 then
              if natLeBool 5 k' then
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0xfc6db5c8b6029e641d4d57986b11ed4acf312dc561b296ae
                    else
                      0x9b72cbbb09b4f79f07562a95c2ceb8814986c0a3c5f4b6b8
                  else
                    0x5c56707fa633a61755c0a6b6dc4989833886ed207373a510
                else
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x345412b42cb67ae7c31f3ab981cd080fe90102aa74178a18
                    else
                      0x1bcee17c36ef9795a47660f62871d40e4e7395dff91e492a
                  else
                    0xd74541a81cb45de72369ab610d0cce86b921d07ebd292fe
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x599117e32bcd0a420da40486ece8ed55234f6d86b4db683
                    else
                      0x1c21a4a27d5591e83327f29958ae0d2f3b6f1922a1f56f4
                  else
                    0x495ac7794419570336c018893ad05dcef555ac5ab4ca25
                else
                  if natLeBool 1 k' then
                    0x1c76567c82789840d6ab9e0c6a166d647f930adc936b4
                  else
                    0x8d814f65c372fa814a4b500de0b5b2a7d6a676d6e7
            else 0
          else
            if natLeBool (k' + 1) 11 then
              if natLeBool 5 k' then
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0x48d84fa45ab43bfcecd522acc1accaf63ae0a8317a0ef3
                    else
                      0x2cdbe4f2499f8df2dd7f916cfa9d9b8d178746bdff1915
                  else
                    0x1aa5909bf93c04dfa501aba4232c1ded7077b2478dbe44
                else
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0xf19db0955dc0b2b6109039fc33d17da281fb69908f60f
                    else
                      0x80664b26ae88271f08e439b42423587d7be278f5c8f49
                  else
                    0x3e1fd20b9d0a5d3644c3c21928b8ad940196b345da87b
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x19d926e6a8b537a56351500ea0cf2c8515a3d2b597888
                    else
                      0x81e65841e726689c8409b1b975cf0b0c61614a2e3f69
                  else
                    0x152bdeaa3f9d873eb02a5c2d0c7bd591555e786b278c
                else
                  if natLeBool 1 k' then
                    0x836c3d4fcf55640b02390649b0cc1ec27cafc013c3
                  else
                    0x28d5c6e8f0f38e3471521b1563a2928cc5afbd22
            else 0
        else
          if natLeBool (k' + 1) 11 then
            if natLeBool 5 k' then
              if natLeBool 8 k' then
                if natLeBool 9 k' then
                  if natLeBool 10 k' then
                    0x150601b74b3ed62e0d0b9900ff157ae43c8e431b8e2e
                  else
                    0xcf2a2ce502740a49fcca616f5b56f0bc1452c9be031
                else
                  0x7b1241f624682fc75dacc981fb488a7d6f245f1a22a
              else
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0x45c117070d5e11792b3cdcf2239a7e2e01799224a6d
                  else
                    0x2512f59f4b08350f0c4dd7300a0967b8ad75c01e6dc
                else
                  0x11f0df347cd0269e13a5873d8dbb97b0205ac82b06b
            else
              if natLeBool 2 k' then
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    0x7776e9e457225a912ea8e0307507a5b1e2e934aa90
                  else
                    0x2589c10e59be35246dc41f2276b190ecd705171fde
                else
                  0x61f7cbfc41608cb63a19a928be4e0e7abeba39189
              else
                if natLeBool 1 k' then
                  0x25f4cb6dc3bfc2466eec526aa80163043504c8bb
                else
                  0xbc8f9a41ad4d83a5ec5454f1aa3726a82b6ef
          else 0
      else
        if natLeBool 1 b then
          if natLeBool 2 b then
            if natLeBool (k' + 1) 11 then
              if natLeBool 5 k' then
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0x613adcda83c1fadfd90bec6c6c847f6b52e5dffc1
                    else
                      0x3be3c10d6f43f59416c6e3468f372ba39ec57fd19
                  else
                    0x239590fe0fec99b8443ae9dc27207833cc3c7325e
                else
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x142bf4c14adbf8b7d81cf84cf057f082923344813
                    else
                      0xab91f2a2ad6894da1786dea168ca4c5916fe7ef4
                  else
                    0x530b46a9db7138d2427cbf7a51f2464c5a942c74
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x2291ea4796878f0861619e91e26d8e6a48abeef6
                    else
                      0xaddea53bd6e8145edc1fc0b386244891d1154e0
                  else
                    0x1c611757e95c2a0744c7833b13de8ce5846d65b
                else
                  if natLeBool 1 k' then
                    0xafa839c25e8c1440065983d487dcaadb324dc
                  else
                    0x367d96bc38cfcff61bd0b154d66a36461e4
            else 0
          else
            if natLeBool (k' + 1) 11 then
              if natLeBool 5 k' then
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0x1c7d51bf68526919e7a173efcdbc53fe76cd855
                    else
                      0x1189de8ef6bad425604696415520f1575e59fc3
                  else
                    0xa6b17f93cabf9f1fc452340f804d44f21a3994
                else
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x5e84558b49771578eb845c06d6cfb370b8d514
                    else
                      0x324b593155bd99b26be1221707ce7be4dd128b
                  else
                    0x18660cf5061f91d7ed9b0c20d4a96384faa276
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0xa34898f7353617326492853d97101fe9974f1
                    else
                      0x33db44f1c8e9ff355ba1e4e34861e8fa43b3c
                  else
                    0x8a5a84badb03e645f82e895e3cbf428ace53
                else
                  if natLeBool 1 k' then
                    0x22966bd64d546ab866fb85855b2ce448b47
                  else
                    0x0
            else 0
        else
          if natLeBool (k' + 1) 11 then
            if natLeBool 5 k' then
              if natLeBool 8 k' then
                if natLeBool 9 k' then
                  if natLeBool 10 k' then
                    0x85db1ffe6d7bdda353d9971f4c7b1948ec77
                  else
                    0x51d6c4699558c46e10e75d2c8525b249afe4
                else
                  0x303409ddc201a863e4237c33f841400bbbc9
              else
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0x1b0937cc8fee050cceb546d119fab07daa5a
                  else
                    0xe2d62fceaacdde713edd0df0038e8a3aec1
                else
                  0x6bbdde1f2644d4b4400f3dd5b28f2b4b628
            else
              if natLeBool 2 k' then
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    0x2b8f2c5c2707985ee333a40b3bcb80c4ed6
                  else
                    0xcf3fa6837f3389e656c7d7ef1480ba6e39
                else
                  0x1ce5d0c3ab0dea7d2aa6d8e6c6953a1af3
              else
                if natLeBool 1 k' then
                  0x4f1d4e3c8854b74e6738e08fe72b5191
                else
                  0x0
          else 0
  else 0

theorem seed_ok_10_32 :
    ((List.range (10 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (10 - k')) (valT_10_32 11 k')) = true := by
  decide +kernel

theorem blk0_ok_10_32 :
    checkBlockStep fullLow 10 32 0 (valT_10_32 0) (valT_10_32 1) = true := by
  decide +kernel

theorem blk1_ok_10_32 :
    checkBlockStep fullLow 10 32 1 (valT_10_32 1) (valT_10_32 2) = true := by
  decide +kernel

theorem blk2_ok_10_32 :
    checkBlockStep fullLow 10 32 2 (valT_10_32 2) (valT_10_32 3) = true := by
  decide +kernel

theorem blk3_ok_10_32 :
    checkBlockStep fullLow 10 32 3 (valT_10_32 3) (valT_10_32 4) = true := by
  decide +kernel

theorem blk4_ok_10_32 :
    checkBlockStep fullLow 10 32 4 (valT_10_32 4) (valT_10_32 5) = true := by
  decide +kernel

theorem blk5_ok_10_32 :
    checkBlockStep fullLow 10 32 5 (valT_10_32 5) (valT_10_32 6) = true := by
  decide +kernel

theorem blk6_ok_10_32 :
    checkBlockStep fullLow 10 32 6 (valT_10_32 6) (valT_10_32 7) = true := by
  decide +kernel

theorem blk7_ok_10_32 :
    checkBlockStep fullLow 10 32 7 (valT_10_32 7) (valT_10_32 8) = true := by
  decide +kernel

theorem blk8_ok_10_32 :
    checkBlockStep fullLow 10 32 8 (valT_10_32 8) (valT_10_32 9) = true := by
  decide +kernel

theorem blk9_ok_10_32 :
    checkBlockStep fullLow 10 32 9 (valT_10_32 9) (valT_10_32 10) = true := by
  decide +kernel

theorem blk10_ok_10_32 :
    checkBlockStep fullLow 10 32 10 (valT_10_32 10) (valT_10_32 11) = true := by
  decide +kernel

theorem blk_all_ok_10_32 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 10 32 b (valT_10_32 b) (valT_10_32 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_10_32
  · exact blk1_ok_10_32
  · exact blk2_ok_10_32
  · exact blk3_ok_10_32
  · exact blk4_ok_10_32
  · exact blk5_ok_10_32
  · exact blk6_ok_10_32
  · exact blk7_ok_10_32
  · exact blk8_ok_10_32
  · exact blk9_ok_10_32
  · exact blk10_ok_10_32

theorem root_ok_10_32 :
    ((List.range (10 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_10_32 0 k') (Cell10_32.scalar0_10_32 k') else true) = true := by
  decide +kernel

theorem rad_ok_10_32 :
    checkCellRadii fullLow 10 32 valT_10_32 Cell10_32.rad10_32 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(10, 32)`. -/
theorem cellScalar_ok_10_32 :
    checkCellScalar fullLow 10 32 valT_10_32 Cell10_32.scalar0_10_32 Cell10_32.rad10_32 = true :=
  cellScalar_of_parts seed_ok_10_32 blk_all_ok_10_32 root_ok_10_32 rad_ok_10_32

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell10_32.rad10_32` for Product cell `(10, 32)`. -/
theorem fullRadius_10_32 {b : ℕ} (hb : b < 11)
    (s : Fin 10 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 32 b s (111 / 100)
      (fun i => (valT_10_32 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell10_32.rad10_32 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 10 ≤ 28)
    cellScalar_ok_10_32 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(10, 32)` (`k = 1`, `i = 9`). -/
theorem scalarRootBound_10_32 :
    CellCommon.ScalarRootBound (1 : Fin 3)
      (fun j : Fin 10 => nuLawProd (1 : Fin 3) 10 (j.val + 1))
      (fun _ => Reentry.ZProd (1 : Fin 3) 10)
      Cell10_32.L10_32 :=
  scalarRootBound_of_cellScalar (k := (1 : Fin 3)) (Or.inr rfl)
    (by norm_num : 10 ≤ 28) Cell10_32.V10_32 fullLow_template_le
    (cellScalar_ok_10_32 :
      checkCellScalar fullLow 10 (Event.width (1 : Fin 3))
        valT_10_32 Cell10_32.scalar0_10_32 Cell10_32.rad10_32 = true)

end

#print axioms seed_ok_10_32
#print axioms blk0_ok_10_32
#print axioms blk1_ok_10_32
#print axioms blk2_ok_10_32
#print axioms blk3_ok_10_32
#print axioms blk4_ok_10_32
#print axioms blk5_ok_10_32
#print axioms blk6_ok_10_32
#print axioms blk7_ok_10_32
#print axioms blk8_ok_10_32
#print axioms blk9_ok_10_32
#print axioms blk10_ok_10_32
#print axioms blk_all_ok_10_32
#print axioms root_ok_10_32
#print axioms rad_ok_10_32
#print axioms cellScalar_ok_10_32
#print axioms fullRadius_10_32
#print axioms scalarRootBound_10_32
end Uniform2754.ChainDetailed.Product
