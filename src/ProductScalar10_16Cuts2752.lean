import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell10_16Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `10_16`. -/
def valT_10_16 (b k' : ℕ) : ℕ :=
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
                      0x2cdbf88ba19feef2f2487ee51cfe09a76394522a7b13a2
                  else
                    0x1aa5a91b61081bc6c85038bc28f872d20e237f06c53a67
                else
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0xf19f1317ea466bf0159137811b7145e855bc8c6bde44b
                    else
                      0x80675ab13e8ea1015679b6ed0c1c3592eb5ccb428a901
                  else
                    0x3e2087b3e84b87cc76307e858e09e163757ed1a29a204
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x19d98f77d3ab218d03d8d363cd8ceb155d52edc9a6140
                    else
                      0x81e95ccf4e8eff76017da820ddbc1f9727679da6656d
                  else
                    0x152cade5130935500986671dba049a75273c0010735b
                else
                  if natLeBool 1 k' then
                    0x836df20d6135324ae0131435ae2e3b5c53ec4e9df2
                  else
                    0x28d5c6e8f0f38e3471521b1563a2928cc5afbd22
            else 0
        else
          if natLeBool (k' + 1) 11 then
            if natLeBool 5 k' then
              if natLeBool 8 k' then
                if natLeBool 9 k' then
                  if natLeBool 10 k' then
                    0x150698a1944350cbbc3ca385224637cadc9abffbd7e9
                  else
                    0xcf35ca71846e3420914c3113c7b24df0f94972a5a26
                else
                  0x7b1cf56044c5271cb86703dda806bba2602ee1582f9
              else
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0x45c997ec5b6c01e49c21566a2c8ee3d063544049b51
                  else
                    0x2519011a4bd09326475c464b3c8570f58ee0ae9eb18
                else
                  0x11f4b6e1ca4b0df12f3c51a565657dab6f3c7d629ef
            else
              if natLeBool 2 k' then
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    0x7798e67352c3168594c54bcb20dd6a1f3ebdafdefb
                  else
                    0x2598de72f4e2d7953c39eb6d873cde5d4c8e223231
                else
                  0x62365a055eefb99ff20ea9610cc2a3967ae0d2b7c
              else
                if natLeBool 1 k' then
                  0x25fdadb34421599b9ec8ab7d192ccfb81bfe88fb
                else
                  0xbc9414ddb03dd8153b920f3844680d9f819bf
          else 0
      else
        if natLeBool 1 b then
          if natLeBool 2 b then
            if natLeBool (k' + 1) 11 then
              if natLeBool 5 k' then
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0x6169521f0c9d6c83f354921b784db52576c5e0690
                    else
                      0x3c045314f9a5c2266068621ce33c802a6baf184e4
                  else
                    0x23ab78ecb212e19903411ee20ea1dd06b4e5a1684
                else
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x1439fb6580858c9eb44ea399717299023dee27f94
                    else
                      0xac18ed0867954c27047a7f6d6c7f1107c3545e1e
                  else
                    0x5355b6b41d5af0a38136b6976e2eb3df5ad32f99
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x22b5de9769a5e9431ea17cb630f16872af232cef
                    else
                      0xaebadff292d43ead9f8e27f8f894520487f8fdc
                  else
                    0x1c90dc7ac543c42daf87efe0683c917184c4571
                else
                  if natLeBool 1 k' then
                    0xb0400b9da3050e72c66fd1d4d3cc447aa6c56
                  else
                    0x3693c166efd1b8d3f52375091b2202e86ee
            else 0
          else
            if natLeBool (k' + 1) 11 then
              if natLeBool 5 k' then
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0x1ca4fdc7c52df5c4e005286a422b6add37b0915
                    else
                      0x119b5fda928c00a93ba1ea56679e57cfd180bb1
                  else
                    0xa70e3551e481a8a8468cb2be4da351b4e3d00c
                else
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x5e889974c4441d2cbed169f7f5eefa15e308fb
                    else
                      0x322e8cfe3b3f96689464b4ecd2b400e6574f66
                  else
                    0x1844a0c0d5022bb8aa0ef037d9adc597ea2ebb
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0xa1ad24f65d8454c1c861cd547568cee569c74
                    else
                      0x32ecb5ae9530cf2dccd30da28a09c324c0691
                  else
                    0x8464751202126868331a013ba822a9ccaf70
                else
                  if natLeBool 1 k' then
                    0x1726c3bfce4ac1546a21822fed4624a0f79
                  else
                    0x0
            else 0
        else
          if natLeBool (k' + 1) 11 then
            if natLeBool 5 k' then
              if natLeBool 8 k' then
                if natLeBool 9 k' then
                  if natLeBool 10 k' then
                    0x8111220553cb3c444d485d85583636c2075d
                  else
                    0x4eaa704874a872ad7b9f96510d6f83773687
                else
                  0x2e28e97d54309d2d51993fbc70feafd66176
              else
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0x19c493954f4bd991cc95c5826c4b6a3feded
                  else
                    0xd6dcd8496ee4baae99725a7ac2475a11bfa
                else
                  0x652be3de777b8d1ba402c11a3a03592638c
            else
              if natLeBool 2 k' then
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    0x285940461759bd9e79620ffeaa957b14ef2
                  else
                    0xbafd4b75642499719561c10f2ea806af91
                else
                  0x18198056a6d3ad7f53ec24df80fabf5c14
              else
                if natLeBool 1 k' then
                  0x34f4aeaaf671957dfb56be9d4165bb32
                else
                  0x0
          else 0
  else 0

theorem seed_ok_10_16 :
    ((List.range (10 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (10 - k')) (valT_10_16 11 k')) = true := by
  decide +kernel

theorem blk0_ok_10_16 :
    checkBlockStep fullLow 10 16 0 (valT_10_16 0) (valT_10_16 1) = true := by
  decide +kernel

theorem blk1_ok_10_16 :
    checkBlockStep fullLow 10 16 1 (valT_10_16 1) (valT_10_16 2) = true := by
  decide +kernel

theorem blk2_ok_10_16 :
    checkBlockStep fullLow 10 16 2 (valT_10_16 2) (valT_10_16 3) = true := by
  decide +kernel

theorem blk3_ok_10_16 :
    checkBlockStep fullLow 10 16 3 (valT_10_16 3) (valT_10_16 4) = true := by
  decide +kernel

theorem blk4_ok_10_16 :
    checkBlockStep fullLow 10 16 4 (valT_10_16 4) (valT_10_16 5) = true := by
  decide +kernel

theorem blk5_ok_10_16 :
    checkBlockStep fullLow 10 16 5 (valT_10_16 5) (valT_10_16 6) = true := by
  decide +kernel

theorem blk6_ok_10_16 :
    checkBlockStep fullLow 10 16 6 (valT_10_16 6) (valT_10_16 7) = true := by
  decide +kernel

theorem blk7_ok_10_16 :
    checkBlockStep fullLow 10 16 7 (valT_10_16 7) (valT_10_16 8) = true := by
  decide +kernel

theorem blk8_ok_10_16 :
    checkBlockStep fullLow 10 16 8 (valT_10_16 8) (valT_10_16 9) = true := by
  decide +kernel

theorem blk9_ok_10_16 :
    checkBlockStep fullLow 10 16 9 (valT_10_16 9) (valT_10_16 10) = true := by
  decide +kernel

theorem blk10_ok_10_16 :
    checkBlockStep fullLow 10 16 10 (valT_10_16 10) (valT_10_16 11) = true := by
  decide +kernel

theorem blk_all_ok_10_16 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 10 16 b (valT_10_16 b) (valT_10_16 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_10_16
  · exact blk1_ok_10_16
  · exact blk2_ok_10_16
  · exact blk3_ok_10_16
  · exact blk4_ok_10_16
  · exact blk5_ok_10_16
  · exact blk6_ok_10_16
  · exact blk7_ok_10_16
  · exact blk8_ok_10_16
  · exact blk9_ok_10_16
  · exact blk10_ok_10_16

theorem root_ok_10_16 :
    ((List.range (10 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_10_16 0 k') (Cell10_16.scalar0_10_16 k') else true) = true := by
  decide +kernel

theorem rad_ok_10_16 :
    checkCellRadii fullLow 10 16 valT_10_16 Cell10_16.rad10_16 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(10, 16)`. -/
theorem cellScalar_ok_10_16 :
    checkCellScalar fullLow 10 16 valT_10_16 Cell10_16.scalar0_10_16 Cell10_16.rad10_16 = true :=
  cellScalar_of_parts seed_ok_10_16 blk_all_ok_10_16 root_ok_10_16 rad_ok_10_16

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell10_16.rad10_16` for Product cell `(10, 16)`. -/
theorem fullRadius_10_16 {b : ℕ} (hb : b < 11)
    (s : Fin 10 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_10_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell10_16.rad10_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 10 ≤ 28)
    cellScalar_ok_10_16 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(10, 16)` (`k = 0`, `i = 9`). -/
theorem scalarRootBound_10_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 10 => nuLawProd (0 : Fin 3) 10 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 10)
      Cell10_16.L10_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 10 ≤ 28) Cell10_16.V10_16 fullLow_template_le
    (cellScalar_ok_10_16 :
      checkCellScalar fullLow 10 (Event.width (0 : Fin 3))
        valT_10_16 Cell10_16.scalar0_10_16 Cell10_16.rad10_16 = true)

end

#print axioms seed_ok_10_16
#print axioms blk0_ok_10_16
#print axioms blk1_ok_10_16
#print axioms blk2_ok_10_16
#print axioms blk3_ok_10_16
#print axioms blk4_ok_10_16
#print axioms blk5_ok_10_16
#print axioms blk6_ok_10_16
#print axioms blk7_ok_10_16
#print axioms blk8_ok_10_16
#print axioms blk9_ok_10_16
#print axioms blk10_ok_10_16
#print axioms blk_all_ok_10_16
#print axioms root_ok_10_16
#print axioms rad_ok_10_16
#print axioms cellScalar_ok_10_16
#print axioms fullRadius_10_16
#print axioms scalarRootBound_10_16
end Uniform2754.ChainDetailed.Product
