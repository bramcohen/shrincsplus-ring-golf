import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell8_16Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `8_16`. -/
def valT_8_16 (b k' : ℕ) : ℕ :=
  if natLeBool (b + 1) 12 then
    if natLeBool 6 b then
      if natLeBool 9 b then
        if natLeBool 10 b then
          if natLeBool 11 b then
            if natLeBool (k' + 1) 9 then
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    0x10000000000000000000000000000000000000000000000000000000000000
                else
                  if natLeBool 5 k' then
                    0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    0x10000000000000000000000000000000000000000000000000000000000000
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x33204862cd1cb7a0e9a59fe8ff21145ef4562837f76b8e2300cd2c64739a6
                  else
                    0x13394169a10df552594474bde365908b672df1dc3c97b6b614c33262f4333
                else
                  if natLeBool 1 k' then
                    0xbbd4df4cd0215d0cd9f84aaf67a4a613e4be07415acd027dd4219219b7e
                  else
                    0x140dd25c31a4b8b6e3ad3ce5abf48a95a7834558e58f936601f9abe06d
            else 0
          else
            if natLeBool (k' + 1) 9 then
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x5951c8f976ada6d9456993f2bfba3a73164c7149efeb13fdef10707856d0
                    else
                      0x34ecd71daa25581da37ff3011e99dac99194299380a527956fe1638bbe0c
                  else
                    0x1d9d395b58b9957b2ced4eeaa3ffb8136052e4349f5129f5e93318185754
                else
                  if natLeBool 5 k' then
                    0xf3c31498b289324443669ae9869aeaf7c565a24894437e6f1cba5bc90f1
                  else
                    0x6d7510a0a3f763af10d77f42232dff61934ee4c6e5885cae8d5e45555c9
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x260688984d2ae21deddffd13ea177488445dd89b83842b0f7b6f57eb345
                  else
                    0x7196fecbe551832f8cff48596a3013d9287e8e6fc39434c24f493bb8f7
                else
                  if natLeBool 1 k' then
                    0x2a5dac97624c5bf029e2951cdc6cdeb618f82928ce664c8f1ec871245
                  else
                    0x95ad9c0279a25f36db2dbb244c5437fc5854d89b6bdaad0d4b7f95
            else 0
        else
          if natLeBool (k' + 1) 9 then
            if natLeBool 4 k' then
              if natLeBool 6 k' then
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    0x267c91533899743ee7bd7fed7fe7616cc86a15b30d17de145ddf1eb4ae
                  else
                    0x160cc7892f37ea049c28c284a064f61536c8b4dae51579be01097e8beb
                else
                  0xbdb36e124e2a5ae62c5f8c0fda8e6b6d49f14ea1b2b71a654f3e91375
              else
                if natLeBool 5 k' then
                  0x5cfb1ca379ad439f44f27a09b4473d0cd1c8395cb909b482c58fb016b
                else
                  0x274386085be352100a7505f28c30848bbe4c8ba397976690f054bbbeb
            else
              if natLeBool 2 k' then
                if natLeBool 3 k' then
                  0xc8cbc3991c1a7248af3574d7b4f2380db3d87d90500cf3c4ed1c1d7b
                else
                  0x21526dbabce62727d9cdd3031a61cad1114a43da88a6574646bc58a9
              else
                if natLeBool 1 k' then
                  0xbae61b4c55f9bb4871e21d332b0ea4c5f4aabb2f7444b6bd0cf9c9
                else
                  0x27419672972c7441e52e945df9ec3a92b41a5904785eafc153be
          else 0
      else
        if natLeBool 7 b then
          if natLeBool 8 b then
            if natLeBool (k' + 1) 9 then
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0xbe911522c3c51e8e3fc8e11da10b2d7558855ec4972a68ba1c7fc89
                    else
                      0x6c2875c471587d48da864a7f81af13b976ca9757268cb55bc5ca7c8
                  else
                    0x399127f9bbd557c4a431f3a5029bf554fd737ef902f38a432784447
                else
                  if natLeBool 5 k' then
                    0x1be675c0e18362571f610eaf2272589e48bdf1d34b8d1564ec69bf0
                  else
                    0xba1b74fb3f2efb6ea9dfeed89a24d305795702f479a98d3754c245
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x3a999ad741204fd4143117020725e3262ca068ad3ea72c8d531b3b
                  else
                    0x990d98beeab2a8504f1f91d8181b378a5dee07d9e87bc048563ef
                else
                  if natLeBool 1 k' then
                    0x357be9a46baf75c96a394f3168fb46606f4f0807e93be5fefb53
                  else
                    0xb1b3f883500c168a85dbdb1e2cb32a50b2c0514cbbd9f55db
            else 0
          else
            if natLeBool (k' + 1) 9 then
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x368343fb36478c6ba03274d0c89dacee1663d7bb9b7305d62727e
                    else
                      0x1ed441e5c75255e11acb3b884f264ff69cfae3484858836173d40
                  else
                    0x1055f034420328dc8c2b9b7781d51c8bc6dc9c3045beb5be913ef
                else
                  if natLeBool 5 k' then
                    0x7dea91f0e3ea42fd01870f83098c3ce09bcbee421bebf36f1e57
                  else
                    0x3405ca24b103f571e11b82b7c6c554098770c6cadee71ba67fa0
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x101d76d890e9b3f3786cd0482f93b851855acd899494fb6aa4f9
                  else
                    0x2883dbf2f3cd7fc4ab29dbe48fb536a1ba1c4283c0cf92f83a0
                else
                  if natLeBool 1 k' then
                    0xe303edf8eff148362d597ff90e981716de7bab451545e4c97
                  else
                    0x3142eb69700471c371522c4f4d0c9db4b19dbf239502a3f
            else 0
        else
          if natLeBool (k' + 1) 9 then
            if natLeBool 4 k' then
              if natLeBool 6 k' then
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    0xeb4062761ac140c453a60dd9d6885e97aff7919e3f4839a251
                  else
                    0x84b30e83fb941b8191d0f76f8c2cc522bc289e49651ce44b7e
                else
                  0x461df315b05b05e25c8bd829199a33acfc19abcbb44fc06d75
              else
                if natLeBool 5 k' then
                  0x21aceedab3aac73010f073b50a5036ddcebaea057d91a68b4d
                else
                  0xddddfd1be6139ff041498f5297075eb295a9f52dd3515ccab
            else
              if natLeBool 2 k' then
                if natLeBool 3 k' then
                  0x447ece8fc20036bf6cae24250bc2798b08886b5c2913358af
                else
                  0xabf35c24b5b20ee3469b77cc9ffc93cd6625adcc49d6cc55
              else
                if natLeBool 1 k' then
                  0x3c3adccaf86c1f21ecd61d2db20c009efeeb379751ec877
                else
                  0xd10927e91143b61380e4d7438b9afb1297dd860eb214
          else 0
    else
      if natLeBool 3 b then
        if natLeBool 4 b then
          if natLeBool 5 b then
            if natLeBool (k' + 1) 9 then
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x3e77400f26f93eb65512f95c0dd0f631236bc2aea8b36c79
                    else
                      0x233a975c1ba4539ee9b2ee4d11e38c0892279a29f01bf96c
                  else
                    0x129c76e3518cfdf9ab14f0c1f1ebea89ea653520b465f45d
                else
                  if natLeBool 5 k' then
                    0x8efdb09e067774eb57de2041bd940a7a05613d9cf0aa584
                  else
                    0x3adebf6d366a7eeb64a630e0e9c062144e89c261e358557
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x122c070166bb234ef0cac5f8fa1046d742eae2a2b9052dc
                  else
                    0x2d9dfa08332891a4612386d13bcae7aab115339871f8ea
                else
                  if natLeBool 1 k' then
                    0xffa81e56ce92d66fb7d3b95c95836d042f2ffd1aa8e0
                  else
                    0x3774cb053c23071684006086797ed8cb5f3ef2472c
            else 0
          else
            if natLeBool (k' + 1) 9 then
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x10927c8371c46a39f81f716b309382eb8618c1b5510428
                    else
                      0x958a7d1b494137cd3d2a3f3d98a396828df7651e31de3
                  else
                    0x4f009c675df6f87a90b61022307384b63f1b141aa87fb
                else
                  if natLeBool 5 k' then
                    0x25efd53e4dfdf9f4d06f7c25b4aa5c854e119881b2d4a
                  else
                    0xf9e8005b2e7b8d4f30d33591e55ec46beeb040e27a85
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x4d24ef3a07425262baa990063bd1ea2302dd5b9850b2
                  else
                    0xc1ac7922ffddf35b75deb7de592266e61ab76982be9
                else
                  if natLeBool 1 k' then
                    0x43d2e8bcab74f10af67e9ef83524429d504148d968
                  else
                    0xeb64ceb87ec7e8f9fdc1f220586481aaae9099b
            else 0
        else
          if natLeBool (k' + 1) 9 then
            if natLeBool 4 k' then
              if natLeBool 6 k' then
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    0x465b007ef25f12c45084a7b8035b24824e98d711128
                  else
                    0x27b00388692d65869657a88a31cf504d1ad61997d07
                else
                  0x14f8ea14a036416b15fcc0802a9ef44ff816dfd72e0
              else
                if natLeBool 5 k' then
                  0xa12f5c29f011c19eaf6d73216bd5641d3f195243af
                else
                  0x4263c4876211d6a92bd15c8642a19e91c7ae693e47
            else
              if natLeBool 2 k' then
                if natLeBool 3 k' then
                  0x14823ad95988970303c4fdcefcb70561e7c7df0008
                else
                  0x338fb7371e9d2660059c47cb8fca5330e86db83c5
              else
                if natLeBool 1 k' then
                  0x11fee3dcc04c8637556b37b980a0fb755f8b6b59
                else
                  0x3e742ad87014edd531e27ca63e1459b917a72
          else 0
      else
        if natLeBool 1 b then
          if natLeBool 2 b then
            if natLeBool (k' + 1) 9 then
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x12b6ca582d9990b6dbfad630684acb07b712fb95b
                    else
                      0xa8f4760e53bb16b2b65e78a1074e94e5d186b142
                  else
                    0x594f89d0f01ae5ab562df296fb661fd87d3acf8d
                else
                  if natLeBool 5 k' then
                    0x2aea8ca8bdf0f1420f9e3622dc80cc7c4541c255
                  else
                    0x11af32888b6f8163adb6bc85601839d710f077ac
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x577672bacea070ad5a6aa597e38e673fc1946ec
                  else
                    0xdc1cb4ac20447e9841e1068c0ece9bc834cd0b
                else
                  if natLeBool 1 k' then
                    0x4c922f7260b444d68780b67581432f28b187c
                  else
                    0x1097c71ffe5b338ff7b6de13f5365429b91
            else 0
          else
            if natLeBool (k' + 1) 9 then
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x51216a9f1298ea97836827ef5d7bc9e24d827a
                    else
                      0x2db48ada554d84c915f90dbc24a07609f05fab
                  else
                    0x1821ca9dfd8732098c62b9e1ce2414216bb7fd
                else
                  if natLeBool 5 k' then
                    0xb9772de411f93b6a78146d17f186269d6cbf9
                  else
                    0x4c83fd10caa0b8f8d6474721bbb0a4336d5af
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x17c190af8b94203c8a25e66067a2973fda4de
                  else
                    0x3c05851ecbedc1a04b02043cd7d93b244e31
                else
                  if natLeBool 1 k' then
                    0x9d079c8338a162628abf3b9d1922900501
                  else
                    0x0
            else 0
        else
          if natLeBool (k' + 1) 9 then
            if natLeBool 4 k' then
              if natLeBool 6 k' then
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    0x1531de35a2b2cf8a088fbf076d21ed006cb1
                  else
                    0xbcd53c25e1f67cfde818a75df41c39baa2d
                else
                  0x62208411e3464953682e3cc4843293452f0
              else
                if natLeBool 5 k' then
                  0x2e0b75907fe501db131e16e8374bb8b225a
                else
                  0x1247edb8f2119634ccec92a647baf90cce4
            else
              if natLeBool 2 k' then
                if natLeBool 3 k' then
                  0x5426346ead7c84cb83833e1153cb1a2a1e
                else
                  0xaaeadb899d38c3eb1c31c8346aa08a0bb
              else
                if natLeBool 1 k' then
                  0x1672f3d81952f0d3501b26563ec80857
                else
                  0x0
          else 0
  else 0

theorem seed_ok_8_16 :
    ((List.range (8 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (8 - k')) (valT_8_16 11 k')) = true := by
  decide +kernel

theorem blk0_ok_8_16 :
    checkBlockStep fullLow 8 16 0 (valT_8_16 0) (valT_8_16 1) = true := by
  decide +kernel

theorem blk1_ok_8_16 :
    checkBlockStep fullLow 8 16 1 (valT_8_16 1) (valT_8_16 2) = true := by
  decide +kernel

theorem blk2_ok_8_16 :
    checkBlockStep fullLow 8 16 2 (valT_8_16 2) (valT_8_16 3) = true := by
  decide +kernel

theorem blk3_ok_8_16 :
    checkBlockStep fullLow 8 16 3 (valT_8_16 3) (valT_8_16 4) = true := by
  decide +kernel

theorem blk4_ok_8_16 :
    checkBlockStep fullLow 8 16 4 (valT_8_16 4) (valT_8_16 5) = true := by
  decide +kernel

theorem blk5_ok_8_16 :
    checkBlockStep fullLow 8 16 5 (valT_8_16 5) (valT_8_16 6) = true := by
  decide +kernel

theorem blk6_ok_8_16 :
    checkBlockStep fullLow 8 16 6 (valT_8_16 6) (valT_8_16 7) = true := by
  decide +kernel

theorem blk7_ok_8_16 :
    checkBlockStep fullLow 8 16 7 (valT_8_16 7) (valT_8_16 8) = true := by
  decide +kernel

theorem blk8_ok_8_16 :
    checkBlockStep fullLow 8 16 8 (valT_8_16 8) (valT_8_16 9) = true := by
  decide +kernel

theorem blk9_ok_8_16 :
    checkBlockStep fullLow 8 16 9 (valT_8_16 9) (valT_8_16 10) = true := by
  decide +kernel

theorem blk10_ok_8_16 :
    checkBlockStep fullLow 8 16 10 (valT_8_16 10) (valT_8_16 11) = true := by
  decide +kernel

theorem blk_all_ok_8_16 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 8 16 b (valT_8_16 b) (valT_8_16 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_8_16
  · exact blk1_ok_8_16
  · exact blk2_ok_8_16
  · exact blk3_ok_8_16
  · exact blk4_ok_8_16
  · exact blk5_ok_8_16
  · exact blk6_ok_8_16
  · exact blk7_ok_8_16
  · exact blk8_ok_8_16
  · exact blk9_ok_8_16
  · exact blk10_ok_8_16

theorem root_ok_8_16 :
    ((List.range (8 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_8_16 0 k') ((fun _ => 0) k') else true) = true := by
  decide +kernel

theorem rad_ok_8_16 :
    checkCellRadii fullLow 8 16 valT_8_16 Cell8_16.rad8_16 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(8, 16)`. -/
theorem cellScalar_ok_8_16 :
    checkCellScalar fullLow 8 16 valT_8_16 (fun _ => 0) Cell8_16.rad8_16 = true :=
  cellScalar_of_parts seed_ok_8_16 blk_all_ok_8_16 root_ok_8_16 rad_ok_8_16

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell8_16.rad8_16` for Product cell `(8, 16)`. -/
theorem fullRadius_8_16 {b : ℕ} (hb : b < 11)
    (s : Fin 8 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_8_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell8_16.rad8_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 8 ≤ 28)
    cellScalar_ok_8_16 hb s hk8

end

#print axioms seed_ok_8_16
#print axioms blk0_ok_8_16
#print axioms blk1_ok_8_16
#print axioms blk2_ok_8_16
#print axioms blk3_ok_8_16
#print axioms blk4_ok_8_16
#print axioms blk5_ok_8_16
#print axioms blk6_ok_8_16
#print axioms blk7_ok_8_16
#print axioms blk8_ok_8_16
#print axioms blk9_ok_8_16
#print axioms blk10_ok_8_16
#print axioms blk_all_ok_8_16
#print axioms root_ok_8_16
#print axioms rad_ok_8_16
#print axioms cellScalar_ok_8_16
#print axioms fullRadius_8_16
end Uniform2754.ChainDetailed.Product
