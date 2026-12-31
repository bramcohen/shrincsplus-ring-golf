import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell9_16Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `9_16`. -/
def valT_9_16 (b k' : ℕ) : ℕ :=
  if natLeBool (b + 1) 12 then
    if natLeBool 6 b then
      if natLeBool 9 b then
        if natLeBool 10 b then
          if natLeBool 11 b then
            if natLeBool (k' + 1) 10 then
              if natLeBool 5 k' then
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    0x10000000000000000000000000000000000000000000000000000000000000
                else
                  if natLeBool 6 k' then
                    0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    0x10000000000000000000000000000000000000000000000000000000000000
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x3329c7c333da028fa5bc20dc7d17ffb3890f2aee27ad5fe82e8bb3588bd30
                  else
                    0x134304e3f053c1837d48ee116a75756aa9707fae82c721aa82695507a64fc
                else
                  if natLeBool 1 k' then
                    0xbe9775233bff4863d09d6f3aadf2b93c64e3fa0df512abbce5a4c9270d8
                  else
                    0x1bc607f21fbec8fcf8e60b19fb07c28660baa2708c69e2b8cd3b333634
            else 0
          else
            if natLeBool (k' + 1) 10 then
              if natLeBool 5 k' then
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0x91dc480b5460d592b8e2843cb02b293c651b2570f2805cee89b1f302af0b
                    else
                      0x5a2a903cfc2168e77b24035297786b6f4a6cac5ef5cde3adabbdda3f0892
                  else
                    0x3577e18c3a99655716ea5c0b2de313c1e9c28d2ab89f84c7cfea0c3eab53
                else
                  if natLeBool 6 k' then
                    0x1df2c3a5d7309417213a4b3dd6dbbba5bb3a5682bc49e9c6c6b62cba521e
                  else
                    0xf6db9c9dcb1f84b9e7382c2c6eaa2e8e9bba1cd7d8e9c2e30cc7618eea5
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x6f15a89b3e787a279e9f2c3dbb47c59511c0b741010b123f452548b3b62
                    else
                      0x26bec57ad9a6b7619c5b5025c36a0320ab55a66df46922c0db9b70438f2
                  else
                    0x74f3c3c34f8fc484295899fdbb3255ae3d70b9204895072b235b149b02
                else
                  if natLeBool 1 k' then
                    0x2e44377ff26bfd8be03022b1e8a28cc53f84fc9e326c0eca74164e8ef
                  else
                    0xc1b37845ee01e68fa7a7f130b2ae0c80824f5fa5735de5c6bf0c9e
            else 0
        else
          if natLeBool (k' + 1) 10 then
            if natLeBool 5 k' then
              if natLeBool 7 k' then
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    0x4248ddb56b2ff5fbaaa8cab6ed887e3f2e3439119f1db07e2117ae6f85
                  else
                    0x27d72ef5866db4362117704e1f273240a9f49b5b5b62da150fc0a1b809
                else
                  0x16de40440e6b75b86e075726e6375250a6244c0e250c5ed766eee464cf
              else
                if natLeBool 6 k' then
                  0xc53438b49b510cac8c5e00e37aada83f73888f181d74422afd25b95c8
                else
                  0x60f697f290cc7c1c47d5d9ecabd0f79a319bc5555b100352da0753ffd
            else
              if natLeBool 2 k' then
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    0x29228add2605c8b2a70e292737fc9d3d7225f3971a845d37bdb8d2f13
                  else
                    0xd40fda8a53ade2732723e163fbd179f2dd3919b2f6de142a3ed57bba
                else
                  0x23dae6e490aa432a504e03e28261152763231a49708f1a4bb7eef964
              else
                if natLeBool 1 k' then
                  0xd4753dec1775185269ca153e4f0454d7c739e6dc91d5994000fbe0
                else
                  0x3635c219397c221b076b871b74c1047fc2ae981f7f0b1d9d6f8c
          else 0
      else
        if natLeBool 7 b then
          if natLeBool 8 b then
            if natLeBool (k' + 1) 10 then
              if natLeBool 5 k' then
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0x1583142dd3593384cb64ba2b26a7f5d2ad9de8c1fd17fdf1d2a0793a
                    else
                      0xcd2aa5acc316ad0876db12ec5d37a0701ccf1a8d3b5d97d04fd369f
                  else
                    0x74b8aa10fad248abd790bf75394d3d78dc2f7c99e2e4846dce09581
                else
                  if natLeBool 6 k' then
                    0x3e4e1548e0ccae99e7c67e06d424b856bd49f36468476afabfe8b55
                  else
                    0x1e4f173e02c3b385e208a121892f1abff6ad7f7c0d5d55464978701
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0xcb3a1c7a7c69f679a2a44ff11869a9cc74be0d1a046c0798630a6a
                    else
                      0x4089de53b2b47a47f6eb317e646f044ebc1d1ced44533209840859
                  else
                    0xabb938798ba36cf5a473f8c0702c5d1464352e752da07fe51b5d0
                else
                  if natLeBool 1 k' then
                    0x3f7328447d2a05b7c23efef2fc89327ca6643eea9a7ed78d6b60
                  else
                    0x10042d681f0351f58c5512bdf26ecb96eb9312823a056b260c
            else 0
          else
            if natLeBool (k' + 1) 10 then
              if natLeBool 5 k' then
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0x66f73eeb641c48e9ac20af89535be27844bf28b47abdf91385f1c
                    else
                      0x3d31f469ba15dbf5a0626c7cddcac1c22612401d239ee3448cf09
                  else
                    0x22b13c714a855fa4c11607077e54c2d5afea08bcf82b2c9d66225
                else
                  if natLeBool 6 k' then
                    0x126ff009331981327d4981613026a10f548db1bf9f82f87e3f87f
                  else
                    0x8ea88eb60384b329aa4b53e8b0c432c460d69bbe7665249776aa
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x3b4192b30a5c8c326efacffa65db2ff1955ad520cc064c9800f1
                    else
                      0x12855697d2dd382989cac9239c09a837ff4fe946336d6701aefd
                  else
                    0x2f83157b534281feb4998d95f15801c244c61d2e8a05ace44f4
                else
                  if natLeBool 1 k' then
                    0x1198a58d2fd29f36d01bd2ff08ccf1b5fec4b5cf23e0b871cd
                  else
                    0x4a20adecf5e33ecb40fd44e9d22821d85c6c0a32655a2f7
            else 0
        else
          if natLeBool (k' + 1) 10 then
            if natLeBool 5 k' then
              if natLeBool 7 k' then
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    0x1d10c5ae6e368855e89ce1a41b22601e1219cca997cc58e99f1
                  else
                    0x113c180327dc63b544a5b087004a19bd00f426892c50afcd5f8
                else
                  0x9bf1a719631bd09f5eeb5da41aa7d09a8ea8e50b99877db32d
              else
                if natLeBool 6 k' then
                  0x52a7ce7b3532a5f7577f11724b42de27ba71a110d021ffb028
                else
                  0x27db2392c79170291c7d1725554439325bba5f83018ca02d02
            else
              if natLeBool 2 k' then
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    0x1080d14fe895c1cb1f507cc4d951305f0cc627b5f4a6572752
                  else
                    0x5245aa9143ac71054cdda28ba1a3595229293e09d59a5e91f
                else
                  0xd2c8c6928299048544d635b11a848129d67b7ae01ce6b603
              else
                if natLeBool 1 k' then
                  0x4e1651587185c4dd638465c652416972f8286a2392ce1e1
                else
                  0x148d2b9197a08a07b8cf829c56e43d591018890092534
          else 0
    else
      if natLeBool 3 b then
        if natLeBool 4 b then
          if natLeBool 5 b then
            if natLeBool (k' + 1) 10 then
              if natLeBool 5 k' then
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0x8115ba2648e226cad16e30438ad6bc554ca9bd78ae4a9640
                    else
                      0x4c8793bf7511d199ecc0b5a1bed82b080b5cc39b0ddf2307
                  else
                    0x2b458327bb98b10ee5ca05c60ed7e4f6cc404c0c3b16af35
                else
                  if natLeBool 6 k' then
                    0x16ee85346ba8d8dcb448ab6b86fde5134451c2de233e96f1
                  else
                    0xb0e4d6aa5fb941fc72d5bc9a6c8af2ea33e5e39f29c1773
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x493c7b1ef85a66cc66e6778b14347da685b1d1d31864a4d
                    else
                      0x16d0f21a52729924ec8b422939805013906278640af7cf9
                  else
                    0x3a7487b5d4542eb4a9ed66c47868147d14ab987ec1eed2
                else
                  if natLeBool 1 k' then
                    0x15a7c910fa501d974478862fd50bfa619d19af9e6e1a1
                  else
                    0x5b3138902fa811ad153f3b8a57bb211f73f6471789
            else 0
          else
            if natLeBool (k' + 1) 10 then
              if natLeBool 5 k' then
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0x23cc84588dfef4dd4ecf7717d8d99b50f92162553dd222
                    else
                      0x15395973e107f128085b766b6cd26f82b4969c68c7e540
                  else
                    0xc002bc3243b15a39ff0428d87371c00c8d0185694a269
                else
                  if natLeBool 6 k' then
                    0x65c1e4f510d1b98bfab6a49f2c6d110959e61136b9ea7
                  else
                    0x310f72d0e17fc3cabf52c0da4a7145fe5213b3ba3516f
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x144fe9dfdf6908a2177c7b9b9823cef85786da56b81fe
                    else
                      0x65413465e01ec4dd41767bad323056c64547bdc0b150
                  else
                    0x10371465a6d6736c878bf780cd34666c68b586e2e0de
                else
                  if natLeBool 1 k' then
                    0x60185fbcc2c71840520eaab96c48a4f56704cec4c7
                  else
                    0x194a2b603af374533a7dbf50096935301eeb5685
            else 0
        else
          if natLeBool (k' + 1) 10 then
            if natLeBool 5 k' then
              if natLeBool 7 k' then
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    0x9ee0424b16e644e92554323eae4d4a1a827e8b9576b
                  else
                    0x5e365675e20c716817581e936f823548043cdbeaeec
                else
                  0x354869f7e48ff1f8ac41aed786a73e12465d708cd5f
              else
                if natLeBool 6 k' then
                  0x1c3ed3618e9787e6ec834ee6395310623fd8c00170f
                else
                  0xd9f62cd629c2fbdd53748e69ff9f1af87f135d38c8
            else
              if natLeBool 2 k' then
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    0x5a487c44db73bee9748de0c26f4f62197c098e14d6
                  else
                    0x1c267628afef1471f42723b86f06e56d5db958ce3d
                else
                  0x483da6ce74aa3ff875919742a0e7958ac31cb96eb
              else
                if natLeBool 1 k' then
                  0x1aae534023409eb299bd43d117f8ec58fa8ecb63
                else
                  0x703b2ae58cf173d1db1e2fa89784bd4710ce3
          else 0
      else
        if natLeBool 1 b then
          if natLeBool 2 b then
            if natLeBool (k' + 1) 10 then
              if natLeBool 5 k' then
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0x2c31c62c0687b4b3d03d874f2b274a5d76a899b38
                    else
                      0x1a36f1c134c9b7b9347b24c119d6df241132aa9eb
                  else
                    0xed4aa3f91895a0bcb7c9a5b44b2907ccb30a0c5a
                else
                  if natLeBool 6 k' then
                    0x7dd57281b20badc08ac9ac608290689293d1fcc4
                  else
                    0x3cb6bfde87439de9d1b3fba897f73a10e2450262
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x1929560637c45ab711fe0a1f8afc599a93a68db4
                    else
                      0x7d9e7353293f35058dc9b8445d024b48981358d
                  else
                    0x142c47a4ccb68a2ffd614327c0a003422122512
                else
                  if natLeBool 1 k' then
                    0x76d680021a8fff5ee81548ce069d92ec9df6f
                  else
                    0x1f329f5680db66acd90376dc57b4c2795bb
            else 0
          else
            if natLeBool (k' + 1) 10 then
              if natLeBool 5 k' then
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0xc80689af5ca48571d021587c80849b959573ac
                    else
                      0x7667584b0d6d0f94a8b063b924dca7ab858382
                  else
                    0x42dcfb8d980179c299d52756128d5d8bb04ed6
                else
                  if natLeBool 6 k' then
                    0x2367ad02fb06e35fa68f4c94d9a61953f83220
                  else
                    0x11117cd79c8c5abf5d9ccfaca19ccae23e6d13
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x713a021bfdbca99d03c9ab257f7a7a99febf1
                    else
                      0x236d8e0d7468c142319a22c7a4b8f6ec5d778
                  else
                    0x5aea52be3ea985534887a1a8b80e760641ad
                else
                  if natLeBool 1 k' then
                    0xf6d2ed7619eb422f16aff8e2ca10fb48b0
                  else
                    0x0
            else 0
        else
          if natLeBool (k' + 1) 10 then
            if natLeBool 5 k' then
              if natLeBool 7 k' then
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    0x36632eadb9d13be362ec469b2bcb33e1433a
                  else
                    0x1fe19b04767705843fbe67724ee952122d4a
                else
                  0x11c6e1bc9df0ba3dbe6771ccccdc0786f3b1
              else
                if natLeBool 6 k' then
                  0x9409503763767ca0e5b4c3d6b091799bf85
                else
                  0x459872b35d4b53bb2fdbd74046ad8d963bc
            else
              if natLeBool 2 k' then
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    0x1bb2f86a7f558e5cad9bc403af52ff5b5e7
                  else
                    0x7ff953317c807d233a120846fce5ace849
                else
                  0x1061838554fc2f60d19197f8f8d7025d3a
              else
                if natLeBool 1 k' then
                  0x23493a7a8b28f595835904ae02a0c794
                else
                  0x0
          else 0
  else 0

theorem seed_ok_9_16 :
    ((List.range (9 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (9 - k')) (valT_9_16 11 k')) = true := by
  decide +kernel

theorem blk0_ok_9_16 :
    checkBlockStep fullLow 9 16 0 (valT_9_16 0) (valT_9_16 1) = true := by
  decide +kernel

theorem blk1_ok_9_16 :
    checkBlockStep fullLow 9 16 1 (valT_9_16 1) (valT_9_16 2) = true := by
  decide +kernel

theorem blk2_ok_9_16 :
    checkBlockStep fullLow 9 16 2 (valT_9_16 2) (valT_9_16 3) = true := by
  decide +kernel

theorem blk3_ok_9_16 :
    checkBlockStep fullLow 9 16 3 (valT_9_16 3) (valT_9_16 4) = true := by
  decide +kernel

theorem blk4_ok_9_16 :
    checkBlockStep fullLow 9 16 4 (valT_9_16 4) (valT_9_16 5) = true := by
  decide +kernel

theorem blk5_ok_9_16 :
    checkBlockStep fullLow 9 16 5 (valT_9_16 5) (valT_9_16 6) = true := by
  decide +kernel

theorem blk6_ok_9_16 :
    checkBlockStep fullLow 9 16 6 (valT_9_16 6) (valT_9_16 7) = true := by
  decide +kernel

theorem blk7_ok_9_16 :
    checkBlockStep fullLow 9 16 7 (valT_9_16 7) (valT_9_16 8) = true := by
  decide +kernel

theorem blk8_ok_9_16 :
    checkBlockStep fullLow 9 16 8 (valT_9_16 8) (valT_9_16 9) = true := by
  decide +kernel

theorem blk9_ok_9_16 :
    checkBlockStep fullLow 9 16 9 (valT_9_16 9) (valT_9_16 10) = true := by
  decide +kernel

theorem blk10_ok_9_16 :
    checkBlockStep fullLow 9 16 10 (valT_9_16 10) (valT_9_16 11) = true := by
  decide +kernel

theorem blk_all_ok_9_16 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 9 16 b (valT_9_16 b) (valT_9_16 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_9_16
  · exact blk1_ok_9_16
  · exact blk2_ok_9_16
  · exact blk3_ok_9_16
  · exact blk4_ok_9_16
  · exact blk5_ok_9_16
  · exact blk6_ok_9_16
  · exact blk7_ok_9_16
  · exact blk8_ok_9_16
  · exact blk9_ok_9_16
  · exact blk10_ok_9_16

theorem root_ok_9_16 :
    ((List.range (9 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_9_16 0 k') (Cell9_16.scalar0_9_16 k') else true) = true := by
  decide +kernel

theorem rad_ok_9_16 :
    checkCellRadii fullLow 9 16 valT_9_16 Cell9_16.rad9_16 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(9, 16)`. -/
theorem cellScalar_ok_9_16 :
    checkCellScalar fullLow 9 16 valT_9_16 Cell9_16.scalar0_9_16 Cell9_16.rad9_16 = true :=
  cellScalar_of_parts seed_ok_9_16 blk_all_ok_9_16 root_ok_9_16 rad_ok_9_16

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell9_16.rad9_16` for Product cell `(9, 16)`. -/
theorem fullRadius_9_16 {b : ℕ} (hb : b < 11)
    (s : Fin 9 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_9_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell9_16.rad9_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 9 ≤ 28)
    cellScalar_ok_9_16 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(9, 16)` (`k = 0`, `i = 8`). -/
theorem scalarRootBound_9_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 9 => nuLawProd (0 : Fin 3) 9 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 9)
      Cell9_16.L9_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 9 ≤ 28) Cell9_16.V9_16 fullLow_template_le
    (cellScalar_ok_9_16 :
      checkCellScalar fullLow 9 (Event.width (0 : Fin 3))
        valT_9_16 Cell9_16.scalar0_9_16 Cell9_16.rad9_16 = true)

end

#print axioms seed_ok_9_16
#print axioms blk0_ok_9_16
#print axioms blk1_ok_9_16
#print axioms blk2_ok_9_16
#print axioms blk3_ok_9_16
#print axioms blk4_ok_9_16
#print axioms blk5_ok_9_16
#print axioms blk6_ok_9_16
#print axioms blk7_ok_9_16
#print axioms blk8_ok_9_16
#print axioms blk9_ok_9_16
#print axioms blk10_ok_9_16
#print axioms blk_all_ok_9_16
#print axioms root_ok_9_16
#print axioms rad_ok_9_16
#print axioms cellScalar_ok_9_16
#print axioms fullRadius_9_16
#print axioms scalarRootBound_9_16
end Uniform2754.ChainDetailed.Product
