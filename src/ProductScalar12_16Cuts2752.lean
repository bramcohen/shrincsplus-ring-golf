import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell12_16Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `12_16`. -/
def valT_12_16 (b k' : ℕ) : ℕ :=
  if natLeBool (b + 1) 12 then
    if natLeBool 6 b then
      if natLeBool 9 b then
        if natLeBool 10 b then
          if natLeBool 11 b then
            if natLeBool (k' + 1) 13 then
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 10 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    0x10000000000000000000000000000000000000000000000000000000000000
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    0x334644b8d95808176dd21adcd76114c3c84d7c3e999deee02a34f979cfd26
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x136051f43c54f096b7c1a4f96965adc42494cedb6c364c799afaa9db3d54e
                    else
                      0xc791878dab8f2df328bcf8ffa2eaa01af797f6fea2ee73bdc914559db74
                  else
                    0x3b2b7376cb7e4c29d96a551cf024128939479324c624cec2f2d5dac156
            else 0
          else
            if natLeBool (k' + 1) 13 then
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      0x21729f53d68073b4b5e9503a1ed0362b8714edbfcd70884a4c05850308c38
                    else
                      0x165d3c6addbbd0befd52bbc5708dc4db172873136d9e78f0eaeb4d6cc797c
                  else
                    if natLeBool 10 k' then
                      0xea75d14b3cb2e35c2b83ad268701a88ac6a6ff95cda6d2a0bf6b66503d65
                    else
                      0x95da6eb981168a02d088a2811b4d42aa3e6bf1269f3704662883e487c82e
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x5cd1174ea242456ba0092464b42740fa8d22308906696efa6a5bb4748e40
                    else
                      0x372d08818a8b7fa2e7091876af256b5927ba5ffa2549d944bfe2e04ee25f
                  else
                    0x1f012279671e6495fca0935f5a318fb330c68dbc981b251478079cb2f2cd
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0x100b4aa4533818e2405a8364b877fb7066aef819855097401e590dd0dc51
                    else
                      0x744e35717ef81ac5161530aa05640be952139a5c7b4cfade01ab4729387
                  else
                    0x291337ac608ae76f09b5649029dd64045509e720371ab7c788c480c69c3
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x7ff2f894aafe741d603cfa8785e661a492f3feb9b3c8260d97e7410167
                    else
                      0x3a77ca9a36e9ff0678b957d72e94ed9af5d79368679c63f4b3c9d4fac
                  else
                    0x1634148addb3e9da440ccb24754373f38ceffa23665412878106117
            else 0
        else
          if natLeBool (k' + 1) 13 then
            if natLeBool 6 k' then
              if natLeBool 9 k' then
                if natLeBool 11 k' then
                  if natLeBool 12 k' then
                    0x116009c35dde709d0c75fcc6b49218bf8ec94c1f2fcf4f038545eee248c
                  else
                    0xb69a7662b9b449d99a4eb26d2e66d6eb1a4da951b303e703ff7cd24061
                else
                  if natLeBool 10 k' then
                    0x754bb078a5a13fc95dd50c8cbcbc6391cec5e30500d39189e7ffb1f98f
                  else
                    0x494e406054827c9fd5de4f445db809ab20ab47f1088588231c27e50eb0
              else
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    0x2c41199f55f24a4e12b38cc18fb09f3a7db6908d46bbe0558fa8f9b9a7
                  else
                    0x198952132ff8b1fbff6bbd058bb4df54b16e8df2e38000d492bd4f604f
                else
                  0xddad75755c596d7ba15fa6c84543aec37d4918d00c410c9ca6e592cf5
            else
              if natLeBool 3 k' then
                if natLeBool 4 k' then
                  if natLeBool 5 k' then
                    0x6df4ab514b216489fc6e43edb7acf938ca42410b48834cbf53580a268
                  else
                    0x2f3e0cc84178d2fd8f65770f912045ffcc7c6fc155e65ef147bd818a5
                else
                  0xf8d503fcbcf10081c5081fd7d7c2d922f58713d622447fb7b1d4ea09
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x2c15e573b7baff1378b17b39049f8b39645cad2d8c5d3bd382df7456
                  else
                    0x124792d6678056f7fb4ebb97af573aa143d1b5876f8884ee4f0b2c3
                else
                  0x742ca44b4aa79efd46d11b8973259673bf2a5fcebc59ffe2cd35
          else 0
      else
        if natLeBool 7 b then
          if natLeBool 8 b then
            if natLeBool (k' + 1) 13 then
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      0x6645ae5c4ae018c898a8673ea151c5cffa37f6c707666366108947f2
                    else
                      0x42bf80e8ca08add1f686d5a83a4d16af48670895ca64af1fb20f2901
                  else
                    if natLeBool 10 k' then
                      0x2a9679cac78821978b473c410245314d91f169b8f32a03de2149a8af
                    else
                      0x1a6d2c0473629cf9979a1e20057ee4eedecebdb5a8126312a7ec05b7
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0xfd509248ebc27ee8b8cc481d05e0f4eeb561ad1219083ca1340c361
                    else
                      0x90f81d0b44da540048b70af7d18b0b2281dd39b909877aa4c443347
                  else
                    0x4df0ba3213dc3c69cae8e1c3125ad8e9c2c5fccea3fde3941891ccb
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0x26433a2a217930427258f1ef3925f6947152c8c32fe158353b206ff
                    else
                      0x103d47a1ea6cb4f8ce52412e590932401d7b83f5abe28bbf3012f7b
                  else
                    0x5437c75577fb502e70479715732014de62000a632bcff724087d6f
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0xe9ce194c1e58407f4e22203409456122b351c47558665667c6e5e
                    else
                      0x60d41f9537d4ef686cc0c66062180315cb94e1d573b090e8f263
                  else
                    0x261754bd002827633b689211cfc911f6ae3b22db24c735f37d
            else 0
          else
            if natLeBool (k' + 1) 13 then
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      0x2232b6256627ed302400452ddd87db6ea570cd9a6206f6f7f5be4e
                    else
                      0x16452a45e25ac8e85b0e342ccfbc0840b83641cb2f1367046450d8
                  else
                    if natLeBool 10 k' then
                      0xe2cb5e43518635c7e9ff8f08474120bf2da529448c82f854174dd
                    else
                      0x8c58a8dd10d90b3ec7458601451ce7f8357e6c38ef784ba59619e
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x53d1d9be7beb070608194910a35ac8ccaa19bdaa23c2ae3d47f59
                    else
                      0x2fcae82c38750e584ef6a81cc4f69d37be7a01b2034fa2eb86213
                  else
                    0x19940852cda7f564fbe30f779a4f533ccabc617bf429cca9f9eb5
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0xc7b4abb682bd017e05299f4009d72887f1180cff153f0d687446
                    else
                      0x54030a76c7c87b2aeabbd04fcf74b0cce619ff9a9ed638121cb5
                  else
                    0x1ad0e0896f44fa63cdb0db812e0d0051181ba58261aae1017e2b
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x4802d40ff35098f95ac2bef494634f79b03053e3fb09f0ceb6c
                    else
                      0x1df126c536663f50f249f1c60735d54c0c43bffde86cb91d68
                  else
                    0xc3814718943bd1e1be26e220979dac1e83761733a33a138
            else 0
        else
          if natLeBool (k' + 1) 13 then
            if natLeBool 6 k' then
              if natLeBool 9 k' then
                if natLeBool 11 k' then
                  if natLeBool 12 k' then
                    0xac86e68623dae1e68decb5d1d68828ecba0c4cf8e0251111fe2
                  else
                    0x70283eac4a77728639fbcd97940bc9dc0bafa367cdd4f53c994
                else
                  if natLeBool 10 k' then
                    0x47417e169aaf71f54c43da867deb7ed58eabcd44db3d7a8461e
                  else
                    0x2c0267939990e96232358f515420a9ecb297c34cb43d5065d66
              else
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    0x1a3acecd58d5793faf7f999adedcada403b9ded7a77db71dfb1
                  else
                    0xeec40bd00942a9f4863547e9c74e5005b338cc2b40dac215a2
                else
                  0x7f7c4d4eb7a13ba4e4b0207ec4be521a78f8ae0fdc079a9e1b
            else
              if natLeBool 3 k' then
                if natLeBool 4 k' then
                  if natLeBool 5 k' then
                    0x3e0dcb2bf81aaa75f20c038f0d60b6e3bd45b11713b198a5bc
                  else
                    0x1a0917f663324130a1eb398577cf1796b2a6185b9008f25a8a
                else
                  0x84a140996b3d5894572661d893ef1afe88e19c760d9e94053
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x163e6d7b58c5cb1202a6488cc4edc8f5d3aabb01769c1b2a4
                  else
                    0x941056316bb56134e31bd3506acc2beb222a0ee1c14a722
                else
                  0x3c663ff5213f407e7172aaa170575b29cc0f1c193f22c
          else 0
    else
      if natLeBool 3 b then
        if natLeBool 4 b then
          if natLeBool 5 b then
            if natLeBool (k' + 1) 13 then
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      0x355992f13bcbbacd83ff4173a17a03250cb8d1514703d697f
                    else
                      0x22ad74e29254a76fb3e94a64b39a6a877b14db1cc97c3f05e
                  else
                    if natLeBool 10 k' then
                      0x160756f9498f5d6a19c66b855457232963c28925c7267e8d2
                    else
                      0xd9a95c1c5ae78c5c573b8799b9fc25ae6cc268ff8405ed90
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x81b6537a2a0b2159083f50e6a382c066f101d7dda0553635
                    else
                      0x49ca0d0279e7df0f22c4668ceb15eb0b8e0584bbc4534379
                  else
                    0x276514d090d97f6179f5e118475a473c28e959602e4ac265
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0x132c82e56a905693e5e36c2426100f274d24e9770064fbd4
                    else
                      0x80b4a2d87ffe1a9a8df34e946569e1b20a49811dc7720f1
                  else
                    0x28fa19e4cbe132767f2cd9f6a5818bea66efd280e2ae0b8
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x6df7221f4d749fcb31cfad1c9c97b17ea57808b9fd142d
                    else
                      0x2dbfa4a95edf9971160d779660b29d6db9317244a65e3
                  else
                    0x12a9acdd142ff213ec2c71d9b25b492e608ef4c2333
            else 0
          else
            if natLeBool (k' + 1) 13 then
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      0x107bbfde3015906e8ff8e2e9a57915b7f807f670cc44c03
                    else
                      0xab6e1c8d62d1b401267103a8af202d92aa842028db6c5b
                  else
                    if natLeBool 10 k' then
                      0x6ce6b81aa32a4a7808f90f96a262c0e3cb82e1687205cf
                    else
                      0x4340d2745ed31c2800a90af3cbb8b01aa9637415a83f42
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x28144ad414618469f5831811f4fbbd9c71bcca972591b7
                    else
                      0x16cce1b5778017440885d2a560cee54911058588adc114
                  else
                    0xc2c4a268bea7673401d1cb1e510f0dcce42f6337e0412
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0x5ecc6d7df8f776b4a473517134df7c98a0a1e68e5bbd8
                    else
                      0x27c5e282f4a5facf5ea76113d1d8792da3a07eccdf0bd
                  else
                    0xca9e83b035a89614fb7f2d83b2d59cf101a369cdb457
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x21fd1a9d6c941ee7b9ff1c1c54f57dcc4f4def12fad0
                    else
                      0xe235af137681c8786f5b061209242c95e34246447f
                  else
                    0x5c431a81cea0eb37d4272198d37a8347a75a2b37
            else 0
        else
          if natLeBool (k' + 1) 13 then
            if natLeBool 6 k' then
              if natLeBool 9 k' then
                if natLeBool 11 k' then
                  if natLeBool 12 k' then
                    0x51821cee88ea953d0c9fd9540cf6b66b43e9f47f1e72
                  else
                    0x34fdb3a09890690998aa647163dd6500d1485f13a105
                else
                  if natLeBool 10 k' then
                    0x21ab56dda0ece085750082e3de9fe4c38cb0a3464c79
                  else
                    0x14cc1e7297fbd1afd9424b285039021a36a2fb1d5332
              else
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    0xc65a55b6152581f429d4cadbbbbe66c5392217c3737
                  else
                    0x70deb78cb6ef92ed82d7acd134930244b4e60e5751a
                else
                  0x3c47cdcfb769caa0f367e19b9fe81a6aa6dc10cf29f
            else
              if natLeBool 3 k' then
                if natLeBool 4 k' then
                  if natLeBool 5 k' then
                    0x1d5a217a2d2f9f6a3b88d12b5d9dd94445aaa360bf2
                  else
                    0xc52679bc5cd5dc442efd57ba95d5702ff286d9e70e
                else
                  0x3ed513cc2a4aecd4344edcc715e59be2dd0aaef0d8
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0xa8f5917012ad95768cdbece8070d72686fbdcaaac
                  else
                    0x461f98c158526dc1c0434aabddef28614900b3f5
                else
                  0x1c83b6cff34e58d02c92c6c82736b0f8527773
          else 0
      else
        if natLeBool 1 b then
          if natLeBool 2 b then
            if natLeBool (k' + 1) 13 then
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      0x1949a342abf413993646e0a80dbbda79b5cbe22b5b
                    else
                      0x1071e55833881f4c929411bdadb3f661c431ad2d8e
                  else
                    if natLeBool 10 k' then
                      0xa73abb88ba5139ce7461551acf22e85731a4428d1
                    else
                      0x6754686a7e1064b8ea50dc0410a4a646acdd8dbed
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x3d9d71f8f34ffb19eff607fd1dcdb140732ef4a09
                    else
                      0x23131b9ea68e79e75ae8232b7963eab535fb25830
                  else
                    0x12bd9116dc9c6d51c1f9f499129027ad09c10aed5
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0x921444f23bfb6cb6e449fb2e7a36b0effd77acd3
                    else
                      0x3d5d6c70aafc6405526afeaac59868ed7c43227a
                  else
                    0x13939ba5726a30a9e22cbdabcd0921a76761b516
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x34bb9b77df7cfd9ba5f7c915d0abc2bee745de7
                    else
                      0x15d50782aa103500dd070c9613b35155b798ce
                  else
                    0x8d923430ffef48c5a69eb6e4b3db6f27be2
            else 0
          else
            if natLeBool (k' + 1) 13 then
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      0x7f45b03d4cbe35168cb388e8df11f3739ea859f
                    else
                      0x528bf2f809b2c6bdfb90692d89f54e7b2f34808
                  else
                    if natLeBool 10 k' then
                      0x3453653f4b944228281e7384c4601c00a63bf4a
                    else
                      0x203f6333bb59ecc89c3384026b949891dc000ad
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x132e1384aa3b5155fec48f4a7262916ada47743
                    else
                      0xae4236096185d1ace9a7eed77017efb3e7c2f2
                  else
                    0x5ce2d30d72ad0ce1ab91e7c4d3ce800e0bcb86
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0x2d274fd01a4479c3496754d3b50bb3b1eaedf5
                    else
                      0x12ef0520efab0752819bb5c08503110de273ef
                  else
                    0x60759aadbfe195bbabfaa4d56250434f3361e
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x1000ae3be645754b82f95515d598f3364b522
                    else
                      0x2f10f7acc0ebb7375123910c0400a9684cb
                  else
                    0x0
            else 0
        else
          if natLeBool (k' + 1) 13 then
            if natLeBool 6 k' then
              if natLeBool 9 k' then
                if natLeBool 11 k' then
                  if natLeBool 12 k' then
                    0x260aa1dec0e1c38e0527cd18e0aa1307c156d
                  else
                    0x1882102400b155cdae710ba225848818da073
                else
                  if natLeBool 10 k' then
                    0xf69a3a4320acd9892d87f4d3b9eadd70f110
                  else
                    0x96871c40c8639fcdb8e74d75595b73bf12ae
              else
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    0x5879062cf87ea1cc7e4c319f7fa1ae2faca4
                  else
                    0x317ac5f90449d5b95e88c02674c666d1e6ef
                else
                  0x19d7599aea4c5d9372ec8dfe59449c262145
            else
              if natLeBool 3 k' then
                if natLeBool 4 k' then
                  if natLeBool 5 k' then
                    0xc32f060f1367c7fb7ed13bac791f81c9ae0
                  else
                    0x4e1a30e157def1ee4b8a52fe95b7111de44
                else
                  0x16bca2cd5a74414a45376e9b540d26174b8
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x2f6d3c525076d3117b56c57a6d82b8fdf4
                  else
                    0x6ba867412cefa9334883769a02807ef8
                else
                  0x0
          else 0
  else 0

theorem seed_ok_12_16 :
    ((List.range (12 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (12 - k')) (valT_12_16 11 k')) = true := by
  decide +kernel

theorem blk0_ok_12_16 :
    checkBlockStep fullLow 12 16 0 (valT_12_16 0) (valT_12_16 1) = true := by
  decide +kernel

theorem blk1_ok_12_16 :
    checkBlockStep fullLow 12 16 1 (valT_12_16 1) (valT_12_16 2) = true := by
  decide +kernel

theorem blk2_ok_12_16 :
    checkBlockStep fullLow 12 16 2 (valT_12_16 2) (valT_12_16 3) = true := by
  decide +kernel

theorem blk3_ok_12_16 :
    checkBlockStep fullLow 12 16 3 (valT_12_16 3) (valT_12_16 4) = true := by
  decide +kernel

theorem blk4_ok_12_16 :
    checkBlockStep fullLow 12 16 4 (valT_12_16 4) (valT_12_16 5) = true := by
  decide +kernel

theorem blk5_ok_12_16 :
    checkBlockStep fullLow 12 16 5 (valT_12_16 5) (valT_12_16 6) = true := by
  decide +kernel

theorem blk6_ok_12_16 :
    checkBlockStep fullLow 12 16 6 (valT_12_16 6) (valT_12_16 7) = true := by
  decide +kernel

theorem blk7_ok_12_16 :
    checkBlockStep fullLow 12 16 7 (valT_12_16 7) (valT_12_16 8) = true := by
  decide +kernel

theorem blk8_ok_12_16 :
    checkBlockStep fullLow 12 16 8 (valT_12_16 8) (valT_12_16 9) = true := by
  decide +kernel

theorem blk9_ok_12_16 :
    checkBlockStep fullLow 12 16 9 (valT_12_16 9) (valT_12_16 10) = true := by
  decide +kernel

theorem blk10_ok_12_16 :
    checkBlockStep fullLow 12 16 10 (valT_12_16 10) (valT_12_16 11) = true := by
  decide +kernel

theorem blk_all_ok_12_16 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 12 16 b (valT_12_16 b) (valT_12_16 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_12_16
  · exact blk1_ok_12_16
  · exact blk2_ok_12_16
  · exact blk3_ok_12_16
  · exact blk4_ok_12_16
  · exact blk5_ok_12_16
  · exact blk6_ok_12_16
  · exact blk7_ok_12_16
  · exact blk8_ok_12_16
  · exact blk9_ok_12_16
  · exact blk10_ok_12_16

theorem root_ok_12_16 :
    ((List.range (12 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_12_16 0 k') (Cell12_16.scalar0_12_16 k') else true) = true := by
  decide +kernel

theorem rad_ok_12_16 :
    checkCellRadii fullLow 12 16 valT_12_16 Cell12_16.rad12_16 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(12, 16)`. -/
theorem cellScalar_ok_12_16 :
    checkCellScalar fullLow 12 16 valT_12_16 Cell12_16.scalar0_12_16 Cell12_16.rad12_16 = true :=
  cellScalar_of_parts seed_ok_12_16 blk_all_ok_12_16 root_ok_12_16 rad_ok_12_16

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell12_16.rad12_16` for Product cell `(12, 16)`. -/
theorem fullRadius_12_16 {b : ℕ} (hb : b < 11)
    (s : Fin 12 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_12_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell12_16.rad12_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 12 ≤ 28)
    cellScalar_ok_12_16 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(12, 16)` (`k = 0`, `i = 11`). -/
theorem scalarRootBound_12_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 12 => nuLawProd (0 : Fin 3) 12 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 12)
      Cell12_16.L12_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 12 ≤ 28) Cell12_16.V12_16 fullLow_template_le
    (cellScalar_ok_12_16 :
      checkCellScalar fullLow 12 (Event.width (0 : Fin 3))
        valT_12_16 Cell12_16.scalar0_12_16 Cell12_16.rad12_16 = true)

end

#print axioms seed_ok_12_16
#print axioms blk0_ok_12_16
#print axioms blk1_ok_12_16
#print axioms blk2_ok_12_16
#print axioms blk3_ok_12_16
#print axioms blk4_ok_12_16
#print axioms blk5_ok_12_16
#print axioms blk6_ok_12_16
#print axioms blk7_ok_12_16
#print axioms blk8_ok_12_16
#print axioms blk9_ok_12_16
#print axioms blk10_ok_12_16
#print axioms blk_all_ok_12_16
#print axioms root_ok_12_16
#print axioms rad_ok_12_16
#print axioms cellScalar_ok_12_16
#print axioms fullRadius_12_16
#print axioms scalarRootBound_12_16
end Uniform2754.ChainDetailed.Product
