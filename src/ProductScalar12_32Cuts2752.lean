import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell12_32Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `12_32`. -/
def valT_12_32 (b k' : ℕ) : ℕ :=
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
                      0xab6dd7a2ff9aaa9b15217939c9766ac2cf0faae5bb4a90
                  else
                    if natLeBool 10 k' then
                      0x6ce65d598f8dc0611f5fd21baa4c1120990ea3fb6c69ac
                    else
                      0x43407ac64850b9c1433efb4a575f78d9e3e300138360a0
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x2814019323f6dbf65d4df81043da94568f045c7502b87d
                    else
                      0x16ccaa551b0f5f6e9a4184cdaea1847af81fa4a25d5d69
                  else
                    0xc2c23d7aacff8a7cece1ac191fe4eecea49f1daec86b4
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0x5ecaeceeb386b9cd087174259dbcb21e376cada1013f6
                    else
                      0x27c50d6d678f5cce841d68d739797ddd0b37684a0faaf
                  else
                    0xca9892648011e248136adfa2193097f4a365352dd59a
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x21fb87dac066990931a14fc6051434f22a2f0f55d8c0
                    else
                      0xe22fb068705c3086a2076da248342273edb30cb432
                  else
                    0x5c431a81cea0eb37d4272198d37a8347a75a2b37
            else 0
        else
          if natLeBool (k' + 1) 13 then
            if natLeBool 6 k' then
              if natLeBool 9 k' then
                if natLeBool 11 k' then
                  if natLeBool 12 k' then
                    0x517f60d0b0cc9e4ef0c592fa7512cc844c90be02600a
                  else
                    0x34fa8cafaf45299838ff30d59b5b6b9fc60835dca17c
                else
                  if natLeBool 10 k' then
                    0x21a8669ffa89e27b5e38563630de5800cd2a2130d01b
                  else
                    0x14c9acc0a3fbdfd89373b9b96d4c35a05e24e9a7213f
              else
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    0xc63c5b8fba2d4d574a9057c5fe093f70a7ea5cfab81
                  else
                    0x70c95292327e835f024c74b99413f57925c3675a7cd
                else
                  0x3c399f6f208f9f3e53abf993a013583ea01d97efa65
            else
              if natLeBool 3 k' then
                if natLeBool 4 k' then
                  if natLeBool 5 k' then
                    0x1d518884d86e8ee6f718ec7d2d46f69e567aaa85c2c
                  else
                    0xc4dca4854a6319336ad48e2201bad765e87eecfe8b
                else
                  0x3eb5239eac010a17ec4ae5dbd78c5e3701cfe640be
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0xa8729431983ecc5c02a8b9e2f2a116cb9eeac9d2d
                  else
                    0x45ff5cdaad3ea2ae736ea526d59d3345bd38cc9d
                else
                  0x1c82b4c55d834c2945cc01367f943db72d230c
          else 0
      else
        if natLeBool 1 b then
          if natLeBool 2 b then
            if natLeBool (k' + 1) 13 then
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      0x193b1c3d7f92a60ea1e747dff899d19a8c91bac040
                    else
                      0x106769c54a85afca1e5b0c7cfb7d62f9bfa73096c7
                  else
                    if natLeBool 10 k' then
                      0xa6c4eca1aebc138e4a43fcd7a39c4322ebfa8e05e
                    else
                      0x67042679c067b2a8bc1ade2235ce2563d5184cc13
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x3d68b5c8b0a3f9d4d768fdd7ccb4ba708929707e5
                    else
                      0x22f1f9504c80f7260763d7d3a4419008cf7eb2835
                  else
                    0x12a9eef3815b320f8a0803422a34c06b07377251b
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0x9168e0f171051a9d2ea8246928d0ae1dcee2e7de
                    else
                      0x3d0afe564033a7b51d3c9588eee52ef768138a16
                  else
                    0x137427274f47b3b54a151fbfb99a7845226eaf50
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x344d063f4a507bbbea0537e22e414b52e0dcf39
                    else
                      0x15b52298c932c8bb02ec9b10ac976d0239a9b2
                  else
                    0x8d3d1c2585b88c71e1aff8002a9a5b2e143
            else 0
          else
            if natLeBool (k' + 1) 13 then
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      0x7e6a70d66d0f745c6895f27134bb188c90ac3d7
                    else
                      0x521aa0a28fe7898365ea5efbe591f39eccce077
                  else
                    if natLeBool 10 k' then
                      0x341f73d7cb6a365dba11cdaa3dec14b9d60c048
                    else
                      0x202cf38ed6b72d66a6e07ba8864198a717a843b
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x132c46ea923006121a829f1169823f96dd078f2
                    else
                      0xae9392fbc0b546ac3af6efe33f82a445ab9429
                  else
                    0x5d4e28ff05bca2d0cb3f534069245817ad492c
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0x2d845a74f04b0f9491304cbdfff8b51ebdc0fd
                    else
                      0x132f3c45e9f10a62608e919f62921574eae646
                  else
                    0x62a9409367101b4e0640d88a9bbe2412608e5
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x10d6be756a0591ce537a5a0b7bb4707f27dae
                    else
                      0x4722d83f6451031f4a5c16ed83a121f16c1
                  else
                    0x0
            else 0
        else
          if natLeBool (k' + 1) 13 then
            if natLeBool 6 k' then
              if natLeBool 9 k' then
                if natLeBool 11 k' then
                  if natLeBool 12 k' then
                    0x277d215e05365939b63e64c718a86d3f3f0ae
                  else
                    0x1980db260ec5d3b5e63efb62d76e451828c20
                else
                  if natLeBool 10 k' then
                    0x1015a2201ecc7e26693925b481938450114d0
                  else
                    0x9d9ece0a23b892fdb476aa3115e203bb7128
              else
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    0x5d0510830501505e1a4a4f495227504c4b1c
                  else
                    0x3449a8fbf5d08efff414b9ab695c4970bbee
                else
                  0x1b7d54ec0abeca7f149306f189fe274c99bc
            else
              if natLeBool 3 k' then
                if natLeBool 4 k' then
                  if natLeBool 5 k' then
                    0xd1914617c9426a7a65b5b85338add0095da
                  else
                    0x551491a156a43d7fafa9761bc1c6fad23a9
                else
                  0x19769db7212eec2dd83d9d3e6370a1c27fb
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x399ff6670a507e5ccc0f8c19108822131c
                  else
                    0xa2b6dfd0a01b72e05185b9f74045fdbf
                else
                  0x0
          else 0
  else 0

theorem seed_ok_12_32 :
    ((List.range (12 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (12 - k')) (valT_12_32 11 k')) = true := by
  decide +kernel

theorem blk0_ok_12_32 :
    checkBlockStep fullLow 12 32 0 (valT_12_32 0) (valT_12_32 1) = true := by
  decide +kernel

theorem blk1_ok_12_32 :
    checkBlockStep fullLow 12 32 1 (valT_12_32 1) (valT_12_32 2) = true := by
  decide +kernel

theorem blk2_ok_12_32 :
    checkBlockStep fullLow 12 32 2 (valT_12_32 2) (valT_12_32 3) = true := by
  decide +kernel

theorem blk3_ok_12_32 :
    checkBlockStep fullLow 12 32 3 (valT_12_32 3) (valT_12_32 4) = true := by
  decide +kernel

theorem blk4_ok_12_32 :
    checkBlockStep fullLow 12 32 4 (valT_12_32 4) (valT_12_32 5) = true := by
  decide +kernel

theorem blk5_ok_12_32 :
    checkBlockStep fullLow 12 32 5 (valT_12_32 5) (valT_12_32 6) = true := by
  decide +kernel

theorem blk6_ok_12_32 :
    checkBlockStep fullLow 12 32 6 (valT_12_32 6) (valT_12_32 7) = true := by
  decide +kernel

theorem blk7_ok_12_32 :
    checkBlockStep fullLow 12 32 7 (valT_12_32 7) (valT_12_32 8) = true := by
  decide +kernel

theorem blk8_ok_12_32 :
    checkBlockStep fullLow 12 32 8 (valT_12_32 8) (valT_12_32 9) = true := by
  decide +kernel

theorem blk9_ok_12_32 :
    checkBlockStep fullLow 12 32 9 (valT_12_32 9) (valT_12_32 10) = true := by
  decide +kernel

theorem blk10_ok_12_32 :
    checkBlockStep fullLow 12 32 10 (valT_12_32 10) (valT_12_32 11) = true := by
  decide +kernel

theorem blk_all_ok_12_32 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 12 32 b (valT_12_32 b) (valT_12_32 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_12_32
  · exact blk1_ok_12_32
  · exact blk2_ok_12_32
  · exact blk3_ok_12_32
  · exact blk4_ok_12_32
  · exact blk5_ok_12_32
  · exact blk6_ok_12_32
  · exact blk7_ok_12_32
  · exact blk8_ok_12_32
  · exact blk9_ok_12_32
  · exact blk10_ok_12_32

theorem root_ok_12_32 :
    ((List.range (12 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_12_32 0 k') (Cell12_32.scalar0_12_32 k') else true) = true := by
  decide +kernel

theorem rad_ok_12_32 :
    checkCellRadii fullLow 12 32 valT_12_32 Cell12_32.rad12_32 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(12, 32)`. -/
theorem cellScalar_ok_12_32 :
    checkCellScalar fullLow 12 32 valT_12_32 Cell12_32.scalar0_12_32 Cell12_32.rad12_32 = true :=
  cellScalar_of_parts seed_ok_12_32 blk_all_ok_12_32 root_ok_12_32 rad_ok_12_32

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell12_32.rad12_32` for Product cell `(12, 32)`. -/
theorem fullRadius_12_32 {b : ℕ} (hb : b < 11)
    (s : Fin 12 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 32 b s (111 / 100)
      (fun i => (valT_12_32 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell12_32.rad12_32 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 12 ≤ 28)
    cellScalar_ok_12_32 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(12, 32)` (`k = 1`, `i = 11`). -/
theorem scalarRootBound_12_32 :
    CellCommon.ScalarRootBound (1 : Fin 3)
      (fun j : Fin 12 => nuLawProd (1 : Fin 3) 12 (j.val + 1))
      (fun _ => Reentry.ZProd (1 : Fin 3) 12)
      Cell12_32.L12_32 :=
  scalarRootBound_of_cellScalar (k := (1 : Fin 3)) (Or.inr rfl)
    (by norm_num : 12 ≤ 28) Cell12_32.V12_32 fullLow_template_le
    (cellScalar_ok_12_32 :
      checkCellScalar fullLow 12 (Event.width (1 : Fin 3))
        valT_12_32 Cell12_32.scalar0_12_32 Cell12_32.rad12_32 = true)

end

#print axioms seed_ok_12_32
#print axioms blk0_ok_12_32
#print axioms blk1_ok_12_32
#print axioms blk2_ok_12_32
#print axioms blk3_ok_12_32
#print axioms blk4_ok_12_32
#print axioms blk5_ok_12_32
#print axioms blk6_ok_12_32
#print axioms blk7_ok_12_32
#print axioms blk8_ok_12_32
#print axioms blk9_ok_12_32
#print axioms blk10_ok_12_32
#print axioms blk_all_ok_12_32
#print axioms root_ok_12_32
#print axioms rad_ok_12_32
#print axioms cellScalar_ok_12_32
#print axioms fullRadius_12_32
#print axioms scalarRootBound_12_32
end Uniform2754.ChainDetailed.Product
