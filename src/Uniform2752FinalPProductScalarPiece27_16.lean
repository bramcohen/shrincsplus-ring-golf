import Uniform2752FinalPProductFullLowDefs
import Uniform2752FinalPProductCell27_16Defs

-- W20 scalar measurement v1 ScalarPiece27_16
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `27_16`. -/
def valT_27_16 (b k' : ℕ) : ℕ :=
  if natLeBool (b + 1) 12 then
    if natLeBool 6 b then
      if natLeBool 9 b then
        if natLeBool 10 b then
          if natLeBool 11 b then
            if natLeBool (k' + 1) 28 then
              if natLeBool 14 k' then
                if natLeBool 21 k' then
                  if natLeBool 24 k' then
                    if natLeBool 26 k' then
                      if natLeBool 27 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      if natLeBool 25 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 22 k' then
                      if natLeBool 23 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                else
                  if natLeBool 17 k' then
                    if natLeBool 19 k' then
                      if natLeBool 20 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      if natLeBool 18 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
              else
                if natLeBool 7 k' then
                  if natLeBool 10 k' then
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      if natLeBool 11 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 8 k' then
                      if natLeBool 9 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                else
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
                        0x33d4a093335803f93211efa7e72f386509edb371ab81170c6b7625f08c25a
                  else
                    if natLeBool 1 k' then
                      if natLeBool 2 k' then
                        0x13f314bba638a60f030c08941ba0a3230870266a504b65e8e686c2d49c215
                      else
                        0xfa2e769fade9450208d021d290270cea968247122703fb7b61bf8417a31
                    else
                      0xf6075eb774c51fee05cb806fc4b7817cde87dcebe5f1af45e7d3e16eaf
            else 0
          else
            if natLeBool (k' + 1) 28 then
              if natLeBool 14 k' then
                if natLeBool 21 k' then
                  if natLeBool 24 k' then
                    if natLeBool 26 k' then
                      if natLeBool 27 k' then
                        0x11b49a438271cd49ed205d77cba01045f0b9f313d112b995a9847adf2eff901
                      else
                        0xd62da81a176492b7ff57b2be36b4eaff23519b7d74b11bc2891f98e73c50ff
                    else
                      if natLeBool 25 k' then
                        0xa14e497d336acc38bdd56427930dafaed7a4b414a1f024221bf612f6b6b25d
                      else
                        0x78fc61f0bed39e375d35910fb5591538e50e9fd4bd27d3fbe18a0b9aa60340
                  else
                    if natLeBool 22 k' then
                      if natLeBool 23 k' then
                        0x5a5812d5bf7fbf3a000756257cd82ee36492d59e1b3d4fe9b0965f57c82d0a
                      else
                        0x432483e36b6d41c373c7db945203918543c587631663155c44ea44e0d1f173
                    else
                      0x31a4d6c47dfb0dd3bf25a92a7acb681a629459774cf7158fdd900fb4465743
                else
                  if natLeBool 17 k' then
                    if natLeBool 19 k' then
                      if natLeBool 20 k' then
                        0x24807085283730de0cc9ef03922c0abbad4ad1c1235a8dad2b2a6922810740
                      else
                        0x1aad190cc54b9385c71d4f9037d53ec2b7d212e4a384cb51e869c55925da9c
                    else
                      if natLeBool 18 k' then
                        0x135dbdadf1aca7f8184e821be2721d7c3021e518d1427b737c4ed3eb269bc8
                      else
                        0xdf4e18e7673ccc4ff7744ef51525be8a0e9543f2cfa4524ed2750bff1e81a
                  else
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x9f9f8324c3b2e4aab2a9de46eb3614bfdc28557a9c0590d6818d7b30775e8
                      else
                        0x7110e2ec10ee716e1c3049a99208532f520dc5825dd4bb6ecabad2f1dd738
                    else
                      0x4f443ddbfd7d5a339c27bb8ceb1dbf7f9c2aa84e02fb7ce1599a23541478b
              else
                if natLeBool 7 k' then
                  if natLeBool 10 k' then
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0x36eb760a93f96a2c81d077c565a598e3e8cbda94d724fe8cbfdef94ba4c6e
                      else
                        0x2588f9d5f11a202db396d5be98e8fe4e97f134bd950d2a38c64914274e68b
                    else
                      if natLeBool 11 k' then
                        0x193ea20ba597c7f168502a9b854656ecadb7831f2af196c61688fd215316b
                      else
                        0x10a7ac7788ee65206ead048dd417cdff5905f5ece23fea08f82ad8334e1f4
                  else
                    if natLeBool 8 k' then
                      if natLeBool 9 k' then
                        0xabb6616834e1576dc30eaaff44d402435ed53b72982e2416c5e2a0ca3f75
                      else
                        0x6b69b9c52cf9394953c389a866a1a0587f2fe54aab00c5e84340f6484566
                    else
                      0x40a4f998d67da6145ce6ec432fddc5a4edb888ff035de871f9d27e395b98
                else
                  if natLeBool 3 k' then
                    if natLeBool 5 k' then
                      if natLeBool 6 k' then
                        0x24e891596d4bbe72f7338079f819faf3712afe0353f7871e82ccd4790e4f
                      else
                        0x13851046fca7eaf69ff492d60d95925e199f13528fdc1bfc0377aa306983
                    else
                      if natLeBool 4 k' then
                        0x922daa97384d590d268fa157119ca25bbbc13d3801dce386a4ad7fb35bb
                      else
                        0x369e5d0b13f7389cf7d3fe3ea8757eb364cd5fe26575c7bb6b0f3694b82
                  else
                    if natLeBool 1 k' then
                      if natLeBool 2 k' then
                        0xc1c8fcdc6557c69178f501ec8152152fd409775d02ef19897a646badea
                      else
                        0x89cbcd3479f7be9423dd7e955fd45f45b2f94b66dd03c7092316d0437
                    else
                      0x573c3c233f76466589e142212a56fedff3825e229e1a73d2ea98672
            else 0
        else
          if natLeBool (k' + 1) 28 then
            if natLeBool 14 k' then
              if natLeBool 21 k' then
                if natLeBool 24 k' then
                  if natLeBool 26 k' then
                    if natLeBool 27 k' then
                      0xe63f2c64c30e7df8cdac62b30134c7a499d87ff23a705a95ffe3801c406e
                    else
                      0xac6e5960c96ad9f72ad08368d27d1eb07bb0ae0b2f6f2d83c8115a91d37f
                  else
                    if natLeBool 25 k' then
                      0x80af3cfbd515c3c4cad1e7aa5a083b5d84f1aafb6c4ea233a7435979c413
                    else
                      0x5facde22a9c6aa47fe87489cbe0818527a01b41c41bdf41cbf24f35dc60b
                else
                  if natLeBool 22 k' then
                    if natLeBool 23 k' then
                      0x46d7a13ae75e478af4083ace1dae6cce45c4bfaefcd90416776517c7a82b
                    else
                      0x343882af30f2472301088f1301eb10b561b9bfca67689bca25bdef6b500c
                  else
                    0x264e4dc825132a081b6db6501573e03115199e89434a9c1fc8b0320895f6
              else
                if natLeBool 17 k' then
                  if natLeBool 19 k' then
                    if natLeBool 20 k' then
                      0x1bf29deb67bc17003fb1b9e30f7618a92ab89ebbbf2d29c534350e9097b3
                    else
                      0x1444f2514b201f232ae01e358b6372b30cec8505617740b75f6366035e9d
                  else
                    if natLeBool 18 k' then
                      0xe9a7c0973a7039247f0fd250f85a9f725c612982d9d00d0f6549a1d87f1
                    else
                      0xa71995097b06400a1d5c2db76b27db497a51a79473e528b7926914de565
                else
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      0x7682c2a18fe3acb94acafd6fa2cfe6d69e1a8a1e7ebdb5c519a625e42de
                    else
                      0x534285ee7c6f909e90079deaf44b85453c8a61b47c65685c94cdac06b92
                  else
                    0x39dd92b4e460e6484f13f2151428224244d7e28f278e8697ee62e3f8e49
            else
              if natLeBool 7 k' then
                if natLeBool 10 k' then
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      0x27b7b2df8ac03f8c17734be9db5affb3bc2e40b43dcef31530e87680c40
                    else
                      0x1addd45b0e90db1191cc160ed337db0b3f63f7a5eb2a66228398e7b9f77
                  else
                    if natLeBool 11 k' then
                      0x11dcc4e59f7ca80c1392efe588fec57cf1f6b739fc1dd5f25785575328b
                    else
                      0xba1b256c3d2fd58f10a55fb59115411479ec6305d296e1a052a08a0f9f
                else
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0x7622ddee3be55c10213e311d496b6369585e1817f785204f075f076885
                    else
                      0x489f3a102f779abb38a7e9226b907473a082ab8ef394893bc80e331a45
                  else
                    0x2ad1e05bdc510a32cda07a90142b4f4b4b238f13a7d077184adff01fe3
              else
                if natLeBool 3 k' then
                  if natLeBool 5 k' then
                    if natLeBool 6 k' then
                      0x17dbbbb811f55c4d6d932eb515571606dba2c45b0dc1fa298cfb27a843
                    else
                      0xc3fdd3e810bde076a9a0bb5afc8f3e5ea9e460ef848a5d2c02c6a767f
                  else
                    if natLeBool 4 k' then
                      0x5864389bb64f7ccfd5292618a22870ea3e06eb9b52083c2a2f68acb61
                    else
                      0x1f734f97f0a99f4625e6163211bffc96eb68c0071d8ef528de352357f
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x67e4824b0d030fc403550ba4de23be927066bcab21b54fce08063805
                    else
                      0x3c542432f1b4387cb757088e8e18769e3ba62e56fc49353bf09aa22
                  else
                    0x2ec919925d121983663c7dfb55fecbee92ef36334a1f9db814140
          else 0
      else
        if natLeBool 7 b then
          if natLeBool 8 b then
            if natLeBool (k' + 1) 28 then
              if natLeBool 14 k' then
                if natLeBool 21 k' then
                  if natLeBool 24 k' then
                    if natLeBool 26 k' then
                      if natLeBool 27 k' then
                        0x87dd5fa125c2addb33f7ac937480e66c412200b100195332c98e39567a
                      else
                        0x656ff3de07e75c65153a5bea8d5940b3d4a3bf5e758729da725c211c0c
                    else
                      if natLeBool 25 k' then
                        0x4b76e3406aad7a5d80b84fe8de4c1dea1f15e31b8fbea198df81500497
                      else
                        0x37ecf6113bcc04b854c2a61f9316b68dc51be2788c8e129c382d29edfe
                  else
                    if natLeBool 22 k' then
                      if natLeBool 23 k' then
                        0x2945b171c1aab9ff847d94ad4c85a0922d184d8be5312a642a8aa6506c
                      else
                        0x1e51b77348ebcd8d2d83534631aa9aa7bf932ec176daef892f0d1c7685
                    else
                      0x16295d9855f814a6fb42d54035b840fafaed6e105d54cf4b71799f5715
                else
                  if natLeBool 17 k' then
                    if natLeBool 19 k' then
                      if natLeBool 20 k' then
                        0x101c195a4b1b6f308056d3fc0b8222034e4a1ce9c3198ad954c0b910c8
                      else
                        0xba3af63401f0ecace0a57523f42db194d60c12fd93e505cecb4e9b683
                    else
                      if natLeBool 18 k' then
                        0x85a4e949c29dffaf8f8e7201e3f2bc62b53f1e7bfd9600e4ab357fdb0
                      else
                        0x5f2ef41e3aa5df889f1d5898d8fb88a49a0e7971259febd68d57b1d66
                  else
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x433740c1522ec5c248035cff4372a267cdea6709f98eb3b4532cb7e9d
                      else
                        0x2f026bbb190fe40fbe54df0c626e6bf6a9e422b1bf58213444faa7299
                    else
                      0x208421421ec3c2523b009699dc22f6b53ad42691a7d97bc3bd5662595
              else
                if natLeBool 7 k' then
                  if natLeBool 10 k' then
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0x1634b4144d41ec7ef9d7e9c042f65372cc261bd970c1a7f821622a6fd
                      else
                        0xef0b432a21f4a744c14cb6a9b8370aee7c7a63bf13c8379c50442a7a
                    else
                      if natLeBool 11 k' then
                        0x9e0374d999dcabd2c2b44f09f4214bc31a38712173962c64314b8fa1
                      else
                        0x6640a36e9c135cbb65ec84cc6ba62b1cfb905920c8e6c51bb684e3b3
                  else
                    if natLeBool 8 k' then
                      if natLeBool 9 k' then
                        0x4076a83eba42becaf91b9ced056a967d82e2e169143dcbcf1fc7f0e8
                      else
                        0x275383f19687f211076c170972036e5043d3a2e552f9dcfae430e250
                    else
                      0x16fce3af58484bf037b8b6656c9cb25fd83cb94aa4ace5467f524834
                else
                  if natLeBool 3 k' then
                    if natLeBool 5 k' then
                      if natLeBool 6 k' then
                        0xcae05a9247c89c2e49027e681802e936cf855a1e9dc055d2c6f195d
                      else
                        0x66e53a6cbe69d6560e2a951b13c0d449e8c47ebe946b01f76e2119d
                    else
                      if natLeBool 4 k' then
                        0x2dae0ff30bc0c3d374863330461312214693da1f4c40799bf00cf19
                      else
                        0xfe528dc7479d287bf0e9511156df3e698653e89f3b6540fa7c6c28
                  else
                    if natLeBool 1 k' then
                      if natLeBool 2 k' then
                        0x32b623b7a172b28a59cd49e4f8bb7d63d754fe535b13d0e7cdb8c4
                      else
                        0x1d25cd752313ace6aaf55b81107d3bcae9c71d30ebe0c76c8c721
                    else
                      0x17072f1ee18198d8f45a9f5e8895bf31c362f5fa2ead5ea22b0
            else 0
          else
            if natLeBool (k' + 1) 28 then
              if natLeBool 14 k' then
                if natLeBool 21 k' then
                  if natLeBool 24 k' then
                    if natLeBool 26 k' then
                      if natLeBool 27 k' then
                        0x45621886e9c4e21225c7e199ed46818f52283aeb890934f8492e5fba
                      else
                        0x33ba0f2098b22104c20187789d1c4d09a22d24f39a52712fbf081310
                    else
                      if natLeBool 25 k' then
                        0x266cbab189e84dad408fe61e02a9a77135fd5f2c4b65e6a2d28a5f3f
                      else
                        0x1c6e9f9db688ca80b4df8ed541175e26f35b354b5b81338af5247e2e
                  else
                    if natLeBool 22 k' then
                      if natLeBool 23 k' then
                        0x14f2f2bfb358581fd2475321f9897157d247a991faa5dec9b1c86f6d
                      else
                        0xf5d3382387e71372bcad3e4be5d018355dba1e026d2cd0832454e0d
                    else
                      0xb3605edb053614595b4249d16b17075d158770117f92ed7e36191cd
                else
                  if natLeBool 17 k' then
                    if natLeBool 19 k' then
                      if natLeBool 20 k' then
                        0x82293ae88ec39601f4e3bd9ffe643b8e10e11e6861a7832985143ee
                      else
                        0x5dde3b1b32e626a6f67d3a72083f2d93ad438abdd22de43ea4a9739
                    else
                      if natLeBool 18 k' then
                        0x433b7be786c654f98a4cd3aa0300d1e897d7c80d238e92ca1da6175
                      else
                        0x2fc9853fdcae9e6c2fb518a58c317cef90665dfd0799050707858dd
                  else
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x21aca82aada8c3cf88aa2e08bb85a99dd2953476e19dba641038d28
                      else
                        0x177faaa1eed18537c0f1448d5891705ca9625f720e519a4b72efea7
                    else
                      0x10372df363ab2cbee912f7a4f39b66b886142f19c84e93efb20e891
              else
                if natLeBool 7 k' then
                  if natLeBool 10 k' then
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0xb0bcfc15d038f39f99607511296a67a1ab99a99bdf2f717c0e8df2
                      else
                        0x76978fc350e5996086c38f49e8b4e636ec1ece2ac0e0742fa6bb16
                    else
                      if natLeBool 11 k' then
                        0x4e2a7d9d671db0fa0321de09fa6c4c1e8224d449eb016b045a4f7d
                      else
                        0x326c78a89fa3c247f1befe6962e3345c28652f7f32f7f78313cf40
                  else
                    if natLeBool 8 k' then
                      if natLeBool 9 k' then
                        0x1fade94b12e633397549afc3d9305584088ece74951e603740a009
                      else
                        0x13406cd3145b776b198a95de34cc8e5c99896b759924daf9176371
                    else
                      0xb34283159a588c4d11db50ef9b517aaa1bf827213bf9ccec544df
                else
                  if natLeBool 3 k' then
                    if natLeBool 5 k' then
                      if natLeBool 6 k' then
                        0x625bc89e9085af30f2fe2c98ba103712ac224f5927c6346fbb536
                      else
                        0x318e803e7fb7e782fff96d6d79265095549b9c31da733bb445694
                    else
                      if natLeBool 4 k' then
                        0x15cd04c0b288f2b5078bd3a5ee9d6271f7d5866fbc0242caab48c
                      else
                        0x77a42a3bf75bb01d09ac33ca786a549770d2b7c43a60a02e53fe
                  else
                    if natLeBool 1 k' then
                      if natLeBool 2 k' then
                        0x173b50f4bf18e78d08b411a3ed2f2676f881bf263ba97947165c
                      else
                        0xd4ba31243aca66276a5c7dde018a33d8802ef94df8a64189e3
                    else
                      0xae573d4728d54ea3ac3be39843af8f7fa080f6f4cfc26fc3
            else 0
        else
          if natLeBool (k' + 1) 28 then
            if natLeBool 14 k' then
              if natLeBool 21 k' then
                if natLeBool 24 k' then
                  if natLeBool 26 k' then
                    if natLeBool 27 k' then
                      0x20e0a0686fdf16c72b347572da61628fa30d25db99cbc26a192ae4
                    else
                      0x187d79fa71b4eee54912fdb42c1a2ef47296ebf0cb7c6cdc9157d6
                  else
                    if natLeBool 25 k' then
                      0x122d26e01d5fdd44acd1750282e92863420d23674aa2802f7f4892
                    else
                      0xd6ff8783f2ad5917d3dad5525a8c0dc20d2f6677df82480ee50fb
                else
                  if natLeBool 22 k' then
                    if natLeBool 23 k' then
                      0x9e43e7ffdd7da802cd8e84ea9f8753c2ef25738509e31a40c121d
                    else
                      0x73f5fb02e56c9edf78ffdf5ce518e2ccd700d34bdf92c4bc6c43f
                  else
                    0x548821a787e9e8af01bf1bf95b5f5c7ba1ffb6bf0d2355b492886
              else
                if natLeBool 17 k' then
                  if natLeBool 19 k' then
                    if natLeBool 20 k' then
                      0x3d46a37b413f6db3674a26ab63866f0bc5877635a05b3361c784b
                    else
                      0x2c24b2d96d8cf4a67389c09fba1e8828f37b04c5e72ee0b26cd6f
                  else
                    if natLeBool 18 k' then
                      0x1f95224f6fd8f339c6631c0b6c4983d0c319968af7fec01eaf795
                    else
                      0x166c285f63a7129f8226f7fcda040740a97aa960290e8276411e2
                else
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      0xfc824cd0cf443e2489e637b88554501bdab5ae2d3eaec0cdf8b1
                    else
                      0xaffcf9ce559768a0907c32f7daf5110ebab952c1e49c7b78f8bd
                  else
                    0x794952e73358dc9a975f096711ad447bf21acd9e4396dff37a4a
            else
              if natLeBool 7 k' then
                if natLeBool 10 k' then
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      0x52829f98d47e7f8e4fbe03d10b3898c3f062730603afc594e082
                    else
                      0x37497d5be7fbf3b35a08ad29fdd4550fdb48116c0cc052af90c1
                  else
                    if natLeBool 11 k' then
                      0x24631c551d5f2c258bf1ea2ee16ae49ced9c354a426adcc3c074
                    else
                      0x176fcb5e348840787546047853b8ec00b469fd4b96238155a3bb
                else
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0xeb35a4665a794cec2dd20800d8c288db4ceede97835a86d4566
                    else
                      0x8eb1bb02de540dcf4fee19bcc40d56057a6967793fb5f0d9b2b
                  else
                    0x52e4a09f6ea74f419d66c72dc630a587ba6e747edf9926c6121
              else
                if natLeBool 3 k' then
                  if natLeBool 5 k' then
                    if natLeBool 6 k' then
                      0x2d655130bd1c7d684d2dab673672c9d3aa285663c9ed3daa20e
                    else
                      0x16d3450bb00db700aa929fddc30a543ec969683a4754920da2b
                  else
                    if natLeBool 4 k' then
                      0xa04ec59068977ea193adcbf2f0a41f6a0ce848bcdaaa4ee9b3
                    else
                      0x36dc044d93de3986f015313d001eb688268a4dbb63d9928838
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0xaa1f8c1dbd415e81efe30c1fd0eb3dbec55fd8c77416a0824
                    else
                      0x6167f681faa51bfbd3483613c77df8188554ee56522da890
                  else
                    0x4fe03fa15cf94952527b9dddc58bfdcabe6751a1e11aa7
          else 0
    else
      if natLeBool 3 b then
        if natLeBool 4 b then
          if natLeBool 5 b then
            if natLeBool (k' + 1) 28 then
              if natLeBool 14 k' then
                if natLeBool 21 k' then
                  if natLeBool 24 k' then
                    if natLeBool 26 k' then
                      if natLeBool 27 k' then
                        0xf1a59f3f5493f612bf4146d59f9d816cbb7dab9ab1c4318541d
                      else
                        0xb3f9e1236728cd2e8899f00e56ddf1f3ba59a110aecce2aa537
                    else
                      if natLeBool 25 k' then
                        0x858eea1f7b0690bbc1554d3f1c6e717a7ac38b84cddc8a811f6
                      else
                        0x62b910dc8fba4f22ad656ef79131d4c3e3d371f8c1407784f03
                  else
                    if natLeBool 22 k' then
                      if natLeBool 23 k' then
                        0x48a9829372b291eb9b73edd11c4f36f3e2ae2b94fe87002d162
                      else
                        0x353b67d3f5e221dcc8076d809bf42bc1be07e135e2688f0b1bd
                    else
                      0x26cc8b6fa7dfbc8b4f01e9140f4a17c71ca62880a78b99d3321
                else
                  if natLeBool 17 k' then
                    if natLeBool 19 k' then
                      if natLeBool 20 k' then
                        0x1c1ef2dc90c561ead0c0e9443286476a2ebeb8b209d03902fe5
                      else
                        0x144167d83be48a26fa651ec5ffb9e8001ffaccfdd9d439dc8ca
                    else
                      if natLeBool 18 k' then
                        0xe7d641d75d7d3d56eda1963c315bba97eb0ab4d5a3780f0e65
                      else
                        0xa492862bf017352532e39015d4426f675b8d397e5461ae8bf5
                  else
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x73d0ce64dcadc39087dd60768358393d7404d8df6e6aa40540
                      else
                        0x50b4fb53b4740b4c1a8b14109a2369dde744836f72335348e7
                    else
                      0x379cee75098ac5f51b1a673b00c0edfd2f3f7650e36c2fc94e
              else
                if natLeBool 7 k' then
                  if natLeBool 10 k' then
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0x25d3dcc7448c82baf1dc3c56a834fd95c35c6e84d8f3ceb311
                      else
                        0x1957d8a5093e5c67642efeab0dba8939a1eae893d230538a7d
                    else
                      if natLeBool 11 k' then
                        0x10ad57f0a9de0ca0c6218e8e5dbf0e7df47d70729bee38c4db
                      else
                        0xabd727808054a2226fd8fbd6ea8047a716f87b14933c36940
                  else
                    if natLeBool 8 k' then
                      if natLeBool 9 k' then
                        0x6bc53e41e00fe38f1ef26e4721965fa06c0fb98fb374e6426
                      else
                        0x415f100ef9689d4a16504c5e114f1ee5451fc67a358ae3364
                    else
                      0x25f8346d0826380f69a4e19505626558ec4fb79dcf818978e
                else
                  if natLeBool 3 k' then
                    if natLeBool 5 k' then
                      if natLeBool 6 k' then
                        0x14ca6cf45baac93aaa80126585c3034d9c7c57f41fd11b853
                      else
                        0xa73c5319c5625a4109d2972be9d6adff14d8c22a4982f7e4
                    else
                      if natLeBool 4 k' then
                        0x4966224777c6b22c2bd53fb24eeb0bbdebefb4580614e989
                      else
                        0x191d90e4b7221f3b6c1d1443c5efb916ba5d2bdd2c64a5b1
                  else
                    if natLeBool 1 k' then
                      if natLeBool 2 k' then
                        0x4de256ebf3103e7efa665d8b5bacab64d1b84ba8ff609eb
                      else
                        0x2c98883281452bb2ff5601d0fa086a6ccd5b4297deba5e
                    else
                      0x2491cc93c08378f5f1be089910ba4a65040fc9906e59
            else 0
          else
            if natLeBool (k' + 1) 28 then
              if natLeBool 14 k' then
                if natLeBool 21 k' then
                  if natLeBool 24 k' then
                    if natLeBool 26 k' then
                      if natLeBool 27 k' then
                        0x6ea4448734da1f556a2633b3c14809ff1a50201ca0be8d00f
                      else
                        0x5267aa0f8d0a149b39918b3eb2cae42437fa319a8031e2381
                    else
                      if natLeBool 25 k' then
                        0x3d26e64c308ed95ed2af5108acaf6bc2a9b0579ec82ff8142
                      else
                        0x2d33be1542367395b3f0333f8d7cd9c2561c6ce9621abad8d
                  else
                    if natLeBool 22 k' then
                      if natLeBool 23 k' then
                        0x214512f96a94914e6603fad1876309100300b66e42a3f1f0c
                      else
                        0x185f9a50389838507a79892c64ccc95aa0ef04f1b628b5d84
                    else
                      0x11c3d934c470dcef92123a26624d767c0b8cc83e6d6c72505
                else
                  if natLeBool 17 k' then
                    if natLeBool 19 k' then
                      if natLeBool 20 k' then
                        0xce038bf7a20f62e368371920e733376aead842c97ae816c1
                      else
                        0x94647f966d76991825ebd247c1dd34c95988656d42a347ef
                    else
                      if natLeBool 18 k' then
                        0x6a274c4ea17a2569f2c1856b80aa6eaa22a8d9a4cf97779c
                      else
                        0x4b5ad6fde1565e0ab7670e2e4fa448e17031d5931d311564
                  else
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x3507c41ab699f260d22a7b57b694d7be58a62da4492aaf4a
                      else
                        0x24f47067e0934c68553d6f93aa0153070692e2b2ce5b1040
                    else
                      0x1976fd91d28b5bb2cccb588f9b0253d54cdc0cef1eaef771
              else
                if natLeBool 7 k' then
                  if natLeBool 10 k' then
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0x115236d2f6c01068c1f2d7223285bac3fe7f08d9b40aa0db
                      else
                        0xb9acc951c3e51b5c9143bd021c4cacca7fd13ab6c2fb34b
                    else
                      if natLeBool 11 k' then
                        0x7a2f7581659fcdadf904b092a54747ae3ad16814651e53a
                      else
                        0x4eb030dea7466f59e464cad8b77ece1c80a6e7e4ff3f32e
                  else
                    if natLeBool 8 k' then
                      if natLeBool 9 k' then
                        0x3159bc191f8cf077e419f0e84f9674397199850cd6ac19e
                      else
                        0x1def8582eff7a951a04e40bf26cd645a921001543b2b843
                    else
                      0x11634f0b6738015f92631f396399a4795d94aae8cf13b55
                else
                  if natLeBool 3 k' then
                    if natLeBool 5 k' then
                      if natLeBool 6 k' then
                        0x985743d93151a68949c563e9baa9f89ea5f06948c8e8f8
                      else
                        0x4c97322e1f9096611fb6878c52c9d19f974fd4f987c695
                    else
                      if natLeBool 4 k' then
                        0x219e1873ee0545bad7d866c5f75c8943626c38d86a882c
                      else
                        0xb8129556063b25023c643a9e75d9226473e3ac2b39c12
                  else
                    if natLeBool 1 k' then
                      if natLeBool 2 k' then
                        0x23af66c6243532f30437f382c1f742d9ffb389a05ed27
                      else
                        0x14730d0f88e2e7660809c27ac044b6f1b68404cc72a2
                    else
                      0x10bf1b8f4b98c835e972565b6b5dfa8bb391b01bd7
            else 0
        else
          if natLeBool (k' + 1) 28 then
            if natLeBool 14 k' then
              if natLeBool 21 k' then
                if natLeBool 24 k' then
                  if natLeBool 26 k' then
                    if natLeBool 27 k' then
                      0x32adbf04eb757da08712e5e8265ee489c49577dc51b3cce
                    else
                      0x25c024eacb35c0503bc7d912efbbf2a281e8ebdd581a5ec
                  else
                    if natLeBool 25 k' then
                      0x1c04bd425fa5fea922cb2fd45ada13ca4f7d3bb9aa44cd9
                    else
                      0x14b6ba28590d14ee3e987f8d93fb9c5feb922aba3453547
                else
                  if natLeBool 22 k' then
                    if natLeBool 23 k' then
                      0xf3f88ea318bf792e3c8c8dc22a78e79b5dbe02b2ed5551
                    else
                      0xb2c2dce18d0c4cee046417405feee440621235f23d83ec
                  else
                    0x8250807b82fdc4b1afbcace047346667ebc2e3ec71a9f8
              else
                if natLeBool 17 k' then
                  if natLeBool 19 k' then
                    if natLeBool 20 k' then
                      0x5e774937637a25c91befce4c34a484bc85d2c67f4d4984
                    else
                      0x440e4e0ad6aa2d164fb1d614a0c63dc34db873dcc433b0
                  else
                    if natLeBool 18 k' then
                      0x30b15d29eeabd7c6cc7e401d7a0bea00d149cb5503d5b5
                    else
                      0x2292619247a64cb021750fb007b9be7d83383b2feab2f6
                else
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      0x1855951932d2ca1487975e2c638f0746b4af85cf97986a
                    else
                      0x10f60a56dad3e3c77132b6887eb18bb6f70f3bd6c1ec22
                  else
                    0xbb0a671db879b1c043b238acd230be9a8dc9036a00542
            else
              if natLeBool 7 k' then
                if natLeBool 10 k' then
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      0x7f4106e6e0a800469a040860630611a49bd68bdd63613
                    else
                      0x55470fe937644e492b12d2af12f92af9883b9ec966238
                  else
                    if natLeBool 11 k' then
                      0x38220349d83e379a62800eba37bed4e3e3c0993b7c5cd
                    else
                      0x24292109794e20438a03232b3e17e54d9cd33b7544b1f
                else
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0x16afaee74848ae76a014e196904c487b2d24b1e464e34
                    else
                      0xdc43ed0bd2027a1edeaa0d610668cda81e782a879a9b
                  else
                    0x7fff7d99ea25361eb5d88ae710c5a8d59e257eda632f
              else
                if natLeBool 3 k' then
                  if natLeBool 5 k' then
                    if natLeBool 6 k' then
                      0x4620fb0582a8911fca03f8cc2c5793863309ed508c35
                    else
                      0x2348b28b361a7f5775e890d8ca28a0ed217791a65a92
                  else
                    if natLeBool 4 k' then
                      0xf80ed95dbd47d59a42b36f3d0f699aaf6e7e56ef76e
                    else
                      0x550b07703e0fca1d78b731b3f6c1e3cb8fba4c45d2a
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x108d2a38d9f635a803166c6c0e6e0752755269e76a0
                    else
                      0x99ac616f0bb581ae71fca81e544cf63248f02edda
                  else
                    0x7b4a44145e6b9749235094db21d9d0256d38ca4
          else 0
      else
        if natLeBool 1 b then
          if natLeBool 2 b then
            if natLeBool (k' + 1) 28 then
              if natLeBool 14 k' then
                if natLeBool 21 k' then
                  if natLeBool 24 k' then
                    if natLeBool 26 k' then
                      if natLeBool 27 k' then
                        0x17658cfba097a038ff80f51c8ffe6165e8a56864f7216
                      else
                        0x116ece3133dd205ad146576e8c65ba7e34b8506765c51
                    else
                      if natLeBool 25 k' then
                        0xcf134d4d3a88da62888c76ab1b3db45f2282022ac483
                      else
                        0x9921b79771bcc73acdbc67ab664c0586f45a767ab5c3
                  else
                    if natLeBool 22 k' then
                      if natLeBool 23 k' then
                        0x70c23b3c4b3250a8f5a1554d12165634503c345b9a93
                      else
                        0x52a5141a4e5dd03e4c8ad0de3a4dde70fde7d669ca15
                    else
                      0x3c4405bd2df52139b59249006db73798830f25d3d9ac
                else
                  if natLeBool 17 k' then
                    if natLeBool 19 k' then
                      if natLeBool 20 k' then
                        0x2bb382775a44ccce9289042463886b251ebc4f544d30
                      else
                        0x1f7e81789167b0cd7359a7fdb5aae926784eb29d267d
                    else
                      if natLeBool 18 k' then
                        0x168a9e5762f8b1b670b72d465cce868eab349ab57ddf
                      else
                        0x1002a43447b55d6e736360eb8c904d700c80ef340d2e
                  else
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0xb4610a9a95f065f198a5e7c9e1780cd0fd3a4bedb96
                      else
                        0x7dc6d8cab52b2db529fe0952c9bcbe60c9479065f03
                    else
                      0x56ba11f6bbfa7c9a6754d731af1933ab2aeaf8d17b6
              else
                if natLeBool 7 k' then
                  if natLeBool 10 k' then
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0x3b086b31c79022235b7afad9f81ad07d37ec65f8303
                      else
                        0x27948f1670ddf4ec8aa316e10419b3d0291af213d03
                    else
                      if natLeBool 11 k' then
                        0x1a115888dcd55be47c0b78cb6e2f9c88ef671e72300
                      else
                        0x10cd9ad8eeca8dee365e9cb58a4052fce0f3ed04b50
                  else
                    if natLeBool 8 k' then
                      if natLeBool 9 k' then
                        0xa8c9527cc33864612ed16c95323b75d0fd66dcf4d3
                      else
                        0x668139b93e514c05132b340bac46c345f6afbdcebf
                    else
                      0x3b9f244698a60b06e3882ef364aa9f104956a6788d
                else
                  if natLeBool 3 k' then
                    if natLeBool 5 k' then
                      if natLeBool 6 k' then
                        0x20b3f30dbe8b8382738404610982e40a3ec6d8a1e8
                      else
                        0x107a43075fbc8225ad4f70a8b474a50f056e0a0675
                    else
                      if natLeBool 4 k' then
                        0x74132ac12c9b9ae7e8cb562af357c949b733f3e76
                      else
                        0x27ebc1391cee2f3e49f35e9a3b6420ae228673c9b
                  else
                    if natLeBool 1 k' then
                      if natLeBool 2 k' then
                        0x7d14ce82f1d997bfb50849507d079a3e2f7c1a6c
                      else
                        0x49963cfb8a1dc6010e0f1458123b8901650252f
                    else
                      0x39bdb07f69fc1d61637bc4cfebe96ee7be1e8
            else 0
          else
            if natLeBool (k' + 1) 28 then
              if natLeBool 14 k' then
                if natLeBool 21 k' then
                  if natLeBool 24 k' then
                    if natLeBool 26 k' then
                      if natLeBool 27 k' then
                        0xafd7fe6bc6d40ca85b9bd6b653ab3ef6feb2bc4e32
                      else
                        0x82a3aef2211afcd7814ed446b544d565e06c2e9243
                    else
                      if natLeBool 25 k' then
                        0x60b436d8aa8cae4a1509c0cd334a6438d1a3c4ac89
                      else
                        0x474d7c8cc838840b693c5e178f646b9a0ea082ba3b
                  else
                    if natLeBool 22 k' then
                      if natLeBool 23 k' then
                        0x345968275e1268ad5c019c99e9f7c4e14d22896347
                      else
                        0x26414d92ebcd79045a70c2ae20e13940187cbd0b26
                    else
                      0x1bd0277ab7094a74ada135d439f093337f3d4eb81b
                else
                  if natLeBool 17 k' then
                    if natLeBool 19 k' then
                      if natLeBool 20 k' then
                        0x141ba70678a9be866e42e18eb45eca085f9aabb481
                      else
                        0xe728d453c4e389c81fc2f58613f90ef64a6cd9336
                    else
                      if natLeBool 18 k' then
                        0xa4f1b3d5b78710fc2cdc231a335f152f2ff8d76a9
                      else
                        0x74caa4374f67c41eff9dd901d2f4122aee096ccc9
                  else
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x51fb3ba031d95be7f64160886b5a2e9ff197531a9
                      else
                        0x38fb8ffcf2c1de7ee04893ae0a13828570c4a4aae
                    else
                      0x2729cb62bd58ea8578e91a2f9a11319abc6cb22c6
              else
                if natLeBool 7 k' then
                  if natLeBool 10 k' then
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0x1a917b176153b4fdce42e40a2a880cb55733f567b
                      else
                        0x11c076e6a386a9efa6d9d1e10bd8fdc89aa94ba36
                    else
                      if natLeBool 11 k' then
                        0xba630c1db030f788590ef4845bac7e390d270731
                      else
                        0x77af860403c74b3ea1c4a1d4f9dba71fcfc1141f
                  else
                    if natLeBool 8 k' then
                      if natLeBool 9 k' then
                        0x4ad4fdf373fd831853399956e7e3c7e5f26f0373
                      else
                        0x2d3debb4eefc78dd9b09983fc27f0a8c73effcd9
                    else
                      0x1a2e751cf1657ebc950eefd3406fc52b2b8dd155
                else
                  if natLeBool 3 k' then
                    if natLeBool 5 k' then
                      if natLeBool 6 k' then
                        0xe4663cf996d67283e40829d4c67896113ad34bc
                      else
                        0x7236cca0ddc7f70404c8bb468615614b7ed2406
                    else
                      if natLeBool 4 k' then
                        0x31bfde24793dea7a28dd1b827b7a2bbdf690645
                      else
                        0x10c8fae3cb66da70c426f456f5fa11311b1b124
                  else
                    if natLeBool 1 k' then
                      if natLeBool 2 k' then
                        0x31a452095c30555132cc0ed3ef7c222cf8cd4f
                      else
                        0xbe2e97bad46cc85fd08bbb2e11dd7b5ff729
                    else
                      0x0
            else 0
        else
          if natLeBool (k' + 1) 28 then
            if natLeBool 14 k' then
              if natLeBool 21 k' then
                if natLeBool 24 k' then
                  if natLeBool 26 k' then
                    if natLeBool 27 k' then
                      0x49f7f9f6e6ed47e532ef13c7d65c4a02438e09cd
                    else
                      0x36c49bc1521be067d2a85eb75c4ff3722d9cb3ea
                  else
                    if natLeBool 25 k' then
                      0x2865c69114b2295785e0f8a9349d9de289c69a12
                    else
                      0x1dacd49f8af6c31ff6a0ce7445b8eb44baa0b11c
                else
                  if natLeBool 22 k' then
                    if natLeBool 23 k' then
                      0x15b376b613045b131d2e90216b9bb40de595649b
                    else
                      0xfcac34fcf84b0d8ba5d13b5a5687d6c14ddfe64
                  else
                    0xb6e2bb23d34b4c351a6fc2cfa20ba89cfcf3f28
              else
                if natLeBool 17 k' then
                  if natLeBool 19 k' then
                    if natLeBool 20 k' then
                      0x83974ce55259e385f9f5e0b2f4695d6da70df7f
                    else
                      0x5e10452d6081119abdb0ae913b9d3d7cd187ba5
                  else
                    if natLeBool 18 k' then
                      0x42bf9bfbd6f0319021796346e0e673dab94ce49
                    else
                      0x2efa9f5ac25c45cbdfa1c043462204b8eb91709
                else
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      0x20c2b94abf93bfd60cada54d5f2dddf589829b6
                    else
                      0x169b504a7e837f61d6369b45ac7b89528e245e7
                  else
                    0xf69b634942a6237d05123611111d101ca47c35
            else
              if natLeBool 7 k' then
                if natLeBool 10 k' then
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      0xa5ccb9a2dc5bfb022b9cbad83b984b3fc00d2d
                    else
                      0x6da87f888569eee01e5a30883c7a74eea43d54
                  else
                    if natLeBool 11 k' then
                      0x472021d1e8a2fd34e4efefe4103a0d24fb27e9
                    else
                      0x2d0e6bc92ee1b448a86519e4a5688955755a49
                else
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0x1bb8b1c2c9a8fab82d314005d7fe351e59fd38
                    else
                      0x106faf396aec5a0e3b8e9883d0bd10afc2a531
                  else
                    0x9486aa528e482336591ae02add18b44d2bb4d
              else
                if natLeBool 3 k' then
                  if natLeBool 5 k' then
                    if natLeBool 6 k' then
                      0x4e745a2965d233fc89a3aad7fc32c75d09147
                    else
                      0x258c8373651ff7be18433b1494428489e5e97
                  else
                    if natLeBool 4 k' then
                      0xf4c7e0f83785094d33e591991062a7b2c22f
                    else
                      0x494508734db0607f2cfb7386033fb48606a1
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0xa2e775e534085d96c8d8cb59989942722a9
                    else
                      0x1b304137dec75e20fb1a0af8dfaf39537b
                  else
                    0x0
          else 0
  else 0

theorem seed_ok_27_16 :
    ((List.range (27 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (27 - k')) (valT_27_16 11 k')) = true := by
  decide +kernel

theorem blk0_ok_27_16 :
    checkBlockStep fullLow 27 16 0 (valT_27_16 0) (valT_27_16 1) = true := by
  decide +kernel
theorem blk1_ok_27_16 :
    checkBlockStep fullLow 27 16 1 (valT_27_16 1) (valT_27_16 2) = true := by
  decide +kernel
theorem blk2_ok_27_16 :
    checkBlockStep fullLow 27 16 2 (valT_27_16 2) (valT_27_16 3) = true := by
  decide +kernel
theorem blk3_ok_27_16 :
    checkBlockStep fullLow 27 16 3 (valT_27_16 3) (valT_27_16 4) = true := by
  decide +kernel
theorem blk4_ok_27_16 :
    checkBlockStep fullLow 27 16 4 (valT_27_16 4) (valT_27_16 5) = true := by
  decide +kernel
theorem blk5_ok_27_16 :
    checkBlockStep fullLow 27 16 5 (valT_27_16 5) (valT_27_16 6) = true := by
  decide +kernel
theorem blk6_ok_27_16 :
    checkBlockStep fullLow 27 16 6 (valT_27_16 6) (valT_27_16 7) = true := by
  decide +kernel
theorem blk7_ok_27_16 :
    checkBlockStep fullLow 27 16 7 (valT_27_16 7) (valT_27_16 8) = true := by
  decide +kernel
theorem blk8_ok_27_16 :
    checkBlockStep fullLow 27 16 8 (valT_27_16 8) (valT_27_16 9) = true := by
  decide +kernel
theorem blk9_ok_27_16 :
    checkBlockStep fullLow 27 16 9 (valT_27_16 9) (valT_27_16 10) = true := by
  decide +kernel
theorem blk10_ok_27_16 :
    checkBlockStep fullLow 27 16 10 (valT_27_16 10) (valT_27_16 11) = true := by
  decide +kernel

theorem blk_all_ok_27_16 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 27 16 b (valT_27_16 b) (valT_27_16 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_27_16
  · exact blk1_ok_27_16
  · exact blk2_ok_27_16
  · exact blk3_ok_27_16
  · exact blk4_ok_27_16
  · exact blk5_ok_27_16
  · exact blk6_ok_27_16
  · exact blk7_ok_27_16
  · exact blk8_ok_27_16
  · exact blk9_ok_27_16
  · exact blk10_ok_27_16

theorem root_ok_27_16 :
    ((List.range (27 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_27_16 0 k') (Cell27_16.scalar0_27_16 k') else true) = true := by
  decide +kernel

theorem rad_ok_27_16 :
    checkCellRadii fullLow 27 16 valT_27_16 Cell27_16.rad27_16 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(27, 16)`. -/
theorem cellScalar_ok_27_16 :
    checkCellScalar fullLow 27 16 valT_27_16 Cell27_16.scalar0_27_16 Cell27_16.rad27_16 = true :=
  cellScalar_of_parts seed_ok_27_16 blk_all_ok_27_16 root_ok_27_16 rad_ok_27_16

#print axioms seed_ok_27_16
#print axioms blk0_ok_27_16
#print axioms blk1_ok_27_16
#print axioms blk2_ok_27_16
#print axioms blk3_ok_27_16
#print axioms blk4_ok_27_16
#print axioms blk5_ok_27_16
#print axioms blk6_ok_27_16
#print axioms blk7_ok_27_16
#print axioms blk8_ok_27_16
#print axioms blk9_ok_27_16
#print axioms blk10_ok_27_16
#print axioms blk_all_ok_27_16
#print axioms root_ok_27_16
#print axioms rad_ok_27_16
#print axioms cellScalar_ok_27_16

end Uniform2754.ChainDetailed.Product
