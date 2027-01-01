import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell20_16Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `20_16`. -/
def valT_20_16 (b k' : ℕ) : ℕ :=
  if natLeBool (b + 1) 12 then
    if natLeBool 6 b then
      if natLeBool 9 b then
        if natLeBool 10 b then
          if natLeBool 11 b then
            if natLeBool (k' + 1) 21 then
              if natLeBool 10 k' then
                if natLeBool 15 k' then
                  if natLeBool 18 k' then
                    if natLeBool 19 k' then
                      if natLeBool 20 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                else
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      if natLeBool 14 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 11 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
              else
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
                        0x339234ef1cf6aca55120c883eb731ddb04c4bf82cf430bc57d417b2a48d8a
                    else
                      0x13ae892234736647aedd236b5bb1e75ec4391010390061bcaf9e233e6c744
                  else
                    if natLeBool 1 k' then
                      0xe1243eaf630932d192d35c8bb2fbeda26e903863517d49dc3545dd768f0
                    else
                      0xac4ae356aeeaa0f1b96bbc2fb5cc96bb4715d97f7bf6c03101826b2a8d
            else 0
          else
            if natLeBool (k' + 1) 21 then
              if natLeBool 10 k' then
                if natLeBool 15 k' then
                  if natLeBool 18 k' then
                    if natLeBool 19 k' then
                      if natLeBool 20 k' then
                        0x230a17f39603ca82644b9289e14fd1362b1ed781fb0b0c82981dbdee8df657
                      else
                        0x19948a245a2d9c8705f249fcbf27dda326a6c6cb0135265fe782078cb15a09
                    else
                      0x128c7e4a5ade1959c6ee93637f7713c98d9b928806465bd37eaba09c8d9fbb
                  else
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0xd59a70b00c8de470d94f1bb387403fef1133c3858b199b1f0ed2d99b130e8
                      else
                        0x9877f4632392128a22c5442c749ec0eb580eb0e69b05ab8b4695bc04fa1d8
                    else
                      0x6bd32e1756d17c54da16af50aef9545bddbd8c43de50322b79dbc36091a08
                else
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      if natLeBool 14 k' then
                        0x4b74c12d774a3f44c4f25da5776208d432b9549e903b0e74bdbdd83604c6b
                      else
                        0x342c541c057bc848ec46db1c2f6477e69a095ee58112a3d1a62e46eb8384a
                    else
                      0x2393360033e88eb6caec4a498a584b4f21f6d0019b8859db0ca153f7c01ad
                  else
                    if natLeBool 11 k' then
                      0x17dcc6b49fe2ddb9062666bbb9d4dcfa3ae197d1c1121a953ddc2a87ca6cf
                    else
                      0xfb1a60cf2f0400ef86f56a439c84879f658956040365bb1a58971c175ef6
              else
                if natLeBool 5 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      if natLeBool 9 k' then
                        0xa134f669f353a5601537dff8ff4d5aa480dd23a6a5f97a51b45e06543800
                      else
                        0x6464681fcf7fe2e2753a208113b06d1f1b7a36986729ce42ced2637713d2
                    else
                      0x3c16041ca9e223f2bc65181f047a42066a1e9c2d9a75e8398ba4be6b5b2f
                  else
                    if natLeBool 6 k' then
                      0x22103131fbdc9968ec3d862af94b16a50782d4da870ffb25fb5b91901a1b
                    else
                      0x11d7c34ac8c3fae6af5056b594d8de32e2d58e07a45dcf65466fd9c0c4e2
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0x83be7930ead05bd4cdb0d3d4f3c092c0b1b408d581728d8f23c87ef6743
                      else
                        0x300f6de9fbc49a9abc563e2810c60f54f91da51b8a6a9783e69e7be6ae0
                    else
                      0xa1bbd35080cd5bac46370ce6e37a4cbbcb4615350df9561c8c39c1b3c1
                  else
                    if natLeBool 1 k' then
                      0x6136dbcd8ac8260d156f429a57f1fe3a99fb79146ad06cb7816be2f42
                    else
                      0x3868fe2faee9d2505887efd814aff8f397a79c738f4a615c400bf7e
            else 0
        else
          if natLeBool (k' + 1) 21 then
            if natLeBool 10 k' then
              if natLeBool 15 k' then
                if natLeBool 18 k' then
                  if natLeBool 19 k' then
                    if natLeBool 20 k' then
                      0x17a60c8c24c1c8d14dd88b51260d66de28281ea931068f2d07aee3f7e3a3
                    else
                      0x111b00c4bf486e0e09b7e8e0a5619faf4ce70041a3d63383da79fbcf1db1
                  else
                    0xc49f39622db786c077753f674c26636ee41a64aaf7b7a40a77cc7a1ad23
                else
                  if natLeBool 16 k' then
                    if natLeBool 17 k' then
                      0x8c2fd0e29626c6db9e55b70a14ac6aacd2ecac4a1f433ef380f8605e459
                    else
                      0x631917c3d93bfd3fa4a5317b7189a1f1864f8a26ea46e9c0d97d0e004d8
                  else
                    0x456022dcccc3944fa09da7049c9b0109cadc564ad312d09325cd2d5ef36
              else
                if natLeBool 12 k' then
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      0x3007fa2150e343b02e6f6b4af56284b72401ad3c3506ba3f21b1033044e
                    else
                      0x20d45ace909da6d2c1816b6247d34daf8b027955860d4aa84a7cbc9a85c
                  else
                    0x161ad890a0a3873ad8f8a624bf5c67b8af9973faebe9ea444b0614513f8
                else
                  if natLeBool 11 k' then
                    0xe9f118206d37173d3e939113b39a4fb9b088578c4f9d3539a6dc120064
                  else
                    0x97766f271f9453d4c8c2f2514c67524a3db799c6feaed754072a438b4e
            else
              if natLeBool 5 k' then
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0x5f840e2e6dfca7b1726c75229209990c895170e957ac0dc3ef2a3925d9
                    else
                      0x3a45555af7dcce9f5ac1cb708181b170ae69aacfb3206045dc8472b295
                  else
                    0x220c63602f81d37e0af07e9cc768038a8f8653d8ee563f9c29974dd71b
                else
                  if natLeBool 6 k' then
                    0x12c2e69caad5f70126c1dd889757d57c87c37f49f5ac1893ad13d4bad2
                  else
                    0x97ed235db959a256e417d818f364c4521d57e31b323632b134b068d11
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x4329cf90a360c6ef5b9d823f5e2b991ef1299d0197cb82c617b386171
                    else
                      0x17279b4d9d66dc4ad393d67075f10e4c21a9b4c9daa0172e79beccd6d
                  else
                    0x47f75944740c3d0a7409aa86c5d80ca52309d32309200ffce0976477
                else
                  if natLeBool 1 k' then
                    0x23d1e8b5e17f286763174528a48e91407983af5798ee1771e055bc8
                  else
                    0x18e53bf8aa1a846e513fb9dcd709b870e52284696ac07bfdf6158
          else 0
      else
        if natLeBool 7 b then
          if natLeBool 8 b then
            if natLeBool (k' + 1) 21 then
              if natLeBool 10 k' then
                if natLeBool 15 k' then
                  if natLeBool 18 k' then
                    if natLeBool 19 k' then
                      if natLeBool 20 k' then
                        0xb7549ec312a7b664d6c86480111e173be9cfb4f0c85bd3dd32593ee46
                      else
                        0x840e0fd020665d02b8ae500a1ee6257ed17fac73f022d6c4bca22e099
                    else
                      0x5e76488feee586efc2af49a94d5f55214de0c9f640f7f9b74e3d094a4
                  else
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0x430c532e11977dfd12abc3191b6aa8a0c2e557a381c5c79682ae7c68e
                      else
                        0x2f2d0032b10604053f188aed5654ecfd26dc2e6c9842ac98999bae7af
                    else
                      0x20dda8456cd313b81aeaa5045ef19e13da16d77fcb4542cbfc638a2a3
                else
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      if natLeBool 14 k' then
                        0x16a36665f0bf6d38dc7b58d1498fe4aa24b57e007869e9c5ae724fb87
                      else
                        0xf63ee3a27c82421056c66f85881c9b0aa528b9972e3e60fcb3395b3a
                    else
                      0xa4dc721261925ecf1c628711ea0b6ec1787708481423fccfac61a1ad
                  else
                    if natLeBool 11 k' then
                      0x6c63526650b6a9f624841d23c61f044d85317fe685efff5c2767ed32
                    else
                      0x45b7cc3633b8f9c11fd687eb305e4b83259b50cee9fc435fbcc87760
              else
                if natLeBool 5 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      if natLeBool 9 k' then
                        0x2ba7be2b1c759d22c02bb3182002bd6d306cbc9348826f8f4e8b2211
                      else
                        0x1a6cebe9d53ac176a1a313155a54c7b2ff5dba35f6c4f2e7c14ab21b
                    else
                      0xf4e5df8cd28781f2a1ae36e7e4b95722407d892842370b83d20a31e
                  else
                    if natLeBool 6 k' then
                      0x8596afbe7f94c97946cfb8b72f91eadb5d6b1039b5277ffcca7f0e2
                    else
                      0x42cc376dc166651132c675e068ce02c8b7cfe1ec860b27a398e5736
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0x1d13b325de3d3faad9e29de3a135609cd8d68fa0a00d023766f581a
                      else
                        0x9cefc6be8e3c86f5126458fc5e9a68fdcd37a5da1c3a7278c31797
                    else
                      0x1d747c867e696157bd1bdb1666a92440308ceacc51b14f780cfdf0
                  else
                    if natLeBool 1 k' then
                      0xe95d6c8fe739aaa3e6c691ab424f264059d4b8e8511252532ec4
                    else
                      0xa33bb677dbe5ea502251b059198c5d9d1765752e36c340cd50
            else 0
          else
            if natLeBool (k' + 1) 21 then
              if natLeBool 10 k' then
                if natLeBool 15 k' then
                  if natLeBool 18 k' then
                    if natLeBool 19 k' then
                      if natLeBool 20 k' then
                        0x4da9548149869303e715b67fda3ef6ba335d00e15cfefae2ba92874
                      else
                        0x37d6b58b379845d6f0cdd9a33c33d9c12d556d28845d6b214143e53
                    else
                      0x27ddf08951f0cc9fe09cb6ce1a33ecfbc10a5af447f9bcc661de11b
                  else
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0x1c3daa9ef652b297567d97ca706e506dc6715d1eea177e55c2fa2e8
                      else
                        0x13d43f1350ca8b7a1158135b3934fa85cde3b03d2088242dedf9d9b
                    else
                      0xdc8ab762d2da10b9bb99921f3047f12558b0de634ec9a5b402e98b
                else
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      if natLeBool 14 k' then
                        0x978e92c75d430b8bf44af1d44d572fcbfcbcc574f7b28b7261827b
                      else
                        0x66c746a5de57e5408ec38f3dc522bc09fa446b4f8300e541f4bd54
                    else
                      0x44a0902b7e9f6ea42ce9bdb1e0e2d9a3dd61b4239307560197ff8e
                  else
                    if natLeBool 11 k' then
                      0x2cfd5b58090396c12b9408fdf79b88e15073983e3b361488ef2f70
                    else
                      0x1cd925725784702f2e7df331899e9f037ada7ca16d0b5c9eb5083d
              else
                if natLeBool 5 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      if natLeBool 9 k' then
                        0x120070dbe24a85318824a803f3ede862c580ebd2f2e7a8593add15
                      else
                        0xadad25eac4b9deb3f44610157a47a66866fc52a9c7061e06f0b0a
                    else
                      0x64265af3fe2d702d7bfcddb8e75a40a92514a3ca97e4b5cb634cc
                  else
                    if natLeBool 6 k' then
                      0x3657300d20e2e07657007d11ef840d22c8b4e516eae1469d2a4a8
                    else
                      0x1afd2dd2ff8801c6912869ff47114483a8e89066c63e541495ab8
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0xba36b7717915cab5f9b763b3a770d4499f796cca71d5a351f742
                      else
                        0x3ddefb75d71d00826878dc0d27f65398898d882e14754e3bdd13
                    else
                      0xb472fd4c12a2bc39dcc8d3820cbda085516c5c2ac7aca38da79
                  else
                    if natLeBool 1 k' then
                      0x5964215cde2758f5c89b5ed36d228a70c7f393110ed0b9e620
                    else
                      0x40c0e1eda3151a5d21aabee747cf00e61ad7e9c216e63525
            else 0
        else
          if natLeBool (k' + 1) 21 then
            if natLeBool 10 k' then
              if natLeBool 15 k' then
                if natLeBool 18 k' then
                  if natLeBool 19 k' then
                    if natLeBool 20 k' then
                      0x1ea78fc739496124aac0699bc7715e26b33527a7a2f996ca86862
                    else
                      0x160413a30be6d546f9489640929fb658edccc348ee9d7f76748b2
                  else
                    0xfb346f04e4af1b1de05ede84273c1ef73d3b2d4dbc047dc8ca63
                else
                  if natLeBool 16 k' then
                    if natLeBool 17 k' then
                      0xb1bb78fbc3186daf94a7832d65b6981617a90f9058e335154fd6
                    else
                      0x7ca2ba3af4e037e4aa82572c5439b89d68a4b7bca1a2abca5a07
                  else
                    0x5686417d077c7a39ebf06edd9d1e88e88ad4c02727de12462c40
              else
                if natLeBool 12 k' then
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      0x3b60cde00eb1d6515af2768b55b8204373cf736d2c43f4f79b03
                    else
                      0x2835a231420c5cc05eb7734522929db1b57bf0c83b6c8dc3ec4d
                  else
                    0x1aceeed7b137bd960e39f886fe49dbb152f184702fa3eb1115a0
                else
                  if natLeBool 11 k' then
                    0x118c0440aa1257f37a09c575ff6d8eddb2f242fd58cff52427bf
                  else
                    0xb3b9931b65ebded13d1d69b4ca977bbe003707964e4e4cdbf6b
            else
              if natLeBool 5 k' then
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0x6ff4aa20171d03096c98374e1cd3f408583dbfe83ab5f208249
                    else
                      0x43623c85e0414f0f36b43f2515f4c5c3b978319804d533359dd
                  else
                    0x26c7fea3d607f79d41a398cb83492e24ab8d677fb719f3e5fec
                else
                  if natLeBool 6 k' then
                    0x14ffcb6e9e6cd416230ca036ca1ccef13b8c3696f356c7e1646
                  else
                    0xa682503b8dc38e3abe36708a0f83d4314f970a784caaf1c362
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x47a37f359bdd9a579f1d910c20945d69c72ff78f137368a147
                    else
                      0x17bfd64d39d73c131e1c46b8cc464f786189da09bb3af8a48c
                  else
                    0x452eb45383a2d06bdd88559ebe6a3bd22439d7485b6e6b97e
                else
                  if natLeBool 1 k' then
                    0x224d3f391e32cccee1e95d30d882cd9e1f82ff29c8dab58f
                  else
                    0x18d68afd62bae5c45119588c2d9b404dd70aeec5aa63ad
          else 0
    else
      if natLeBool 3 b then
        if natLeBool 4 b then
          if natLeBool 5 b then
            if natLeBool (k' + 1) 21 then
              if natLeBool 10 k' then
                if natLeBool 15 k' then
                  if natLeBool 18 k' then
                    if natLeBool 19 k' then
                      if natLeBool 20 k' then
                        0xbc78df931f884892c9102f68160760687178ac5ff4f5f360ae
                      else
                        0x875779526c5723dee010e144e54150d8db2ccc3eb273430378
                    else
                      0x608103571f24530e9ff29217e265a9a02726a8dfe01cd57867
                  else
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0x4444f9506f4503f8338febb32d48a523dc53451baed7e21121
                      else
                        0x2fde34b07a18c0b3388d2a55d3fb22a0f25809cb22af5087f2
                    else
                      0x2139fe6b37ea62df7314a8f2521c6635fb55228ab6b57e76b5
                else
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      if natLeBool 14 k' then
                        0x16cc8ea1520c983c7ff128c9d89baa381e2f71b8dedc607a85
                      else
                        0xf6fe033993f496ac239d4cfb7615c244fceb31b6fc8700a15
                    else
                      0xa4a72555d2e597bd45c2de8ea751a1b719038635d726db202
                  else
                    if natLeBool 11 k' then
                      0x6bc1e161914a5afb51ceda00b16ca6c44ea1a88d484856f6e
                    else
                      0x44f926441b7dbbf5503acd173522faa92731c26576127ae40
              else
                if natLeBool 5 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      if natLeBool 9 k' then
                        0x2af5d2cb528eb24e0ded826f7991bf5a991d06b1a8a9180d0
                      else
                        0x19da96229095169dcbcf2b0b03c1926c97fe1b6950cf57d80
                    else
                      0xee0c2710bd3aa68fbfa8c0dd6ca7d6280748380cff3a6993
                  else
                    if natLeBool 6 k' then
                      0x80e25714cc2ab3ac9cb612bd92b9b76da3d65fff9f46a094
                    else
                      0x3fddda989f99720eea0f63b6beb65e592b48dd8ecf8f05bf
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0x1b79d1642dbfb4bd0084518a1dba5197f6a318223a661f45
                      else
                        0x91bc0e907b198e91072def3bc6462fcc2b36561892630bf
                    else
                      0x1a89155e2a4ca4550a6c331ee008487457ac5e2e6761452
                  else
                    if natLeBool 1 k' then
                      0xd284355e700d8b9c39994958b7616b49f7da6fce974d0
                    else
                      0x986e33ed4449cfde39acf9a94462c1deb3e530abe43
            else 0
          else
            if natLeBool (k' + 1) 21 then
              if natLeBool 10 k' then
                if natLeBool 15 k' then
                  if natLeBool 18 k' then
                    if natLeBool 19 k' then
                      if natLeBool 20 k' then
                        0x484968962655905e6d9794c6a96c07520068bda1806f5407
                      else
                        0x33e8d619ccbe8ef125e049ef158a1e3e0dd8ae54d34edfd6
                    else
                      0x25038dab925fdc5499efea8bd6cf9eb305d5b276c874cd2c
                  else
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0x1a2f529c4e3ce4772fb958a383712d6ad1ac4dcbb7c7a9c6
                      else
                        0x125c2c10f7345439cf730a70658415f8ed8f2a766b62a89a
                    else
                      0xcbe8fc151f6cb67c9b99d8e2f9c522a511cbf2a4b9d6601
                else
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      if natLeBool 14 k' then
                        0x8beb324991d0202e10eb7408c2cd88d58bd899f31c21ce3
                      else
                        0x5ebd28cf87d9a9acf558c12894af45f0429ebefdf266d1d
                    else
                      0x3f282c38995f2863be3a533889c434609bf832d7bf9cf75
                  else
                    if natLeBool 11 k' then
                      0x295575b426ead178bb27512483e59207fb93fecc3ccd21d
                    else
                      0x1a75190a6498095212599eb7500d289a8139c1bd2325c53
              else
                if natLeBool 5 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      if natLeBool 9 k' then
                        0x107abcf85ba3dd9ad81be7bb12477bb1c9dd22dff03a673
                      else
                        0x9eaef4b1e84560172fb9a3aba8960a6f15488408419061
                    else
                      0x5b51b8d76617e21a50b0a914b4ae0d1d0af20babb522fc
                  else
                    if natLeBool 6 k' then
                      0x3171a784c731683378cc272426cef49f5319204296ed44
                    else
                      0x1880983634479fb7de8cb74cdfe6de99853190f30739cb
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0xa8aaf4b20c42e5f5d39ceeadfe60ff61860da272945f6
                      else
                        0x37eb92ba372d61e01ad33ceab0161934258e3b793355a
                    else
                      0xa2f23d1fcbd9752187935ac32f0f742591bf03cdf1c2
                  else
                    if natLeBool 1 k' then
                      0x50d0e139655aaa98fe24f11a17d98271c67566423b7
                    else
                      0x3a777d9422a4f86e915faf294afdf0480fd87ff29
            else 0
        else
          if natLeBool (k' + 1) 21 then
            if natLeBool 10 k' then
              if natLeBool 15 k' then
                if natLeBool 18 k' then
                  if natLeBool 19 k' then
                    if natLeBool 20 k' then
                      0x1bbcbaa4c1932b0e1a8ebbcec71144d5fc81a8ab7870c9
                    else
                      0x13ebe05b4077ea309d1fe7f5855a8a61d826f67f9975c8
                  else
                    0xe3509607f8808550c99f07ec6f74c1f9a1cec8b2b10ea
                else
                  if natLeBool 16 k' then
                    if natLeBool 17 k' then
                      0xa0d6447045b8460e03f8b3c3b085245a44862df04aa7d
                    else
                      0x70cb31282e4f1c768a7f09573d9341ffd107330f75815
                  else
                    0x4e4ef415f9fd4faeae44873a46fa56d339e6579dd4e5f
              else
                if natLeBool 12 k' then
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      0x35be662c9caebd9cf935b9d9c3f0f5e33b540dbd1b8ce
                    else
                      0x2465ac09df7c60e57ec609e7c8272c6d333cf38db496c
                  else
                    0x1844e0c0504f83b7e8169ce9bdca7ccd21c1aa3631326
                else
                  if natLeBool 11 k' then
                    0xfe307ed4d4de4291f889efff46acb5986ab22754138b
                  else
                    0xa2becea4c24e4d42a5efbc90b3454fc73a1e486b3c0d
            else
              if natLeBool 5 k' then
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0x6565a5a5948b491100632f36346df3bbdcb8a0aa6d43
                    else
                      0x3d0ae4443938d18cd1af9db012454338cfd6f1c1c56a
                  else
                    0x232454f2f41bb53fdd1c7a9841dacad1c7f34e274424
                else
                  if natLeBool 6 k' then
                    0x130935036c1393d69f124feaa190b2fe349c7dc330e5
                  else
                    0x97064167d9fd789951810d62ac612f40d522f8788bc
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x41080ec24adc20cbc031e2094eb841f9431d80b03a5
                    else
                      0x15976eb48a86855b074bfd42a4d6728ccd0c5664dc2
                  else
                    0x3f1b14e1cfd8efce7299aef6b60189a5a867c2a8a7
                else
                  if natLeBool 1 k' then
                    0x1f729a23cfac666a08b3dcc727f02eded543f8e85
                  else
                    0x167105aea2c0d2753e036b1cef27efdae1edd57
          else 0
      else
        if natLeBool 1 b then
          if natLeBool 2 b then
            if natLeBool (k' + 1) 21 then
              if natLeBool 10 k' then
                if natLeBool 15 k' then
                  if natLeBool 18 k' then
                    if natLeBool 19 k' then
                      if natLeBool 20 k' then
                        0xab5a5c471778ffc751ac37119e19993a3a6cf984983
                      else
                        0x7b1a5cc83290d180b4a344850a13cd7761107d5c913
                    else
                      0x57d14a2eb580b790aa4cb91232211746b17d8ee2d90
                  else
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0x3e276d97703abdb370c0b0d4c6e0bd90ab3cc3e9ab6
                      else
                        0x2b9a0a8c15650124ab74b45fbf1b6fd217a6e74a04e
                    else
                      0x1e47eb19d3b01e39fe413000e4c06e000e2fb6ba98e
                else
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      if natLeBool 14 k' then
                        0x14ca0b43fa52a7b3c729df3da5f954f3df598b3076a
                      else
                        0xe1597f10ed8f6e2a5cb092c88ac524f2318bd4305b
                    else
                      0x965179fc0e66d08fed2ebad93bdaa508212c722399
                  else
                    if natLeBool 11 k' then
                      0x627113407cd8821604ef7f97bef320748ec6b3eade
                    else
                      0x3f0e6fb3cf7a50823c7882ede87fb92feda4fd84e8
              else
                if natLeBool 5 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      if natLeBool 9 k' then
                        0x274e7dd4682bfbe688d1d7c94196c63e3d3dc8b248
                      else
                        0x17ad372c65914d7174cfb7e6cc34fb4989d3f89528
                    else
                      0xda3b37478ca19554d12d7d7fb37c89316b1b8e3d3
                  else
                    if natLeBool 6 k' then
                      0x764e441113c679ca463610005f1941dbb3ff0a76d
                    else
                      0x3ab84a5738f176035b50aa17de9f3ac3b10154e07
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0x1951a8db6d8a48100ca19edbf01bac1750ed974b6
                      else
                        0x86c94c382387699d5bae379709cf8afc463552d3
                    else
                      0x18b8f52c12d8dcb3c8098e3b36366666585d5e38
                  else
                    if natLeBool 1 k' then
                      0xc637acb4fbcb5250f739568f7eee468b42fdc2
                    else
                      0x8b51b47f9bf58b3bf8714e098e05f7fd392f
            else 0
          else
            if natLeBool (k' + 1) 21 then
              if natLeBool 10 k' then
                if natLeBool 15 k' then
                  if natLeBool 18 k' then
                    if natLeBool 19 k' then
                      if natLeBool 20 k' then
                        0x431c94d3801814b143ea90a45251ba2dc861d7d64
                      else
                        0x3012ca0a982046e1c7d2c79b7e05274bbdc975f67
                    else
                      0x2231805c9cd02138c6adfec355a85cc4e60f8cf4f
                  else
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0x1821226fad84a5ba6249ebbf5407222200bace00e
                      else
                        0x10e075c6e3ed59a0cc3f85cc6083d9918df02d82c
                    else
                      0xbaf86b510f8e497d3d175406a3474a85eaa1ae78
                else
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      if natLeBool 14 k' then
                        0x7ff9955962c7bcfbf145a071925bd1030d08d0f1
                      else
                        0x566f3d4c3d36ef97d86c9a112dca8202e872859d
                    else
                      0x3979afc6a3e8d4631893077b2ab3896b9950b345
                  else
                    if natLeBool 11 k' then
                      0x2584f268e606d87d52e227eefd80a30417472e0e
                    else
                      0x17f40db30c1f248590c56a43e55c63ad0a540e92
              else
                if natLeBool 5 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      if natLeBool 9 k' then
                        0xee1428725bfa9595432ec448bf3c88579b159ea
                      else
                        0x8ee25015df7f212368def96b2e9dfc68f40dbe1
                    else
                      0x51fc55f11052c31e6a9ff85a2db9230ec73eb25
                  else
                    if natLeBool 6 k' then
                      0x2c3f9723487ded50e5c5c55804175f4a4d77680
                    else
                      0x15d8d6297446708050b0f8310961de62254ba59
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0x95ac84811bf2edd7e30f108c5d1a0ff640fae1
                      else
                        0x313454ba992f9131bd878861b852ae14c58fc4
                    else
                      0x8ab1131e1f260aa41a2be253adec297625a3c
                  else
                    if natLeBool 1 k' then
                      0x1da16683e028241adf541ea011afba74f2d3
                    else
                      0x0
            else 0
        else
          if natLeBool (k' + 1) 21 then
            if natLeBool 10 k' then
              if natLeBool 15 k' then
                if natLeBool 18 k' then
                  if natLeBool 19 k' then
                    if natLeBool 20 k' then
                      0x182ce9813267cd9a78dc9fe402f34dc0a0a5698
                    else
                      0x113f28af21004406b32103bebf03f421c204144
                  else
                    0xc368efa30f6b2c47f28fe3e34eed3b104d5527
                else
                  if natLeBool 16 k' then
                    if natLeBool 17 k' then
                      0x893c7e19c2b397043b884251149b4d1a347050
                    else
                      0x5f7c0d5f5de040342a9eb8663cf41a923046d8
                  else
                    0x41bbaafa0bf5487d96abba145bf670892707b5
              else
                if natLeBool 12 k' then
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      0x2cb42096e822ffce8d9d0254520a3169b9e83a
                    else
                      0x1df9c31f09e756d15742ddaf3315701f9366d1
                  else
                    0x13c50c052113eaecd9db7e1be40a7e351a0aa3
                else
                  if natLeBool 11 k' then
                    0xcc8c38b38f74a6a298e4b3ff8d6126ed585b0
                  else
                    0x8127e72909d7c7eb8cb6d12bf70858005204e
            else
              if natLeBool 5 k' then
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0x4f2f3afaed72457fdbc2aef66511b3d15a05f
                    else
                      0x2ec445d4811c0a48835f9cb944ad3474938b5
                  else
                    0x1a4c35ee078da3d7dd238ede190cf7316b358
                else
                  if natLeBool 6 k' then
                    0xdd22c60de93f713bec62215efa223805bafc
                  else
                    0x693114f6f9cad0730e9e93cb52174c40eafb
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x2a840e498ccfe135cbfc3417bfbe9cd0041b
                    else
                      0xc91c506a4be7b6c19d63fc1e803b9442f4d
                  else
                    0x1b2ad4283da9efa752a0e676e901377cc27
                else
                  if natLeBool 1 k' then
                    0x43c69710d656f17d0567b38095ceda10c
                  else
                    0x0
          else 0
  else 0

theorem seed_ok_20_16 :
    ((List.range (20 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (20 - k')) (valT_20_16 11 k')) = true := by
  decide +kernel

private def part0_20_16 := checkRowStep fullLow 16 0 20 (valT_20_16 0) (valT_20_16 1)
private theorem part0_20_16at0 : CellCommon.checkRange 0 2 part0_20_16 = true := by decide +kernel
private theorem part0_20_16at2 : CellCommon.checkRange 2 5 part0_20_16 = true := by decide +kernel
private theorem part0_20_16at5 : CellCommon.checkRange 5 9 part0_20_16 = true := by decide +kernel
private theorem part0_20_16at9 : CellCommon.checkRange 9 15 part0_20_16 = true := by decide +kernel
private theorem part0_20_16at15 : CellCommon.checkRange 15 21 part0_20_16 = true := by decide +kernel
theorem blk0_ok_20_16 :
    checkBlockStep fullLow 20 16 0 (valT_20_16 0) (valT_20_16 1) = true :=
  scalarAllOfRange (p := part0_20_16) (n := 21)
    (CellCommon.checkRange_of_cuts (p := part0_20_16) [2, 5, 9, 15, 21] 0 (by decide)
      ⟨part0_20_16at0, part0_20_16at2, part0_20_16at5, part0_20_16at9, part0_20_16at15, trivial⟩)

private def part1_20_16 := checkRowStep fullLow 16 1 20 (valT_20_16 1) (valT_20_16 2)
private theorem part1_20_16at0 : CellCommon.checkRange 0 2 part1_20_16 = true := by decide +kernel
private theorem part1_20_16at2 : CellCommon.checkRange 2 5 part1_20_16 = true := by decide +kernel
private theorem part1_20_16at5 : CellCommon.checkRange 5 9 part1_20_16 = true := by decide +kernel
private theorem part1_20_16at9 : CellCommon.checkRange 9 15 part1_20_16 = true := by decide +kernel
private theorem part1_20_16at15 : CellCommon.checkRange 15 21 part1_20_16 = true := by decide +kernel
theorem blk1_ok_20_16 :
    checkBlockStep fullLow 20 16 1 (valT_20_16 1) (valT_20_16 2) = true :=
  scalarAllOfRange (p := part1_20_16) (n := 21)
    (CellCommon.checkRange_of_cuts (p := part1_20_16) [2, 5, 9, 15, 21] 0 (by decide)
      ⟨part1_20_16at0, part1_20_16at2, part1_20_16at5, part1_20_16at9, part1_20_16at15, trivial⟩)

private def part2_20_16 := checkRowStep fullLow 16 2 20 (valT_20_16 2) (valT_20_16 3)
private theorem part2_20_16at0 : CellCommon.checkRange 0 2 part2_20_16 = true := by decide +kernel
private theorem part2_20_16at2 : CellCommon.checkRange 2 5 part2_20_16 = true := by decide +kernel
private theorem part2_20_16at5 : CellCommon.checkRange 5 9 part2_20_16 = true := by decide +kernel
private theorem part2_20_16at9 : CellCommon.checkRange 9 15 part2_20_16 = true := by decide +kernel
private theorem part2_20_16at15 : CellCommon.checkRange 15 21 part2_20_16 = true := by decide +kernel
theorem blk2_ok_20_16 :
    checkBlockStep fullLow 20 16 2 (valT_20_16 2) (valT_20_16 3) = true :=
  scalarAllOfRange (p := part2_20_16) (n := 21)
    (CellCommon.checkRange_of_cuts (p := part2_20_16) [2, 5, 9, 15, 21] 0 (by decide)
      ⟨part2_20_16at0, part2_20_16at2, part2_20_16at5, part2_20_16at9, part2_20_16at15, trivial⟩)

private def part3_20_16 := checkRowStep fullLow 16 3 20 (valT_20_16 3) (valT_20_16 4)
private theorem part3_20_16at0 : CellCommon.checkRange 0 2 part3_20_16 = true := by decide +kernel
private theorem part3_20_16at2 : CellCommon.checkRange 2 5 part3_20_16 = true := by decide +kernel
private theorem part3_20_16at5 : CellCommon.checkRange 5 9 part3_20_16 = true := by decide +kernel
private theorem part3_20_16at9 : CellCommon.checkRange 9 15 part3_20_16 = true := by decide +kernel
private theorem part3_20_16at15 : CellCommon.checkRange 15 21 part3_20_16 = true := by decide +kernel
theorem blk3_ok_20_16 :
    checkBlockStep fullLow 20 16 3 (valT_20_16 3) (valT_20_16 4) = true :=
  scalarAllOfRange (p := part3_20_16) (n := 21)
    (CellCommon.checkRange_of_cuts (p := part3_20_16) [2, 5, 9, 15, 21] 0 (by decide)
      ⟨part3_20_16at0, part3_20_16at2, part3_20_16at5, part3_20_16at9, part3_20_16at15, trivial⟩)

private def part4_20_16 := checkRowStep fullLow 16 4 20 (valT_20_16 4) (valT_20_16 5)
private theorem part4_20_16at0 : CellCommon.checkRange 0 2 part4_20_16 = true := by decide +kernel
private theorem part4_20_16at2 : CellCommon.checkRange 2 5 part4_20_16 = true := by decide +kernel
private theorem part4_20_16at5 : CellCommon.checkRange 5 9 part4_20_16 = true := by decide +kernel
private theorem part4_20_16at9 : CellCommon.checkRange 9 15 part4_20_16 = true := by decide +kernel
private theorem part4_20_16at15 : CellCommon.checkRange 15 21 part4_20_16 = true := by decide +kernel
theorem blk4_ok_20_16 :
    checkBlockStep fullLow 20 16 4 (valT_20_16 4) (valT_20_16 5) = true :=
  scalarAllOfRange (p := part4_20_16) (n := 21)
    (CellCommon.checkRange_of_cuts (p := part4_20_16) [2, 5, 9, 15, 21] 0 (by decide)
      ⟨part4_20_16at0, part4_20_16at2, part4_20_16at5, part4_20_16at9, part4_20_16at15, trivial⟩)

private def part5_20_16 := checkRowStep fullLow 16 5 20 (valT_20_16 5) (valT_20_16 6)
private theorem part5_20_16at0 : CellCommon.checkRange 0 2 part5_20_16 = true := by decide +kernel
private theorem part5_20_16at2 : CellCommon.checkRange 2 5 part5_20_16 = true := by decide +kernel
private theorem part5_20_16at5 : CellCommon.checkRange 5 9 part5_20_16 = true := by decide +kernel
private theorem part5_20_16at9 : CellCommon.checkRange 9 15 part5_20_16 = true := by decide +kernel
private theorem part5_20_16at15 : CellCommon.checkRange 15 21 part5_20_16 = true := by decide +kernel
theorem blk5_ok_20_16 :
    checkBlockStep fullLow 20 16 5 (valT_20_16 5) (valT_20_16 6) = true :=
  scalarAllOfRange (p := part5_20_16) (n := 21)
    (CellCommon.checkRange_of_cuts (p := part5_20_16) [2, 5, 9, 15, 21] 0 (by decide)
      ⟨part5_20_16at0, part5_20_16at2, part5_20_16at5, part5_20_16at9, part5_20_16at15, trivial⟩)

private def part6_20_16 := checkRowStep fullLow 16 6 20 (valT_20_16 6) (valT_20_16 7)
private theorem part6_20_16at0 : CellCommon.checkRange 0 2 part6_20_16 = true := by decide +kernel
private theorem part6_20_16at2 : CellCommon.checkRange 2 5 part6_20_16 = true := by decide +kernel
private theorem part6_20_16at5 : CellCommon.checkRange 5 9 part6_20_16 = true := by decide +kernel
private theorem part6_20_16at9 : CellCommon.checkRange 9 15 part6_20_16 = true := by decide +kernel
private theorem part6_20_16at15 : CellCommon.checkRange 15 21 part6_20_16 = true := by decide +kernel
theorem blk6_ok_20_16 :
    checkBlockStep fullLow 20 16 6 (valT_20_16 6) (valT_20_16 7) = true :=
  scalarAllOfRange (p := part6_20_16) (n := 21)
    (CellCommon.checkRange_of_cuts (p := part6_20_16) [2, 5, 9, 15, 21] 0 (by decide)
      ⟨part6_20_16at0, part6_20_16at2, part6_20_16at5, part6_20_16at9, part6_20_16at15, trivial⟩)

private def part7_20_16 := checkRowStep fullLow 16 7 20 (valT_20_16 7) (valT_20_16 8)
private theorem part7_20_16at0 : CellCommon.checkRange 0 2 part7_20_16 = true := by decide +kernel
private theorem part7_20_16at2 : CellCommon.checkRange 2 5 part7_20_16 = true := by decide +kernel
private theorem part7_20_16at5 : CellCommon.checkRange 5 9 part7_20_16 = true := by decide +kernel
private theorem part7_20_16at9 : CellCommon.checkRange 9 15 part7_20_16 = true := by decide +kernel
private theorem part7_20_16at15 : CellCommon.checkRange 15 21 part7_20_16 = true := by decide +kernel
theorem blk7_ok_20_16 :
    checkBlockStep fullLow 20 16 7 (valT_20_16 7) (valT_20_16 8) = true :=
  scalarAllOfRange (p := part7_20_16) (n := 21)
    (CellCommon.checkRange_of_cuts (p := part7_20_16) [2, 5, 9, 15, 21] 0 (by decide)
      ⟨part7_20_16at0, part7_20_16at2, part7_20_16at5, part7_20_16at9, part7_20_16at15, trivial⟩)

private def part8_20_16 := checkRowStep fullLow 16 8 20 (valT_20_16 8) (valT_20_16 9)
private theorem part8_20_16at0 : CellCommon.checkRange 0 2 part8_20_16 = true := by decide +kernel
private theorem part8_20_16at2 : CellCommon.checkRange 2 5 part8_20_16 = true := by decide +kernel
private theorem part8_20_16at5 : CellCommon.checkRange 5 9 part8_20_16 = true := by decide +kernel
private theorem part8_20_16at9 : CellCommon.checkRange 9 15 part8_20_16 = true := by decide +kernel
private theorem part8_20_16at15 : CellCommon.checkRange 15 21 part8_20_16 = true := by decide +kernel
theorem blk8_ok_20_16 :
    checkBlockStep fullLow 20 16 8 (valT_20_16 8) (valT_20_16 9) = true :=
  scalarAllOfRange (p := part8_20_16) (n := 21)
    (CellCommon.checkRange_of_cuts (p := part8_20_16) [2, 5, 9, 15, 21] 0 (by decide)
      ⟨part8_20_16at0, part8_20_16at2, part8_20_16at5, part8_20_16at9, part8_20_16at15, trivial⟩)

private def part9_20_16 := checkRowStep fullLow 16 9 20 (valT_20_16 9) (valT_20_16 10)
private theorem part9_20_16at0 : CellCommon.checkRange 0 2 part9_20_16 = true := by decide +kernel
private theorem part9_20_16at2 : CellCommon.checkRange 2 5 part9_20_16 = true := by decide +kernel
private theorem part9_20_16at5 : CellCommon.checkRange 5 9 part9_20_16 = true := by decide +kernel
private theorem part9_20_16at9 : CellCommon.checkRange 9 15 part9_20_16 = true := by decide +kernel
private theorem part9_20_16at15 : CellCommon.checkRange 15 21 part9_20_16 = true := by decide +kernel
theorem blk9_ok_20_16 :
    checkBlockStep fullLow 20 16 9 (valT_20_16 9) (valT_20_16 10) = true :=
  scalarAllOfRange (p := part9_20_16) (n := 21)
    (CellCommon.checkRange_of_cuts (p := part9_20_16) [2, 5, 9, 15, 21] 0 (by decide)
      ⟨part9_20_16at0, part9_20_16at2, part9_20_16at5, part9_20_16at9, part9_20_16at15, trivial⟩)

private def part10_20_16 := checkRowStep fullLow 16 10 20 (valT_20_16 10) (valT_20_16 11)
private theorem part10_20_16at0 : CellCommon.checkRange 0 2 part10_20_16 = true := by decide +kernel
private theorem part10_20_16at2 : CellCommon.checkRange 2 5 part10_20_16 = true := by decide +kernel
private theorem part10_20_16at5 : CellCommon.checkRange 5 9 part10_20_16 = true := by decide +kernel
private theorem part10_20_16at9 : CellCommon.checkRange 9 15 part10_20_16 = true := by decide +kernel
private theorem part10_20_16at15 : CellCommon.checkRange 15 21 part10_20_16 = true := by decide +kernel
theorem blk10_ok_20_16 :
    checkBlockStep fullLow 20 16 10 (valT_20_16 10) (valT_20_16 11) = true :=
  scalarAllOfRange (p := part10_20_16) (n := 21)
    (CellCommon.checkRange_of_cuts (p := part10_20_16) [2, 5, 9, 15, 21] 0 (by decide)
      ⟨part10_20_16at0, part10_20_16at2, part10_20_16at5, part10_20_16at9, part10_20_16at15, trivial⟩)

theorem blk_all_ok_20_16 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 20 16 b (valT_20_16 b) (valT_20_16 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_20_16
  · exact blk1_ok_20_16
  · exact blk2_ok_20_16
  · exact blk3_ok_20_16
  · exact blk4_ok_20_16
  · exact blk5_ok_20_16
  · exact blk6_ok_20_16
  · exact blk7_ok_20_16
  · exact blk8_ok_20_16
  · exact blk9_ok_20_16
  · exact blk10_ok_20_16

theorem root_ok_20_16 :
    ((List.range (20 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_20_16 0 k') (Cell20_16.scalar0_20_16 k') else true) = true := by
  decide +kernel

theorem rad_ok_20_16 :
    checkCellRadii fullLow 20 16 valT_20_16 Cell20_16.rad20_16 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(20, 16)`. -/
theorem cellScalar_ok_20_16 :
    checkCellScalar fullLow 20 16 valT_20_16 Cell20_16.scalar0_20_16 Cell20_16.rad20_16 = true :=
  cellScalar_of_parts seed_ok_20_16 blk_all_ok_20_16 root_ok_20_16 rad_ok_20_16

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell20_16.rad20_16` for Product cell `(20, 16)`. -/
theorem fullRadius_20_16 {b : ℕ} (hb : b < 11)
    (s : Fin 20 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_20_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell20_16.rad20_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 20 ≤ 28)
    cellScalar_ok_20_16 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(20, 16)` (`k = 0`, `i = 19`). -/
theorem scalarRootBound_20_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 20 => nuLawProd (0 : Fin 3) 20 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 20)
      Cell20_16.L20_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 20 ≤ 28) Cell20_16.V20_16 fullLow_template_le
    (cellScalar_ok_20_16 :
      checkCellScalar fullLow 20 (Event.width (0 : Fin 3))
        valT_20_16 Cell20_16.scalar0_20_16 Cell20_16.rad20_16 = true)

end

#print axioms seed_ok_20_16
#print axioms part0_20_16at0
#print axioms part0_20_16at2
#print axioms part0_20_16at5
#print axioms part0_20_16at9
#print axioms part0_20_16at15
#print axioms blk0_ok_20_16
#print axioms part1_20_16at0
#print axioms part1_20_16at2
#print axioms part1_20_16at5
#print axioms part1_20_16at9
#print axioms part1_20_16at15
#print axioms blk1_ok_20_16
#print axioms part2_20_16at0
#print axioms part2_20_16at2
#print axioms part2_20_16at5
#print axioms part2_20_16at9
#print axioms part2_20_16at15
#print axioms blk2_ok_20_16
#print axioms part3_20_16at0
#print axioms part3_20_16at2
#print axioms part3_20_16at5
#print axioms part3_20_16at9
#print axioms part3_20_16at15
#print axioms blk3_ok_20_16
#print axioms part4_20_16at0
#print axioms part4_20_16at2
#print axioms part4_20_16at5
#print axioms part4_20_16at9
#print axioms part4_20_16at15
#print axioms blk4_ok_20_16
#print axioms part5_20_16at0
#print axioms part5_20_16at2
#print axioms part5_20_16at5
#print axioms part5_20_16at9
#print axioms part5_20_16at15
#print axioms blk5_ok_20_16
#print axioms part6_20_16at0
#print axioms part6_20_16at2
#print axioms part6_20_16at5
#print axioms part6_20_16at9
#print axioms part6_20_16at15
#print axioms blk6_ok_20_16
#print axioms part7_20_16at0
#print axioms part7_20_16at2
#print axioms part7_20_16at5
#print axioms part7_20_16at9
#print axioms part7_20_16at15
#print axioms blk7_ok_20_16
#print axioms part8_20_16at0
#print axioms part8_20_16at2
#print axioms part8_20_16at5
#print axioms part8_20_16at9
#print axioms part8_20_16at15
#print axioms blk8_ok_20_16
#print axioms part9_20_16at0
#print axioms part9_20_16at2
#print axioms part9_20_16at5
#print axioms part9_20_16at9
#print axioms part9_20_16at15
#print axioms blk9_ok_20_16
#print axioms part10_20_16at0
#print axioms part10_20_16at2
#print axioms part10_20_16at5
#print axioms part10_20_16at9
#print axioms part10_20_16at15
#print axioms blk10_ok_20_16
#print axioms blk_all_ok_20_16
#print axioms root_ok_20_16
#print axioms rad_ok_20_16
#print axioms cellScalar_ok_20_16
#print axioms fullRadius_20_16
#print axioms scalarRootBound_20_16
end Uniform2754.ChainDetailed.Product
