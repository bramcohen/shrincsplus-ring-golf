import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell20_32Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `20_32`. -/
def valT_20_32 (b k' : ℕ) : ℕ :=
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
                        0x33e8c49f94ecf141da2680737b8958cdf74985c64d7ed94f
                    else
                      0x25037466a94bb2a18544493b579f205257228b5cc79dda88
                  else
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0x1a2f37637614772762a06b699f38c7d77db5903ab0743779
                      else
                        0x125c1230736f7521fb0a1821fe6af76690e20edaaf86f9a8
                    else
                      0xcbe78e24588a5d780a43fcbeedf2edd5f8a22c8695629fa
                else
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      if natLeBool 14 k' then
                        0x8be9feb10311d9371ea99c8259c1b449bc6e99ae1292b99
                      else
                        0x5ebc3021e7b6de6a53d7dee869ae5e7e5841775e69f46f6
                    else
                      0x3f2769b977075bb1815892ae28a2e8baca4c90ef4dbd7db
                  else
                    if natLeBool 11 k' then
                      0x2954e2250c3d55b3145844d5d50412867b54cdc966d7b68
                    else
                      0x1a74ac65b09186c755e30ea2d348cce5b6deb0be61b3bbc
              else
                if natLeBool 5 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      if natLeBool 9 k' then
                        0x107a6f7406c59c4e4e5d6d4c045254d928de7507483469c
                      else
                        0x9eab9e295fb2937f4859ca75f1e96b498f42d99cbcee74
                    else
                      0x5b4f83e53ad5ff25d0ffe23dbe443c69a11f08b51f0d35
                  else
                    if natLeBool 6 k' then
                      0x317044fdfe0e82cf35753436d1da71d2b29c632c2fde2e
                    else
                      0x187fc8fe05fd833de433d20baef484119541a88174dff1
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0xa8a427955d873c32fe28653fac93a1e37816135ca789a
                      else
                        0x37e8a14d2df3787efc28da2a5f57212748b63128a7144
                    else
                      0xa2e563f195e6c640f8838e39ccb09d55bd0f076cc5ac
                  else
                    if natLeBool 1 k' then
                      0x50c7b5f2951f5cc322dde917a25efb4eee017d1b8d7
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
                      0x1bbb45cf7d93bcd08e4e6ed13de47f787673b96cc4ef27
                    else
                      0x13ea642fc9deba00a0baf3851be6e2a393b73526594ca2
                  else
                    0xe33a7cf845e8ff34af2a97f6e028da01dd0755e261ea4
                else
                  if natLeBool 16 k' then
                    if natLeBool 17 k' then
                      0xa0c2de3d9b40d56c6aae3c5b04450129571bfdfb0024c
                    else
                      0x70bad9c62e1142e6faaad3962beca803f87d83e38c746
                  else
                    0x4e41a0c352fee114d44cc71b2f6db6fb317d3548c02cb
              else
                if natLeBool 12 k' then
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      0x35b3d416c9ed9362839e9d0d75779179d4a2a66a6504e
                    else
                      0x245d7e52f5e3953d82837f600420acdfa86905bc5e698
                  else
                    0x183eb31f610700d8a3dda32961f0781974d4de6ca1189
                else
                  if natLeBool 11 k' then
                    0xfde799e83d3433087cc99cd42eddda78293a000a1c5e
                  else
                    0xa28a68a982e4ab6a94f75a18a2f5dbcd0c6569708108
            else
              if natLeBool 5 k' then
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0x654107f6ab543c7d7065d4dc4bf1efe4e58407297ba0
                    else
                      0x3cf220fe36fefaf1a459c10e984605883f7135cb3562
                  else
                    0x23143d58869dcc84e61b9426a1602732d68fa4958dd5
                else
                  if natLeBool 6 k' then
                    0x12ff45f1917b28f6b3d81548b0a3b159b04d29c891e8
                  else
                    0x96aadad1b00b219d0c977b00b868b2efec99e59012f
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x40d8ea35265fa94ac02ab6e8e739d991efa7eb727af
                    else
                      0x15837014819634da275f0e1cf8e8053073e77c0f71c
                  else
                    0x3ec60554d85b6b1eee2236ac715f4aca2d0eccf439
                else
                  if natLeBool 1 k' then
                    0x1f322d19e10497e3914eb9e3a5133843cde4fdb17
                  else
                    0x166ef05427961d90ee73d4bc8f0a78c32cf40d9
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
                        0xaabbece3a1fd16f50bf5fbe319933a124d64764c5c5
                      else
                        0x7aa158ad193343b3f7e0fef384ec2936c2094e7a7fb
                    else
                      0x5775a7ee06b96f08230fba3206d842a57d9da67c33a
                  else
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0x3de2ad9c4dc537589972494a701bf010450d3306a11
                      else
                        0x2b66f77d5979c320d4d6bb18547a87b22636e314a19
                    else
                      0x1e226143a39cfabc98c51facf98386fccf74e935cdb
                else
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      if natLeBool 14 k' then
                        0x14aec756bcc14b5b244518d9f5259c803aa034fc05e
                      else
                        0xe020cdecdacf52a9cbb7b3f91fda3d623282c8214c
                    else
                      0x9574b13cecde8efe7f997c8a46ba0ef79359057ac5
                  else
                    if natLeBool 11 k' then
                      0x61d7df97f0d0de03abd6b288e4f5408e86cfbaf735
                    else
                      0x3ea64988cf0ede33e126c2bc0152357b7994b6b0fa
              else
                if natLeBool 5 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      if natLeBool 9 k' then
                        0x27096ac68b212aab5cf522f92e7b6e6180f1db7fcd
                      else
                        0x1780c884b5116a7838bfa46353c0762d771a7d863f
                    else
                      0xd8837a2c576551d24c7d41b975a99c0085b832f7f
                  else
                    if natLeBool 6 k' then
                      0x754c296bd5fdbef3f1de946cf3df551bc88b7db24
                    else
                      0x3a2bb267b7193a360c2fc7c2d5c1b5c49f74761f2
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0x190d879bcf6a54a5cd245e73a673772797e15ffcc
                      else
                        0x851e16b3d05edc59235d158d489fd8a6a616b047
                    else
                      0x1852de635618b59ec81dd4b2006bf082f9050b4a
                  else
                    if natLeBool 1 k' then
                      0xc1e7537f2081db94b6601480b4f731c9d2690f
                    else
                      0x8a6f18c2ad7e1e25dd18eb2026c67c4292fb
            else 0
          else
            if natLeBool (k' + 1) 21 then
              if natLeBool 10 k' then
                if natLeBool 15 k' then
                  if natLeBool 18 k' then
                    if natLeBool 19 k' then
                      if natLeBool 20 k' then
                        0x4248f33740bf8a90e0279fc02f81b3381f47f1d36
                      else
                        0x2f880c5bd0d74d059dcfcfbf7169f39e4cd6e6145
                    else
                      0x21d83994491de7646d99f2fc1e74c69265e67da2a
                  else
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0x17e8fe845e5607516bf82e144eb0ebf8cdfc6d2b9
                      else
                        0x10be2df212d7dd10027a995231bdffea69192cb95
                    else
                      0xb9b6671f2f5174b3a27eb4925ac5b59258b44504
                else
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      if natLeBool 14 k' then
                        0x7f46d83a26a8daac18bff864a6898ac0e91174a3
                      else
                        0x56147627d364002f73b5b4b04d9053f78d8749d2
                    else
                      0x3952bf5d779092ecb0b0e271e29209e3ad1e5096
                  else
                    if natLeBool 11 k' then
                      0x257ac94a7419c4d5e07f768e714c2eecf56be18d
                    else
                      0x17f86069324c45819a5ba8221a4cbd4deee07ff1
              else
                if natLeBool 5 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      if natLeBool 9 k' then
                        0xeeb8e4f3b0508226f4957f730404d633d1891d6
                      else
                        0x8f9a3d0b5465d8bdf1d86ec46b3955fd82ec522
                    else
                      0x52a0ac346d33472b90206e80186661f086ae7a5
                  else
                    if natLeBool 6 k' then
                      0x2cc059bf70d9d95d4ed122824f0aa7618ce65db
                    else
                      0x16332241f81287aed996462acd6f3cf4b3c2fed
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0x992adcf054fef13e2f0f2c4269f134fead37de
                      else
                        0x33014eeacfc72ca8651bfb41289df677a850ef
                    else
                      0x94f894c63b20542f5252f99ed9bae7b22e7b9
                  else
                    if natLeBool 1 k' then
                      0x2ee25d6f072aed7c4be571da712fcf50dabf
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
                      0x1925a0783d1c38a03d7d36c2e35762c061a6dff
                    else
                      0x11f743da0912e7c728c93ef6287639b83aea476
                  else
                    0xcbe085040278bb4356940094339834e7dea757
                else
                  if natLeBool 16 k' then
                    if natLeBool 17 k' then
                      0x8f6cf1b13a9624ef376b25a8e141c927785d21
                    else
                      0x63f99e60ecd762d2146a0ba02abd1e1ee31683
                  else
                    0x44f6aa1d3d69f89de75a6f93ab92c371bfda1b
              else
                if natLeBool 12 k' then
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      0x2f01511c66df3c604676ae69b1471e29d5e19a
                    else
                      0x1f98d708a597b216a780fcb4bd40e927e6a64c
                  else
                    0x14e5a64e58e4e18f39635910d4c7050ff78297
                else
                  if natLeBool 11 k' then
                    0xd8e5424b729a89dc78ea949c2fe356811b468
                  else
                    0x8973999691bd8c696d47515e862fc59800462
            else
              if natLeBool 5 k' then
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0x54a17ed22b369993391f3420dbc2666ff02ca
                    else
                      0x323d73f90078aa0c57171643461c7ecbfd4f0
                  else
                    0x1c6e42d8b83f24e2754581562d242e213e4c6
                else
                  if natLeBool 6 k' then
                    0xf10b983fbfff2eab29f4ac8f7e30ef791fd2
                  else
                    0x73f969d9f8540de01e76b99a94d34fd00836
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x2fb420bc3058e5d6b9ddebe30eb407ddda03
                    else
                      0xe9339dacc3804bc58dc774640cf83a7fbc2
                  else
                    0x228f5794650942b9509dd6a7cbfce2ae479
                else
                  if natLeBool 1 k' then
                    0x6b3dce6c04e22c71cf6cc583036548aea
                  else
                    0x0
          else 0
  else 0

theorem seed_ok_20_32 :
    ((List.range (20 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (20 - k')) (valT_20_32 11 k')) = true := by
  decide +kernel

private def part0_20_32 := checkRowStep fullLow 32 0 20 (valT_20_32 0) (valT_20_32 1)
private theorem part0_20_32at0 : CellCommon.checkRange 0 2 part0_20_32 = true := by decide +kernel
private theorem part0_20_32at2 : CellCommon.checkRange 2 5 part0_20_32 = true := by decide +kernel
private theorem part0_20_32at5 : CellCommon.checkRange 5 9 part0_20_32 = true := by decide +kernel
private theorem part0_20_32at9 : CellCommon.checkRange 9 15 part0_20_32 = true := by decide +kernel
private theorem part0_20_32at15 : CellCommon.checkRange 15 21 part0_20_32 = true := by decide +kernel
theorem blk0_ok_20_32 :
    checkBlockStep fullLow 20 32 0 (valT_20_32 0) (valT_20_32 1) = true :=
  scalarAllOfRange (p := part0_20_32) (n := 21)
    (CellCommon.checkRange_of_cuts (p := part0_20_32) [2, 5, 9, 15, 21] 0 (by decide)
      ⟨part0_20_32at0, part0_20_32at2, part0_20_32at5, part0_20_32at9, part0_20_32at15, trivial⟩)

private def part1_20_32 := checkRowStep fullLow 32 1 20 (valT_20_32 1) (valT_20_32 2)
private theorem part1_20_32at0 : CellCommon.checkRange 0 2 part1_20_32 = true := by decide +kernel
private theorem part1_20_32at2 : CellCommon.checkRange 2 5 part1_20_32 = true := by decide +kernel
private theorem part1_20_32at5 : CellCommon.checkRange 5 9 part1_20_32 = true := by decide +kernel
private theorem part1_20_32at9 : CellCommon.checkRange 9 15 part1_20_32 = true := by decide +kernel
private theorem part1_20_32at15 : CellCommon.checkRange 15 21 part1_20_32 = true := by decide +kernel
theorem blk1_ok_20_32 :
    checkBlockStep fullLow 20 32 1 (valT_20_32 1) (valT_20_32 2) = true :=
  scalarAllOfRange (p := part1_20_32) (n := 21)
    (CellCommon.checkRange_of_cuts (p := part1_20_32) [2, 5, 9, 15, 21] 0 (by decide)
      ⟨part1_20_32at0, part1_20_32at2, part1_20_32at5, part1_20_32at9, part1_20_32at15, trivial⟩)

private def part2_20_32 := checkRowStep fullLow 32 2 20 (valT_20_32 2) (valT_20_32 3)
private theorem part2_20_32at0 : CellCommon.checkRange 0 2 part2_20_32 = true := by decide +kernel
private theorem part2_20_32at2 : CellCommon.checkRange 2 5 part2_20_32 = true := by decide +kernel
private theorem part2_20_32at5 : CellCommon.checkRange 5 9 part2_20_32 = true := by decide +kernel
private theorem part2_20_32at9 : CellCommon.checkRange 9 15 part2_20_32 = true := by decide +kernel
private theorem part2_20_32at15 : CellCommon.checkRange 15 21 part2_20_32 = true := by decide +kernel
theorem blk2_ok_20_32 :
    checkBlockStep fullLow 20 32 2 (valT_20_32 2) (valT_20_32 3) = true :=
  scalarAllOfRange (p := part2_20_32) (n := 21)
    (CellCommon.checkRange_of_cuts (p := part2_20_32) [2, 5, 9, 15, 21] 0 (by decide)
      ⟨part2_20_32at0, part2_20_32at2, part2_20_32at5, part2_20_32at9, part2_20_32at15, trivial⟩)

private def part3_20_32 := checkRowStep fullLow 32 3 20 (valT_20_32 3) (valT_20_32 4)
private theorem part3_20_32at0 : CellCommon.checkRange 0 2 part3_20_32 = true := by decide +kernel
private theorem part3_20_32at2 : CellCommon.checkRange 2 5 part3_20_32 = true := by decide +kernel
private theorem part3_20_32at5 : CellCommon.checkRange 5 9 part3_20_32 = true := by decide +kernel
private theorem part3_20_32at9 : CellCommon.checkRange 9 15 part3_20_32 = true := by decide +kernel
private theorem part3_20_32at15 : CellCommon.checkRange 15 21 part3_20_32 = true := by decide +kernel
theorem blk3_ok_20_32 :
    checkBlockStep fullLow 20 32 3 (valT_20_32 3) (valT_20_32 4) = true :=
  scalarAllOfRange (p := part3_20_32) (n := 21)
    (CellCommon.checkRange_of_cuts (p := part3_20_32) [2, 5, 9, 15, 21] 0 (by decide)
      ⟨part3_20_32at0, part3_20_32at2, part3_20_32at5, part3_20_32at9, part3_20_32at15, trivial⟩)

private def part4_20_32 := checkRowStep fullLow 32 4 20 (valT_20_32 4) (valT_20_32 5)
private theorem part4_20_32at0 : CellCommon.checkRange 0 2 part4_20_32 = true := by decide +kernel
private theorem part4_20_32at2 : CellCommon.checkRange 2 5 part4_20_32 = true := by decide +kernel
private theorem part4_20_32at5 : CellCommon.checkRange 5 9 part4_20_32 = true := by decide +kernel
private theorem part4_20_32at9 : CellCommon.checkRange 9 15 part4_20_32 = true := by decide +kernel
private theorem part4_20_32at15 : CellCommon.checkRange 15 21 part4_20_32 = true := by decide +kernel
theorem blk4_ok_20_32 :
    checkBlockStep fullLow 20 32 4 (valT_20_32 4) (valT_20_32 5) = true :=
  scalarAllOfRange (p := part4_20_32) (n := 21)
    (CellCommon.checkRange_of_cuts (p := part4_20_32) [2, 5, 9, 15, 21] 0 (by decide)
      ⟨part4_20_32at0, part4_20_32at2, part4_20_32at5, part4_20_32at9, part4_20_32at15, trivial⟩)

private def part5_20_32 := checkRowStep fullLow 32 5 20 (valT_20_32 5) (valT_20_32 6)
private theorem part5_20_32at0 : CellCommon.checkRange 0 2 part5_20_32 = true := by decide +kernel
private theorem part5_20_32at2 : CellCommon.checkRange 2 5 part5_20_32 = true := by decide +kernel
private theorem part5_20_32at5 : CellCommon.checkRange 5 9 part5_20_32 = true := by decide +kernel
private theorem part5_20_32at9 : CellCommon.checkRange 9 15 part5_20_32 = true := by decide +kernel
private theorem part5_20_32at15 : CellCommon.checkRange 15 21 part5_20_32 = true := by decide +kernel
theorem blk5_ok_20_32 :
    checkBlockStep fullLow 20 32 5 (valT_20_32 5) (valT_20_32 6) = true :=
  scalarAllOfRange (p := part5_20_32) (n := 21)
    (CellCommon.checkRange_of_cuts (p := part5_20_32) [2, 5, 9, 15, 21] 0 (by decide)
      ⟨part5_20_32at0, part5_20_32at2, part5_20_32at5, part5_20_32at9, part5_20_32at15, trivial⟩)

private def part6_20_32 := checkRowStep fullLow 32 6 20 (valT_20_32 6) (valT_20_32 7)
private theorem part6_20_32at0 : CellCommon.checkRange 0 2 part6_20_32 = true := by decide +kernel
private theorem part6_20_32at2 : CellCommon.checkRange 2 5 part6_20_32 = true := by decide +kernel
private theorem part6_20_32at5 : CellCommon.checkRange 5 9 part6_20_32 = true := by decide +kernel
private theorem part6_20_32at9 : CellCommon.checkRange 9 15 part6_20_32 = true := by decide +kernel
private theorem part6_20_32at15 : CellCommon.checkRange 15 21 part6_20_32 = true := by decide +kernel
theorem blk6_ok_20_32 :
    checkBlockStep fullLow 20 32 6 (valT_20_32 6) (valT_20_32 7) = true :=
  scalarAllOfRange (p := part6_20_32) (n := 21)
    (CellCommon.checkRange_of_cuts (p := part6_20_32) [2, 5, 9, 15, 21] 0 (by decide)
      ⟨part6_20_32at0, part6_20_32at2, part6_20_32at5, part6_20_32at9, part6_20_32at15, trivial⟩)

private def part7_20_32 := checkRowStep fullLow 32 7 20 (valT_20_32 7) (valT_20_32 8)
private theorem part7_20_32at0 : CellCommon.checkRange 0 2 part7_20_32 = true := by decide +kernel
private theorem part7_20_32at2 : CellCommon.checkRange 2 5 part7_20_32 = true := by decide +kernel
private theorem part7_20_32at5 : CellCommon.checkRange 5 9 part7_20_32 = true := by decide +kernel
private theorem part7_20_32at9 : CellCommon.checkRange 9 15 part7_20_32 = true := by decide +kernel
private theorem part7_20_32at15 : CellCommon.checkRange 15 21 part7_20_32 = true := by decide +kernel
theorem blk7_ok_20_32 :
    checkBlockStep fullLow 20 32 7 (valT_20_32 7) (valT_20_32 8) = true :=
  scalarAllOfRange (p := part7_20_32) (n := 21)
    (CellCommon.checkRange_of_cuts (p := part7_20_32) [2, 5, 9, 15, 21] 0 (by decide)
      ⟨part7_20_32at0, part7_20_32at2, part7_20_32at5, part7_20_32at9, part7_20_32at15, trivial⟩)

private def part8_20_32 := checkRowStep fullLow 32 8 20 (valT_20_32 8) (valT_20_32 9)
private theorem part8_20_32at0 : CellCommon.checkRange 0 2 part8_20_32 = true := by decide +kernel
private theorem part8_20_32at2 : CellCommon.checkRange 2 5 part8_20_32 = true := by decide +kernel
private theorem part8_20_32at5 : CellCommon.checkRange 5 9 part8_20_32 = true := by decide +kernel
private theorem part8_20_32at9 : CellCommon.checkRange 9 15 part8_20_32 = true := by decide +kernel
private theorem part8_20_32at15 : CellCommon.checkRange 15 21 part8_20_32 = true := by decide +kernel
theorem blk8_ok_20_32 :
    checkBlockStep fullLow 20 32 8 (valT_20_32 8) (valT_20_32 9) = true :=
  scalarAllOfRange (p := part8_20_32) (n := 21)
    (CellCommon.checkRange_of_cuts (p := part8_20_32) [2, 5, 9, 15, 21] 0 (by decide)
      ⟨part8_20_32at0, part8_20_32at2, part8_20_32at5, part8_20_32at9, part8_20_32at15, trivial⟩)

private def part9_20_32 := checkRowStep fullLow 32 9 20 (valT_20_32 9) (valT_20_32 10)
private theorem part9_20_32at0 : CellCommon.checkRange 0 2 part9_20_32 = true := by decide +kernel
private theorem part9_20_32at2 : CellCommon.checkRange 2 5 part9_20_32 = true := by decide +kernel
private theorem part9_20_32at5 : CellCommon.checkRange 5 9 part9_20_32 = true := by decide +kernel
private theorem part9_20_32at9 : CellCommon.checkRange 9 15 part9_20_32 = true := by decide +kernel
private theorem part9_20_32at15 : CellCommon.checkRange 15 21 part9_20_32 = true := by decide +kernel
theorem blk9_ok_20_32 :
    checkBlockStep fullLow 20 32 9 (valT_20_32 9) (valT_20_32 10) = true :=
  scalarAllOfRange (p := part9_20_32) (n := 21)
    (CellCommon.checkRange_of_cuts (p := part9_20_32) [2, 5, 9, 15, 21] 0 (by decide)
      ⟨part9_20_32at0, part9_20_32at2, part9_20_32at5, part9_20_32at9, part9_20_32at15, trivial⟩)

private def part10_20_32 := checkRowStep fullLow 32 10 20 (valT_20_32 10) (valT_20_32 11)
private theorem part10_20_32at0 : CellCommon.checkRange 0 2 part10_20_32 = true := by decide +kernel
private theorem part10_20_32at2 : CellCommon.checkRange 2 5 part10_20_32 = true := by decide +kernel
private theorem part10_20_32at5 : CellCommon.checkRange 5 9 part10_20_32 = true := by decide +kernel
private theorem part10_20_32at9 : CellCommon.checkRange 9 15 part10_20_32 = true := by decide +kernel
private theorem part10_20_32at15 : CellCommon.checkRange 15 21 part10_20_32 = true := by decide +kernel
theorem blk10_ok_20_32 :
    checkBlockStep fullLow 20 32 10 (valT_20_32 10) (valT_20_32 11) = true :=
  scalarAllOfRange (p := part10_20_32) (n := 21)
    (CellCommon.checkRange_of_cuts (p := part10_20_32) [2, 5, 9, 15, 21] 0 (by decide)
      ⟨part10_20_32at0, part10_20_32at2, part10_20_32at5, part10_20_32at9, part10_20_32at15, trivial⟩)

theorem blk_all_ok_20_32 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 20 32 b (valT_20_32 b) (valT_20_32 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_20_32
  · exact blk1_ok_20_32
  · exact blk2_ok_20_32
  · exact blk3_ok_20_32
  · exact blk4_ok_20_32
  · exact blk5_ok_20_32
  · exact blk6_ok_20_32
  · exact blk7_ok_20_32
  · exact blk8_ok_20_32
  · exact blk9_ok_20_32
  · exact blk10_ok_20_32

theorem root_ok_20_32 :
    ((List.range (20 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_20_32 0 k') (Cell20_32.scalar0_20_32 k') else true) = true := by
  decide +kernel

theorem rad_ok_20_32 :
    checkCellRadii fullLow 20 32 valT_20_32 Cell20_32.rad20_32 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(20, 32)`. -/
theorem cellScalar_ok_20_32 :
    checkCellScalar fullLow 20 32 valT_20_32 Cell20_32.scalar0_20_32 Cell20_32.rad20_32 = true :=
  cellScalar_of_parts seed_ok_20_32 blk_all_ok_20_32 root_ok_20_32 rad_ok_20_32

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell20_32.rad20_32` for Product cell `(20, 32)`. -/
theorem fullRadius_20_32 {b : ℕ} (hb : b < 11)
    (s : Fin 20 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 32 b s (111 / 100)
      (fun i => (valT_20_32 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell20_32.rad20_32 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 20 ≤ 28)
    cellScalar_ok_20_32 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(20, 32)` (`k = 1`, `i = 19`). -/
theorem scalarRootBound_20_32 :
    CellCommon.ScalarRootBound (1 : Fin 3)
      (fun j : Fin 20 => nuLawProd (1 : Fin 3) 20 (j.val + 1))
      (fun _ => Reentry.ZProd (1 : Fin 3) 20)
      Cell20_32.L20_32 :=
  scalarRootBound_of_cellScalar (k := (1 : Fin 3)) (Or.inr rfl)
    (by norm_num : 20 ≤ 28) Cell20_32.V20_32 fullLow_template_le
    (cellScalar_ok_20_32 :
      checkCellScalar fullLow 20 (Event.width (1 : Fin 3))
        valT_20_32 Cell20_32.scalar0_20_32 Cell20_32.rad20_32 = true)

end

#print axioms seed_ok_20_32
#print axioms part0_20_32at0
#print axioms part0_20_32at2
#print axioms part0_20_32at5
#print axioms part0_20_32at9
#print axioms part0_20_32at15
#print axioms blk0_ok_20_32
#print axioms part1_20_32at0
#print axioms part1_20_32at2
#print axioms part1_20_32at5
#print axioms part1_20_32at9
#print axioms part1_20_32at15
#print axioms blk1_ok_20_32
#print axioms part2_20_32at0
#print axioms part2_20_32at2
#print axioms part2_20_32at5
#print axioms part2_20_32at9
#print axioms part2_20_32at15
#print axioms blk2_ok_20_32
#print axioms part3_20_32at0
#print axioms part3_20_32at2
#print axioms part3_20_32at5
#print axioms part3_20_32at9
#print axioms part3_20_32at15
#print axioms blk3_ok_20_32
#print axioms part4_20_32at0
#print axioms part4_20_32at2
#print axioms part4_20_32at5
#print axioms part4_20_32at9
#print axioms part4_20_32at15
#print axioms blk4_ok_20_32
#print axioms part5_20_32at0
#print axioms part5_20_32at2
#print axioms part5_20_32at5
#print axioms part5_20_32at9
#print axioms part5_20_32at15
#print axioms blk5_ok_20_32
#print axioms part6_20_32at0
#print axioms part6_20_32at2
#print axioms part6_20_32at5
#print axioms part6_20_32at9
#print axioms part6_20_32at15
#print axioms blk6_ok_20_32
#print axioms part7_20_32at0
#print axioms part7_20_32at2
#print axioms part7_20_32at5
#print axioms part7_20_32at9
#print axioms part7_20_32at15
#print axioms blk7_ok_20_32
#print axioms part8_20_32at0
#print axioms part8_20_32at2
#print axioms part8_20_32at5
#print axioms part8_20_32at9
#print axioms part8_20_32at15
#print axioms blk8_ok_20_32
#print axioms part9_20_32at0
#print axioms part9_20_32at2
#print axioms part9_20_32at5
#print axioms part9_20_32at9
#print axioms part9_20_32at15
#print axioms blk9_ok_20_32
#print axioms part10_20_32at0
#print axioms part10_20_32at2
#print axioms part10_20_32at5
#print axioms part10_20_32at9
#print axioms part10_20_32at15
#print axioms blk10_ok_20_32
#print axioms blk_all_ok_20_32
#print axioms root_ok_20_32
#print axioms rad_ok_20_32
#print axioms cellScalar_ok_20_32
#print axioms fullRadius_20_32
#print axioms scalarRootBound_20_32
end Uniform2754.ChainDetailed.Product
