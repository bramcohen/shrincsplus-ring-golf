import Uniform2752FinalPProductFullLowDefs
import Uniform2752FinalPProductCell24_32Defs

-- W20 scalar measurement v1 ScalarPiece24_32
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `24_32`. -/
def valT_24_32 (b k' : ℕ) : ℕ :=
  if natLeBool (b + 1) 12 then
    if natLeBool 6 b then
      if natLeBool 9 b then
        if natLeBool 10 b then
          if natLeBool 11 b then
            if natLeBool (k' + 1) 25 then
              if natLeBool 12 k' then
                if natLeBool 18 k' then
                  if natLeBool 21 k' then
                    if natLeBool 23 k' then
                      if natLeBool 24 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      if natLeBool 22 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 19 k' then
                      if natLeBool 20 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                else
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 13 k' then
                      if natLeBool 14 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
              else
                if natLeBool 6 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      if natLeBool 11 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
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
                      0x33b829ca5ece9eafb352629c525252b60fd04e0a6c760fc96434c7ee9748e
                  else
                    if natLeBool 1 k' then
                      if natLeBool 2 k' then
                        0x13d5b0e9986571f07967e8139c89bb201fcff9a83e3d442c232943b3e30f5
                      else
                        0xeef599f2e39a580a3232055409643a98e4a8352cd921f697593cb69da70
                    else
                      0xdc9ab87e5d2666eb54762098165e8486d2e544c878a7a3c32502929d8b
            else 0
          else
            if natLeBool (k' + 1) 25 then
              if natLeBool 12 k' then
                if natLeBool 18 k' then
                  if natLeBool 21 k' then
                    if natLeBool 23 k' then
                      if natLeBool 24 k' then
                        0x770f0cc86fb03f29ea4e15598e67a4bd00e30d841f96e9830d96892128cea4
                      else
                        0x58e05f810b72b0b4fb4a44c7f5cbf0533f453e9512774588daafa5a5c68e4b
                    else
                      if natLeBool 22 k' then
                        0x4207662c49a19fdae110f72bcf2fd4f8b8e8f96dac5584ee540d1b2c211dcc
                      else
                        0x30cd48224983fe5be5e3fdf2d1fae2845ed11d89304da3e818f3fd0370f92d
                  else
                    if natLeBool 19 k' then
                      if natLeBool 20 k' then
                        0x23de22a60439b614c8bd808a18754594c3cbce49774de469d5b43dc404f342
                      else
                        0x1a336ea3589055bb3d39493a867b426d55eb3867022e6efb720b74bd7bd9ff
                    else
                      0x1302fb0cdfd3e5d5b4760cef63c0bebbd6f936fe7d1906ee018cd95713ca6f
                else
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0xdb18985547bacfa1859c69a5e7dcbc8fa9188f79abb4ea177a58cb2842eb9
                      else
                        0x9c84bf67607c62b0e2b39095b74230165d49e8adcfc7f7e33c73e0b60df84
                    else
                      0x6eca8fa2f0c8d25efb7d19b8c9e9489b9c36413c5d1b4498b13731988b97d
                  else
                    if natLeBool 13 k' then
                      if natLeBool 14 k' then
                        0x4d9cc6e02c6b5a9d389280913787c1abbc5226822865e3926f33b11211337
                      else
                        0x35ba2b34a0335cc82a8c453c4ce8d8e9a8d7eb1362a55c8196ff5aea7c531
                    else
                      0x24af13c2d1542d33978428e38628875ca977f9163b61698f6577c4421fc08
              else
                if natLeBool 6 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      if natLeBool 11 k' then
                        0x18a4f144a5260df1f19ba3d8fa35d7d62faaf7f44cde45c0fec23de4362c5
                      else
                        0x103cce20d738a938995924235316b36cd36d0a64bf8ca6708f833e95d6e8a
                    else
                      0xa72610a3e6f79d51264b0bac7954eb52811fd04b31927ed69d3edaee6a56
                  else
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x685cf02840289fbbfd7de6aa181dfe1500c3f2ecd49e1a7b17bec01c6d3b
                      else
                        0x3eaa0f1adaa5e41850c028f190011e7cb16ae0125774847fbf15aedf9d3a
                    else
                      0x23ac381e671106e18535fb01d3f64f14bfc17af4b33bef0aa83c60af6e1f
                else
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      if natLeBool 5 k' then
                        0x12caa9e37ac16cc5e3e0b5a0dca02d834d2398833a9a648c9fe386f2a841
                      else
                        0x8be9f9f9d5129c644e0e87b0f11a49f6be6b9f41dcd873df7cc9ffb8efe
                    else
                      0x33c63a8c6cebff3f827e5b50485d215a93d828ac4659040fbcc3db5d464
                  else
                    if natLeBool 1 k' then
                      if natLeBool 2 k' then
                        0xb3e580e2cabe0018e9ea502bc7a3176863c126a0bf39582a4a5b292596
                      else
                        0x77e3c685707bf5a3e47f5074f886fe78df24f8ab63f8ba86841edc0de
                    else
                      0x49d68fa7126d5349bec9497edd062e4619133bdde0f19fb7de09ff0
            else 0
        else
          if natLeBool (k' + 1) 25 then
            if natLeBool 12 k' then
              if natLeBool 18 k' then
                if natLeBool 21 k' then
                  if natLeBool 23 k' then
                    if natLeBool 24 k' then
                      0x5989c10aa01d07355097ebafeae9330f5f91b32217a75294d568ddd4a17b
                    else
                      0x423d8c73fba7445924236310884ea35dcadea7e72e78c0a3f88710ad586b
                  else
                    if natLeBool 22 k' then
                      0x30c8a7c9aa6623ef08419c29f287584b579eb06ad58dff58495fdf0d5dcf
                    else
                      0x23c00bbbdf1c193497aaba636f8456240f3ea60581b0ed13904722156b7b
                else
                  if natLeBool 19 k' then
                    if natLeBool 20 k' then
                      0x1a0e7273b846c8576b488fa1249a4cece0721af499af968351e2cc6fd92c
                    else
                      0x12e08c553bbcca1b4ef12b7e377e09a14dc5d79547841ca27d4732e28f86
                  else
                    0xd95afa7d72a45f5a9682aa378451700712a96c9ed1b11c10e1405592144
              else
                if natLeBool 15 k' then
                  if natLeBool 16 k' then
                    if natLeBool 17 k' then
                      0x9b403dc12a3edd7d741baaa810a0f0ba5e52f6a7f4d71308cb3710e024e
                    else
                      0x6df6128e0b28cff02136f795180e58308235c10e51f7a133921f5d540e8
                  else
                    0x4d2491aed9dd3de91fbc38a8bdcf4e1ebb3bc2096776951bae7f2c3a657
                else
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      0x3587f06d0c8781557e3351094b7589f75aaa016498461f5384ea8731fda
                    else
                      0x24ae228e02f78e4f92c654338ca1f07dfeb10334dcc2ccd2a52e24acc69
                  else
                    0x18c4037c30cce07a65c4f1b58001d2e78cfc8ac0ccd7e0abe2dc9ce0608
            else
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x106e78eccb1ac5b268122d53ef0829ce6b42e8e15d7d1f4d52aa0309a2b
                    else
                      0xaaccda4ee7a3e8431cf8782629d5923920ed638208fa4b075125094b2b
                  else
                    0x6c222384abe1c9e22a375ea3ac743c400625d72192305867c0454770d6
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x4244d9aa1b311b63fec78d8102e204b6a11222bafee41051a5e5f44df4
                    else
                      0x26ee7ef799c58825d0192a2cf6e47d67f66231c698c39fd11a4b589c0b
                  else
                    0x159854d19f24348011fc3b4d771827a1a909fea83960259f248f2b708d
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0xb0612fa617c5a4917c9215e9eba0855c8991531237fe28ac963a94ba2
                    else
                      0x4ee98b96b721a45052914d48f22a54d68f5138b3dabefd8a7fa78f642
                  else
                    0x1bb9dd354bdb4e732ddf6e5bee62cba90b5937837614235b3c8f2334a
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x5964e964f69a412fdbfc6abbba2786bf2abeff456c74eb125d64ee9d
                    else
                      0x308fcfd40246123db71268238028199d4d6674cd614dd7910ff0a85
                  else
                    0x24ad23e3056aa92539278edf753f2cdc25bde886592b0ab8caf4d
          else 0
      else
        if natLeBool 7 b then
          if natLeBool 8 b then
            if natLeBool (k' + 1) 25 then
              if natLeBool 12 k' then
                if natLeBool 18 k' then
                  if natLeBool 21 k' then
                    if natLeBool 23 k' then
                      if natLeBool 24 k' then
                        0x30c8291af95857f3d0a4ece333098c14e2ada8c7953470880cf4d01d1d
                      else
                        0x23f6af66331ba1eafbc1a1147bc27a58088a7305938701fffd4daee7b1
                    else
                      if natLeBool 22 k' then
                        0x1a642942fe90bbefec7f1c0e5cd1bc8694ce4837665789044fa93d3cf0
                      else
                        0x1344d73f076a10267a019b498b627520f6dee92f6edd33c690cc4a3ccb
                  else
                    if natLeBool 19 k' then
                      if natLeBool 20 k' then
                        0xdfd93c0b2706ac8894d690827811690220548a5584dcf3e1c0be1c8a9
                      else
                        0xa187fe80f53c135a42e6bd1da173623ffb62393609f79fb7620db5524
                    else
                      0x73c46a6154cd711b4b552c44a23432a0281b303e131aae2ea6a7cdaee
                else
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0x525615533629b9570fb123e3efb36a667e61a4fdbbbc8dac120fd41c6
                      else
                        0x3a0ea06795d666be31f4c1bfff8a6c2e93f40a05ee69715ab45fbcab2
                    else
                      0x288a16e2d518bc85cabc3aad40c18be43a99d530bac2b1fc9703111e7
                  else
                    if natLeBool 13 k' then
                      if natLeBool 14 k' then
                        0x1bfe26f43535d20dd73be14e6f3176e6b0ed9438df5ac56644079aa6f
                      else
                        0x1314cef86756bbf2df214045ec784da14ee3fcfcbd372f0612f861ad7
                    else
                      0xccfdd3ee62cffa8a6ac5809d6418a11f332dda6f578e6deaa49dea00
              else
                if natLeBool 6 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      if natLeBool 11 k' then
                        0x87338670be950d5819193442908dc0b27c3b003c39983b233ce5ece7
                      else
                        0x5745cbedd21f367645da665424125bce7bb6ae4dcbdabf62633cba75
                    else
                      0x36dd705faba0e6a96fc3a80ce52aced7f0acae4a78fc38d4a717dca7
                  else
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x215cc65d2e4dd450d3f3439dca6cb9f374e33fcdc96c0b19b2ebef3a
                      else
                        0x136d6e763e8e9e1c19b6fe67b50cc7111a500fe6be22880784ae2888
                    else
                      0xaaa8c45ea0d8f5d39d0af3f5887069e0d3684f0fb28e9003fb0c178
                else
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      if natLeBool 5 k' then
                        0x560a8cd526268edf927b04d250024a9cd37b95d86031429d324ce29
                      else
                        0x25e22178029a38ac98613c629110b8a2269dd7b44b556365f5fc955
                    else
                      0xd02eb326e1fe5356e550b016734cb9ea9ac229e2fd35bc97051a33
                  else
                    if natLeBool 1 k' then
                      if natLeBool 2 k' then
                        0x2878ddd33b00c8602cd722430e315fead3e2bad2ca15cc9cb16145
                      else
                        0x15cdaba8f483d268facc8e87d55c151bd23f8ad6b01eb6aa65769
                    else
                      0x10b9a082ce6eb328de39bb08efbf9e2f43438223a39e4c368de
            else 0
          else
            if natLeBool (k' + 1) 25 then
              if natLeBool 12 k' then
                if natLeBool 18 k' then
                  if natLeBool 21 k' then
                    if natLeBool 23 k' then
                      if natLeBool 24 k' then
                        0x170a075c566ca1c8c8895c624922076a7761d5977ad8cb678f7e622c
                      else
                        0x10f52c0183211951a8d9064fba76453b857b382f320074c6a7eee3a7
                    else
                      if natLeBool 22 k' then
                        0xc6c57b69f817a8d22b25a64f0c3c6659582171aafb9a1e205614c38
                      else
                        0x90e00ccdde6ecfae4ac60a3bbc6de25abb6b54341697712686fdcba
                  else
                    if natLeBool 19 k' then
                      if natLeBool 20 k' then
                        0x68ffb54748903ddab4c81f6220a414485fd7a0215655beddd498865
                      else
                        0x4ba018d2e09849ffca2ce243ec3546639c5a21dc95a9fead59e2a50
                    else
                      0x3617d46c110809c1eb763910e4da1a823adf245ebc1eb85c7216860
                else
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0x26649da5e9aacd5d2f163fce3da7bde5eaf2ae9638c8c96d8ffd82e
                      else
                        0x1b036775d3ab0489f4cfc62c7e9aba498a78e29111ed7204a81acf0
                    else
                      0x12d1d07c724e2d41b99fb2464e878ba6353387aec26c860e9076aa1
                  else
                    if natLeBool 13 k' then
                      if natLeBool 14 k' then
                        0xcf6bba4cc0faed35b41b54db1ca898944ff16e8de0067bb3266cd3
                      else
                        0x8d06df36489e7ce155006931a691c6742f3d3842b6f066a106d6ed
                    else
                      0x5e6eb5e09a750c9a001bb7c18826b3b5364f17482c64c5595d1a47
              else
                if natLeBool 6 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      if natLeBool 11 k' then
                        0x3e19669f35e4d9455783310b9887c61c2295ee64793ce7b5d6db51
                      else
                        0x27f4fba1e520454faf93d29ec145b7443596bee671e527f1d9e8fb
                    else
                      0x1907f4cc804ba3f579bda156de5d6f390c5a56a1c19aac271ae49a
                  else
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0xf293bcf1fa6f8231fabb8c0b9a15d62eb666f3f450378a97e904c
                      else
                        0x8c9eaeb567f665b3784165bddba930066d5bfd30630bca71a8b95
                    else
                      0x4cca590b2d48d06f0c08eb89ad28c84967ee7fd325dbac6290840
                else
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      if natLeBool 5 k' then
                        0x26744ccceee6652490d5199c31939258be68153f5bc7d4f8103cf
                      else
                        0x10c61b00df1f1ec38bd3844d6d1e5fefe321ec91b7673e23b24ea
                    else
                      0x5ad29cf03b0e0a2c0396ad54856a3d5cea12123eac38f84984fa
                  else
                    if natLeBool 1 k' then
                      if natLeBool 2 k' then
                        0x112c93b8f6865c24a57847a8d0161e4efb78e71c3b5bdf04d3b0
                      else
                        0x93b4b3a39a63e292112dc5ae52c8d0c3f52115f1ad47bd013d
                    else
                      0x757002bdf6ed3702b67a0e717ba965d5721f35e9365f2926
            else 0
        else
          if natLeBool (k' + 1) 25 then
            if natLeBool 12 k' then
              if natLeBool 18 k' then
                if natLeBool 21 k' then
                  if natLeBool 23 k' then
                    if natLeBool 24 k' then
                      0xa19f5e5ac5a9bd4562ec9309085db3d388bde80f0f723c2fc45fd
                    else
                      0x76d8ca2fd048cf5e655ea66c5031532391fd88dcaf12b6d83ac3d
                  else
                    if natLeBool 22 k' then
                      0x56fb3cd0b4f1b1b8a43ad3cc570cd9cca19ebf4bb2f6c1d188a15
                    else
                      0x3f550272b1262bcfa9d133e9bbd557d78001a05c2a29326959b81
                else
                  if natLeBool 19 k' then
                    if natLeBool 20 k' then
                      0x2dda0bc765a42c377f2b5cae0623889842c443a1e2c7fd7cb5387
                    else
                      0x20fd14bd8f663693076505011b45f54c727a28cb98dd9b3ba9b71
                  else
                    0x1791b8fc3a7fc1c9121e365e635ef8f9ca8c0a96fc84e1f6dc49e
              else
                if natLeBool 15 k' then
                  if natLeBool 16 k' then
                    if natLeBool 17 k' then
                      0x10b571cd709ce8b6ef5b18d15b1e79515ac28c2f7f4ef6603696d
                    else
                      0xbbdec0fb7349eb7b25cd78435c3b6bc8c09ec9711b5b408058c1
                  else
                    0x82b7e6c233bc8f6bc4c59374771e4028cfecd7d82f3ebfa84957
                else
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      0x59ecdf43d3d661af3cb34ca11674e516537660228713e1382c7f
                    else
                      0x3d0e5bcb3a4c303d3605f185f7df178cabfb7952f69f40a3b48c
                  else
                    0x28d3067e8e408b3873a6385aef991bcc6132bbbe00b3cb9ac56f
            else
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x1ace383354f7271c4d27b9d1dc74f4d7d90a7d4e96c9a45c7bb3
                    else
                      0x113862e184bcdbda481a0301c86e4f4d7a01ca6bd3ac02ee44f2
                  else
                    0xac505b6b1debee429acb5b0a0bbcfeea4bb225b1c4e7e57f471
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x682f5fa333a558409af14f260d15bc16471eb7c856ecb5584c2
                    else
                      0x3c486b69cccfc997a8def55a8d001aa1d34d1197ef49056199f
                  else
                    0x20dace5567a7cd314c5300d60c28dcc32677c10925290b3e8eb
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0x106b0a871fa4d3c6ed184231497db2fbd2bf0b8931df540aea9
                    else
                      0x7254b87fd4fc8f1e0a7d35b3a92a4dfe088c686c82534cda7e
                  else
                    0x269a875d75050ced476e119d69bdf0d8c9e9e71d984dbc21ea
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x749c89cb78f34a9687c1f44f567e36f8fd172ca27a89130ce
                    else
                      0x3eb98b6e8fbde199cfa42246cfb421de30ddf0da564e524d
                  else
                    0x31e0f1972b53297cf6b8eaf389f7e3294f26f75784d491
          else 0
    else
      if natLeBool 3 b then
        if natLeBool 4 b then
          if natLeBool 5 b then
            if natLeBool (k' + 1) 25 then
              if natLeBool 12 k' then
                if natLeBool 18 k' then
                  if natLeBool 21 k' then
                    if natLeBool 23 k' then
                      if natLeBool 24 k' then
                        0x44cc975119823d81139ee72657ce6a539760740bdb242d35f9a
                      else
                        0x3295664728c1f75ce366cdeb9df084e7fb2386e3bc8b0ee83b9
                    else
                      if natLeBool 22 k' then
                        0x250415ac3b3f6de2ba95bc66c28d79d302344bf5fca3dcf1c5a
                      else
                        0x1af2b0c42a174c4ebb0b5375217a09d9cd0470c6495dacd1309
                  else
                    if natLeBool 19 k' then
                      if natLeBool 20 k' then
                        0x1381e463fa83a643c0ba994d76fd22eff989bf1e2e71d4d514b
                      else
                        0xe086c2a3063ccf215bb5425cc6b8d679c36da245aa851e9a94
                    else
                      0xa064f528d6549685970d7cd1406983e49f0ce25abca12cc29d
                else
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0x71b10aaea40e48bd2ed776941c5210c078dd86b174c6391674
                      else
                        0x4fe264498aa6c3177fd5acd42d5257d39071ba82bab8141c0e
                    else
                      0x37933ca103397ef900b0d17eecf169445b253ac5ba3958cf62
                  else
                    if natLeBool 13 k' then
                      if natLeBool 14 k' then
                        0x263a03b8f5144ec040fa07448764cffef19a72e1feee82cbc1
                      else
                        0x19f3715c64649aece09358c0fceeb570cc6cd23b1718c633b7
                    else
                      0x11596fcff88843db9c441579e32dc5b3f8f2d7cbe5c530c00a
              else
                if natLeBool 6 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      if natLeBool 11 k' then
                        0xb63e1723be7824fa8ad9d4532eedbb01ebb50ef7466693d74
                      else
                        0x750f2a5a6405ddcf0c548674a81a4c4bca646214debef7b99
                    else
                      0x49330e9db1bad00c7e4dce42d63b232f7c18ccbbf01d30227
                  else
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x2c40918d61f087fae73b311756f07f40dbd293374532a7438
                      else
                        0x199a021d0768908b6d948abbed968843a8b01d0760c9d2fa4
                    else
                      0xdf38a711312273dd2c1c3949c7b7405562f88298042e027f
                else
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      if natLeBool 5 k' then
                        0x6f88dbec7fb28524c05eb773f5f09c3734893df8730139a6
                      else
                        0x3089c80c2a0d8c134c5bc634353c30bfeb2066b881cdfc46
                    else
                      0x10633fc009d39ca993373d87f253b08109225352544ae54d
                  else
                    if natLeBool 1 k' then
                      if natLeBool 2 k' then
                        0x31813e14c42d55117204cdda5d5cf99651c96083afd9581
                      else
                        0x1aa13f0bd1cf854595dcd0f362faa5f0ef206f931b3e04
                    else
                      0x152cdca928b65576b4676f785e57484ec81d60bda19f
            else 0
          else
            if natLeBool (k' + 1) 25 then
              if natLeBool 12 k' then
                if natLeBool 18 k' then
                  if natLeBool 21 k' then
                    if natLeBool 23 k' then
                      if natLeBool 24 k' then
                        0x1d354d6beb57dd7331b9fd0392b88c8e2eabcbc3f6cabc56c
                      else
                        0x157993fc790900c69a60cf08afa69742f060a76f140d7b8be
                    else
                      if natLeBool 22 k' then
                        0xfb7020fea004315ba2b3b9a0538f2fa47b8e20eb12265a0b
                      else
                        0xb70cb7a689aa2261586468acb26116af6536cc5985fe282b
                  else
                    if natLeBool 19 k' then
                      if natLeBool 20 k' then
                        0x848208b9bfdbf9f640834ec835c6e836fbe24f7b53b7e375
                      else
                        0x5f524c84923bd89664f8c5b75e3df349994e4c31fd1811d3
                    else
                      0x44183d6c1292ad3bc1429b24c3b550a4a37444d07780f912
                else
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0x304470302df46b96abab271c294b5b9ce7bff0f830b667a0
                      else
                        0x21ea2966dce68a06b255f2511b8055eb7fc3e12d217abe6b
                    else
                      0x179828171cb81f0e3cd4b24f8be90a415ea6659b138fd0b9
                  else
                    if natLeBool 13 k' then
                      if natLeBool 14 k' then
                        0x103aa828737fdee6eca7835a1c43732f1fd53aab4868e21e
                      else
                        0xb047d4e496e7c08bb63eb803d3bba399a1495fa3d3b3262
                    else
                      0x75da1faecea39cb55399d96a78ce5498e4818c65e4939db
              else
                if natLeBool 6 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      if natLeBool 11 k' then
                        0x4d5f56bfa417558e4881a374f9e8d97476d06ba880ca9e2
                      else
                        0x31b2e0e9a5fe0f6c80b20b818ef3f534e0719ae3bd4c42d
                    else
                      0x1f13f04ee48de2b0996d7f347649cfb0d0a2fcf754ae530
                  else
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x12c9c3074759b97f56b58a07e3b373c59834ca33a2d299e
                      else
                        0xadeab398fa8697fae5bfc951dba968482a80ca1831302a
                    else
                      0x5ec6a0a0416d8f3a9ec884f84dce415122977f1264fb4b
                else
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      if natLeBool 5 k' then
                        0x2f5b565861cbd46a467979d315a0a00088206a5ae3607a
                      else
                        0x149c14a000c89144fe6a3b72a598c7ff6b9af030279c27
                    else
                      0x6f5703aafa4d31bfeed5d9fb64c68e5f0b3c3843f3fc1
                  else
                    if natLeBool 1 k' then
                      if natLeBool 2 k' then
                        0x15061e56db6e61839aa8cbff48e19825d8c70027b4c40
                      else
                        0xb4ffcb63544fe9d6110289cd706a00347e4e1a33849
                    else
                      0x8fd7ee43f34933894bf819872c6d852fe417c81a2
            else 0
        else
          if natLeBool (k' + 1) 25 then
            if natLeBool 12 k' then
              if natLeBool 18 k' then
                if natLeBool 21 k' then
                  if natLeBool 23 k' then
                    if natLeBool 24 k' then
                      0xc670e11641e852676e6efd6fe41e135978b0edf303f14b
                    else
                      0x91e955e3c58d681dd1a53675e7a9fdc8b33c6f140de662
                  else
                    if natLeBool 22 k' then
                      0x6ac86538df5c2b8af6deab5562209b4875eb9335ccef98
                    else
                      0x4dbeb804a27d9c440c480a9c47d4b17cb688363a8044b1
                else
                  if natLeBool 19 k' then
                    if natLeBool 20 k' then
                      0x384884b99a3e872464f97224518d294f7a7712f07900f9
                    else
                      0x287dcea98ee888ef2a509efc5114f7079a255573f6bb52
                  else
                    0x1ced9fc2135767fc259f655fa20b2d9b465bd2763b4759
              else
                if natLeBool 15 k' then
                  if natLeBool 16 k' then
                    if natLeBool 17 k' then
                      0x1481c1af87fed1dc1d939b43d906bc474b53878e910de8
                    else
                      0xe6908c1b2a57ed26ca51858452bf254740b2f7a9d3ae3
                  else
                    0xa06b13514665f533224ec0d28cc1aedc61360ed09afe0
                else
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      0x6e5a57da6f4fcaf0ef12249440e1f930cd2b057d87760
                    else
                      0x4aec726215b341ac1a84cbd83da90be136e023acb3023
                  else
                    0x32187f1ae6e9ad46d3e79378974afb807ce585786f485
            else
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x20e496ec7b29ee0230a8e73f371740dfbf1241f7f2269
                    else
                      0x152189df0fa44d4f512dbae6394834a05f9418b96cf78
                  else
                    0xd373b606ea25ed8db620a962bce7aca7e41dbede973f
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x7fdafa70bd16eb8013d082aac7f3940c84a5eab39bb2
                    else
                      0x49fc3f8ca17f596d681dddb3f388f047a5989a171dc7
                  else
                    0x2854143570447abbba28197a23aef32c4ec7fc10e4f7
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0x1428595971a3a1dfa2a305749937fbcf3b1fa75c2b57
                    else
                      0x8c6db0fa876ce93516534cf08feedb203e911d6dd23
                  else
                    0x2f73f1e83b7d2202cccdd025cc5c53b2efe0dd16bce
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x8f9ca38d5de4e3129eab84aa8a601427a2b1fcbbb9
                    else
                      0x4d99e30c5d43c5dbb2909e76be9d0b2274dc0fead
                  else
                    0x3d26935d716c4df3d5ed6cd0332023a2aa10cd6
          else 0
      else
        if natLeBool 1 b then
          if natLeBool 2 b then
            if natLeBool (k' + 1) 25 then
              if natLeBool 12 k' then
                if natLeBool 18 k' then
                  if natLeBool 21 k' then
                    if natLeBool 23 k' then
                      if natLeBool 24 k' then
                        0x548eeb2b814355e2473712eb95c3df1337e9b75783fa
                      else
                        0x3e2ed4f2659774be40d743d701c5ef0166ab3541f2fd
                    else
                      if natLeBool 22 k' then
                        0x2d837f76c8e6f3221d1ac755a0a8b76e71e076bb3840
                      else
                        0x212440976075db8e58a17a81c9002a6fc40db732f77a
                  else
                    if natLeBool 19 k' then
                      if natLeBool 20 k' then
                        0x17ff0a22dcce50a9039e8cb03961f54b40948e8de816
                      else
                        0x11441a4acc92efcb555dcf6428e77bdf30be5f15ca68
                    else
                      0xc565702ede5bf50e04041b51ff20782b444b41eeddf
                else
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0x8bf4669d2d36f4a65a9ee9783afec26f39cfb033a65
                      else
                        0x625d264cc6303cd6c97efc205b411d4f6ed0d0fc441
                    else
                      0x4473475a8052b430e1f1f6dde30d8b38e1ead82a4e2
                  else
                    if natLeBool 13 k' then
                      if natLeBool 14 k' then
                        0x2f18b5a276e6b2f84d52d12ed82bdd9ff7f907ee1e8
                      else
                        0x1ffb87ad66473da78edba488f10395cd3e7f3fe0ed6
                    else
                      0x15639549296bcadcb0cc9d2e1960af490e6fe27340a
              else
                if natLeBool 6 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      if natLeBool 11 k' then
                        0xe0c23fd2a4f7c5a648b1d9a7f756a14d142c993a20
                      else
                        0x906d57f5886162a8ff8c7b72b1e7fd989d823102f4
                    else
                      0x5a5aa4fdac73ae16c97ce1e5fe797933f66f575198
                  else
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x36a6b555280384df95438000ab31cc3a27248f1692
                      else
                        0x1fa310de640bde292c64c92f4470b95ced2c64436b
                    else
                      0x1140c2da8e8cb143dba6fa882d2c6cb3da605680a6
                else
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      if natLeBool 5 k' then
                        0x8a0f910e989224c18e17bc1bcd18b6ae524ebf567
                      else
                        0x3c298a00d4b7a19f1aa2c2b86c53ae037bdc6e3be
                    else
                      0x145b34234791b121b474ac48a7b920d909538b7a0
                  else
                    if natLeBool 1 k' then
                      if natLeBool 2 k' then
                        0x3dc3867d4067618182a578063b982fd5e6491cb9
                      else
                        0x2189d746b72e92d8a02289191ec12893ff59e2d
                    else
                      0x1a2cdfb960ab5ae5e8e2c45dd3be66b63c715
            else 0
          else
            if natLeBool (k' + 1) 25 then
              if natLeBool 12 k' then
                if natLeBool 18 k' then
                  if natLeBool 21 k' then
                    if natLeBool 23 k' then
                      if natLeBool 24 k' then
                        0x245c25b70fa907305144fe593668a1767bb4e88960
                      else
                        0x1ab15342e24c618473e0ac0d55c39ebc1b4ac0be22
                    else
                      if natLeBool 22 k' then
                        0x13810057ddb31c125879d58a8284396605a730272d
                      else
                        0xe2d98fae068cacf222382ffe98a201a937fa3838e
                  else
                    if natLeBool 19 k' then
                      if natLeBool 20 k' then
                        0xa3f9d2a50459b74a5532021d7b141ff20d3de2e4d
                      else
                        0x75ca3c0fa9a64e7e7ff4a1965d4ac3faba61d6ad7
                    else
                      0x54071ce6d02415a5eed83c43a60b5aead59afd50f
                else
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0x3b7ad47f218fa3076ad2b1fd16fe2e99437e22443
                      else
                        0x29bcd19fa483f4d1dfbfef96803511c114475e40e
                    else
                      0x1cffdc4f032cb2ddb7c858afad56cf2649d850c03
                  else
                    if natLeBool 13 k' then
                      if natLeBool 14 k' then
                        0x13ec222a3de56bf6576ae7995cd1bebf0a0d4fe40
                      else
                        0xd824ba1704c00268eb28a3e05bd12cfd1833157c
                    else
                      0x9057f4d36549d2fece05be01be9321d3e2f6d379
              else
                if natLeBool 6 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      if natLeBool 11 k' then
                        0x5eab3c7b23d6ac6ec1711b8c78dca45254c6e53e
                      else
                        0x3cc0ff2d68830b5f506617ae029b71659cb2b160
                    else
                      0x25f63852af724262ca48d6aea7db2d55f014f11c
                  else
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x16efae8b00b55a976f0ca376476b0eb7c30053b1
                      else
                        0xd43db162d7a4cb45158cf9f37c82c26cf61b92d
                    else
                      0x73a924286adc46b93cae951e59746f63de3dc29
                else
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      if natLeBool 5 k' then
                        0x39d2bb8894379b77329abaa75fdfc93001bf947
                      else
                        0x1932f91b030025867b06cd81ad0025a9a8ca3f5
                    else
                      0x8874cd2e8b1ad184915d0763e3fa1a3a6fff0c
                  else
                    if natLeBool 1 k' then
                      if natLeBool 2 k' then
                        0x19accbf77cdd801ef454ae2687cf8677c10032
                      else
                        0x8bbd093b6ad5940a7abefa943e3eaa167f2b
                    else
                      0x0
            else 0
        else
          if natLeBool (k' + 1) 25 then
            if natLeBool 12 k' then
              if natLeBool 18 k' then
                if natLeBool 21 k' then
                  if natLeBool 23 k' then
                    if natLeBool 24 k' then
                      0xf1ed3bedec501d325f90e0e1a5e3162dbdd05ac
                    else
                      0xb101b2bd0399975c218fb212d86e95feb1e6fa3
                  else
                    if natLeBool 22 k' then
                      0x80e16c9dfde6a6ce42c93586d4fadaf599fb389
                    else
                      0x5d575e1d716c15556008d9159e7797916e95c3e
                else
                  if natLeBool 19 k' then
                    if natLeBool 20 k' then
                      0x4334f6f8a843a07dc4462636544eafcca322b7c
                    else
                      0x3013a7166f7208b4b732bb3599afded42299fca
                  else
                    0x2224f744626086d76ca7785db88d8b1e406e45d
              else
                if natLeBool 15 k' then
                  if natLeBool 16 k' then
                    if natLeBool 17 k' then
                      0x180dddea9ae52b225dd7e07a1dff5b40b412532
                    else
                      0x10cab9462a7975dcc37e19ad73fd42175967f44
                  else
                    0xb99eef7272bef1428d0099043eda7268840d36
                else
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      0x7eba54cf1a98a8bd1a8583619cffd8b55b89b9
                    else
                      0x555652a5af3576b42cf581ba13dd4336fade9b
                  else
                    0x388b96a7f4093569d8da2eabda2e8281795499
            else
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x24c16e75deca99df70d0601b3ea0ca114efa26
                    else
                      0x175822e199e1bf827b248f65ad915e5db293bc
                  else
                    0xe6884ca4998a6122030d49582dafe2ef2bdd2
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x89391ff314f8f4af79c346886183bb62f8f91
                    else
                      0x4de4cd67a0b49a8aca53609cc86c90ae2723c
                  else
                    0x296ceaf5af5baec3720a2af9b6cfd5654bcf9
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0x1405469bf368bc606dcb482e4dca905fc94cf
                    else
                      0x848f34571f09d035694528d354d23216c809
                  else
                    0x28e3cb4128046bfbfc58021adba096d71a05
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x63090ed1ce8af504199c89c2296cb909364
                    else
                      0x13fa20a669c48ae0f38f622004fe3af806
                  else
                    0x0
          else 0
  else 0

theorem seed_ok_24_32 :
    ((List.range (24 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (24 - k')) (valT_24_32 11 k')) = true := by
  decide +kernel

theorem blk0_ok_24_32 :
    checkBlockStep fullLow 24 32 0 (valT_24_32 0) (valT_24_32 1) = true := by
  decide +kernel
theorem blk1_ok_24_32 :
    checkBlockStep fullLow 24 32 1 (valT_24_32 1) (valT_24_32 2) = true := by
  decide +kernel
theorem blk2_ok_24_32 :
    checkBlockStep fullLow 24 32 2 (valT_24_32 2) (valT_24_32 3) = true := by
  decide +kernel
theorem blk3_ok_24_32 :
    checkBlockStep fullLow 24 32 3 (valT_24_32 3) (valT_24_32 4) = true := by
  decide +kernel
theorem blk4_ok_24_32 :
    checkBlockStep fullLow 24 32 4 (valT_24_32 4) (valT_24_32 5) = true := by
  decide +kernel
theorem blk5_ok_24_32 :
    checkBlockStep fullLow 24 32 5 (valT_24_32 5) (valT_24_32 6) = true := by
  decide +kernel
theorem blk6_ok_24_32 :
    checkBlockStep fullLow 24 32 6 (valT_24_32 6) (valT_24_32 7) = true := by
  decide +kernel
theorem blk7_ok_24_32 :
    checkBlockStep fullLow 24 32 7 (valT_24_32 7) (valT_24_32 8) = true := by
  decide +kernel
theorem blk8_ok_24_32 :
    checkBlockStep fullLow 24 32 8 (valT_24_32 8) (valT_24_32 9) = true := by
  decide +kernel
theorem blk9_ok_24_32 :
    checkBlockStep fullLow 24 32 9 (valT_24_32 9) (valT_24_32 10) = true := by
  decide +kernel
theorem blk10_ok_24_32 :
    checkBlockStep fullLow 24 32 10 (valT_24_32 10) (valT_24_32 11) = true := by
  decide +kernel

theorem blk_all_ok_24_32 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 24 32 b (valT_24_32 b) (valT_24_32 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_24_32
  · exact blk1_ok_24_32
  · exact blk2_ok_24_32
  · exact blk3_ok_24_32
  · exact blk4_ok_24_32
  · exact blk5_ok_24_32
  · exact blk6_ok_24_32
  · exact blk7_ok_24_32
  · exact blk8_ok_24_32
  · exact blk9_ok_24_32
  · exact blk10_ok_24_32

theorem root_ok_24_32 :
    ((List.range (24 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_24_32 0 k') (Cell24_32.scalar0_24_32 k') else true) = true := by
  decide +kernel

theorem rad_ok_24_32 :
    checkCellRadii fullLow 24 32 valT_24_32 Cell24_32.rad24_32 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(24, 32)`. -/
theorem cellScalar_ok_24_32 :
    checkCellScalar fullLow 24 32 valT_24_32 Cell24_32.scalar0_24_32 Cell24_32.rad24_32 = true :=
  cellScalar_of_parts seed_ok_24_32 blk_all_ok_24_32 root_ok_24_32 rad_ok_24_32

#print axioms seed_ok_24_32
#print axioms blk0_ok_24_32
#print axioms blk1_ok_24_32
#print axioms blk2_ok_24_32
#print axioms blk3_ok_24_32
#print axioms blk4_ok_24_32
#print axioms blk5_ok_24_32
#print axioms blk6_ok_24_32
#print axioms blk7_ok_24_32
#print axioms blk8_ok_24_32
#print axioms blk9_ok_24_32
#print axioms blk10_ok_24_32
#print axioms blk_all_ok_24_32
#print axioms root_ok_24_32
#print axioms rad_ok_24_32
#print axioms cellScalar_ok_24_32

end Uniform2754.ChainDetailed.Product
