import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell21_32Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `21_32`. -/
def valT_21_32 (b k' : ℕ) : ℕ :=
  if natLeBool (b + 1) 12 then
    if natLeBool 6 b then
      if natLeBool 9 b then
        if natLeBool 10 b then
          if natLeBool 11 b then
            if natLeBool (k' + 1) 22 then
              if natLeBool 11 k' then
                if natLeBool 16 k' then
                  if natLeBool 19 k' then
                    if natLeBool 20 k' then
                      if natLeBool 21 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 17 k' then
                      if natLeBool 18 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                else
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      if natLeBool 15 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 12 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
              else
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
                        0x339bb24ea18d2f7af84a5faa71241a8eb56a3569e6c2c2e504686240ccade
                    else
                      0x13b85243edc905b21d8fbc1fd81d7a22cc46f3bb06e3d854f152888c50764
                  else
                    if natLeBool 1 k' then
                      0xe487280e50def6d62d289b818930c8fc706152c6adcad799e0237bfc72d
                    else
                      0xb9a5f10478f568c5e5bc52eb975e828a3a2a7fec58a89b2374f0d9ed8e
            else 0
          else
            if natLeBool (k' + 1) 22 then
              if natLeBool 11 k' then
                if natLeBool 16 k' then
                  if natLeBool 19 k' then
                    if natLeBool 20 k' then
                      if natLeBool 21 k' then
                        0x2ff972a4077241d4e92e2d4542ee555df63e1f95a651b80feee0ec3882d07d
                      else
                        0x233eaf7ee3c83938a51136b555918e17b06cc93d37d952ffbd102ee5db00ab
                    else
                      0x19bbf20ca2d1e3c9db66ecf2324bdadb782495dd1870034c97f351de0569cf
                  else
                    if natLeBool 17 k' then
                      if natLeBool 18 k' then
                        0x12a9e039ca9575a4c5a5e4c5d60cb9a719dbfd5caa772e41c7313681f0de6f
                      else
                        0xd6f71bb0f43117603341b41e42f1437c9f0a0835bda1d3d53459dd3c27b40
                    else
                      0x997903af5279ecdd0ec97dc4c495b432319ef93d94b459802f1c8042f916c
                else
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      if natLeBool 15 k' then
                        0x6c8f71b6aae4382570be3752b0acb9215f634dd4e68de5b871938fad35fce
                      else
                        0x4bfd99eba92d213eb85f903adf24f4630abf65b09df195860fb11317300ae
                    else
                      0x348ef29b30f69adcc860001ff1b33ea2f3aa2546b2536b18137aa4ab4d3d2
                  else
                    if natLeBool 12 k' then
                      0x23d9931360b8132863b86c56b976fb00062a3149cf382fe6db12a2f29b49b
                    else
                      0x180e6436a7eec666e41680a15f1a8e4c4cd5e7224048aaf8a16dab2a93861
              else
                if natLeBool 5 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      if natLeBool 10 k' then
                        0xfd424397579fa4279da13ea1be4e9dc5a8add265960faa728d1d010bb0a2
                      else
                        0xa2ae03260e9fc85d374c11bbc5b1bd23b6dcd9c3175fb3391ab654dce99e
                    else
                      0x656066ceab0b9dd070bfa18f2291beba6f61c6052dea787e3eaa64412f6d
                  else
                    if natLeBool 6 k' then
                      if natLeBool 7 k' then
                        0x3cb9a844158b05ca9f2426a0c2e01bd0c0165fb0102699a0544f71e7580d
                      else
                        0x22765c56bfd34636d27994f289669d62868f4193134b9fdcfbf8b3ec1a68
                    else
                      0x121401bfd54a4ee164f5fbeb11e28d2acf1505aaf58004c84802c9e1cfa4
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0x85c5569f7a796cb8d1a485c509fb75b43201e20947c613ba75ae70523d8
                      else
                        0x30fb5d8bf993cfb226e890fc4b8d4bbe85846ac23ad98c4718ac8677718
                    else
                      0xa63d51c0e8af0e4e12205ee0909a2c7d45d6c567a7ff44cc4a96069fd2
                  else
                    if natLeBool 1 k' then
                      0x66bf48f0ba5035f2c6b7157b53fb71740138a4784f9bf833143ca8c02
                    else
                      0x3cbd895b2253e673d5e4fda5deccc09c14f8dc9838ee223dece53ee
            else 0
        else
          if natLeBool (k' + 1) 22 then
            if natLeBool 11 k' then
              if natLeBool 16 k' then
                if natLeBool 19 k' then
                  if natLeBool 20 k' then
                    if natLeBool 21 k' then
                      0x214b36881ac09f616ec0c92622b6746e7e9ffb5cb4769c8150a97d3e036f
                    else
                      0x183d3c84567253d154d85fbbbafab6ef65b3a16dd6b6de2d9d68fb0d21be
                  else
                    0x118a39132e07909895d73f5cd9d60fdd30067995697f50399194714fb827
                else
                  if natLeBool 17 k' then
                    if natLeBool 18 k' then
                      0xc9b48135f4ab133d5e6055c3748c6e19212709d2dbf22d6747e8de5c7bb
                    else
                      0x8fe108807ba8d4816d66116bbc8f150aa0ddac4bc9088f6d1bd45b0b46e
                  else
                    0x65c28475853186426b7bf2ba5e6cd804e69f32c4b36b1cddbf650af9296
              else
                if natLeBool 13 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      0x474733f6e8886f953996e637fe4171cb1c8e6ab95ce230ce9eb2011089d
                    else
                      0x3160bacc86c2786fef6bb91775778ffb80a16948e9a843747efdd4022b2
                  else
                    0x21c5a15d03c3608bfcf7b57af66226a602764f025c1320ac2259b4636b6
                else
                  if natLeBool 12 k' then
                    0x16c17c2d19de8551e1d2783e072af4adfab5a168558f3ffbacf7dfb2150
                  else
                    0xf105ee814c08ff652005c879f3c3ce6cf80e6bfcd88d256d72d02920a9
            else
              if natLeBool 5 k' then
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0x9c300430b1255dbf2f5c010948d02517ea68eb6e18791bf19a8807080b
                    else
                      0x6298acf0b48bd6b1affe9744df0778d5dfb74a5eb5b1a706b6987f5b34
                  else
                    0x3c38c28f480e4926a93220c7db5c29ab12479f8ff6314712f622123667
                else
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x233cf4f067c963504ec7cd78c1cf4e225c1bf6be1fbbddc08de0a7b085
                    else
                      0x137360b96c1fa138164e9d584df2732b57ce8cf4ce35c9adcc969846c0
                  else
                    0x9ddd051e1d71ab3f8d250ab6d7cd44937c7c8200ad6ccbb66dbfd9603
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x4601fd7e75c3c1af4189f6a4e95803cdcef284702924eec792dd744a0
                    else
                      0x18419fccb08908c75f0d079c440fad6b6ff4ebc1b514f4d021e50fb7d
                  else
                    0x4c20273fcf647a8c61a6f21b4495428eb5720f0756912722047a54d9
                else
                  if natLeBool 1 k' then
                    0x26b9e51e9f5f680ba9d99c8e2faee448fc422deaf5cec3dc83f4f58
                  else
                    0x1baab7a7cc2202bdb9925a47b04eb321fa987d892933617f437b7
          else 0
      else
        if natLeBool 7 b then
          if natLeBool 8 b then
            if natLeBool (k' + 1) 22 then
              if natLeBool 11 k' then
                if natLeBool 16 k' then
                  if natLeBool 19 k' then
                    if natLeBool 20 k' then
                      if natLeBool 21 k' then
                        0x10a201726c2f76ef6522345182157d043f9ec4abf31210d6f1f63c4d1d
                      else
                        0xc0fb11b93ef2d202a9b8b86ab5c998056cf1275a8b1a53ccfd715b2a4
                    else
                      0x8b123b900e149a5917096a729f9a4f887c4571584e0309f48bc59cc6b
                  else
                    if natLeBool 17 k' then
                      if natLeBool 18 k' then
                        0x6387bb14819af7d2ad5d035f9d8908e172fdcc9e21acf21435eb680ed
                      else
                        0x46aeb83ab437202af0db2e837699843f8a5b5febc4a2fb7a831fed28b
                    else
                      0x31c2bb85154aa7f2842fb754fb99eeae421063e13ba6c747fb2941eeb
                else
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      if natLeBool 15 k' then
                        0x22aff248ba07efdf497f6082ce551ab661ed55912e82664f1cb88f444
                      else
                        0x17e87daacbd25501d6bd7391b556cd874915d92590b34496eba67125c
                    else
                      0x1043cf0e31064906fb8d5a58cda7d312ad6e7ef0d2828f87813cbdf40
                  else
                    if natLeBool 12 k' then
                      0xae5c1000eab52d7ddebdf86ddc7df378bf01b2fb871831c777a75d37
                    else
                      0x72ba1cfd84d21390a5fad103ff9d7a531e707b78aa24e5055d0a7210
              else
                if natLeBool 5 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      if natLeBool 10 k' then
                        0x49dcd44b800619cd5cc4b43ef0706d0645321581198f6e64d26efe9b
                      else
                        0x2e4c3dfcf45680e0694a94045338af955491241c8c12eb79bd489de9
                    else
                      0x1c0ecf78299b7e30efb47fccf24e3b31773fc387c0cf67a6270ec06e
                  else
                    if natLeBool 6 k' then
                      if natLeBool 7 k' then
                        0x10461bef1eaad4df2e3a3f15fe01cc07e6eb45dfdb4be6adee87d5aa
                      else
                        0x8e4525afdd1efd37cc7762050405e6e1b3e42c15c7b6427f3da36be
                    else
                      0x4749eacdd2be1ee1d5d05f0128c025cb180953beee4f6fd23900c4f
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0x1f1f4b39f657b69cdaff991fe4841c3e1d43346a51466a106140d7d
                      else
                        0xa8bf7c63d13ff6444d0e78106782649e30fdf6a6b1e534e270e07c
                    else
                      0x1ff5194a1ed1cb93dbc741cdc232c7afa9e2145cca1dfdfd3d79a8
                  else
                    if natLeBool 1 k' then
                      0x10291570370af4c20a0593603eb2d7eda6793a0a4a856b11a851c
                    else
                      0xba69832c78429209512538a270a1e0f8bb876021e887595414
            else 0
          else
            if natLeBool (k' + 1) 22 then
              if natLeBool 11 k' then
                if natLeBool 16 k' then
                  if natLeBool 19 k' then
                    if natLeBool 20 k' then
                      if natLeBool 21 k' then
                        0x73e7cae3cb0be9d523c6cb6f35d7b07cbe238b30c5ee374ed475f26
                      else
                        0x53e6596841270a0366c20c763a9116e5b118270d251cac530f56e25
                    else
                      0x3c59bf4d28e538582897ece01120f1f3483c83596e654e35bddc253
                  else
                    if natLeBool 17 k' then
                      if natLeBool 18 k' then
                        0x2b1bb7c9a9dca9d08a14ca2efa266d798bef59362fd9ead208217bf
                      else
                        0x1e8d505d0a943878262cb516cb6019f1b3646bdc2d058fce55b7e05
                    else
                      0x15768c4465625d151b5087d9863de736e9b9ee492190b7794cc5ed3
                else
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      if natLeBool 15 k' then
                        0xeed970299d5912b044115ae94378a8b418ba4742f6587a4ed2e13e
                      else
                        0xa43cae94eaf088759851efcee4af715632a5aa6a90d0c993691e23
                    else
                      0x6f7344c9d8d8ba33732859c687dcea9810aa4234612b4123dfabf9
                  else
                    if natLeBool 12 k' then
                      0x4a787a6f77a6bfc17c845bd59e1611b4e47ac44045ca19a4286eec
                    else
                      0x30dbd48a67a81fbf50481c4d0877769bac35238db1801fe3510053
              else
                if natLeBool 5 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      if natLeBool 10 k' then
                        0x1f5b40a4ed9a906e32e38211f053679dab438d2a5769ab460090b1
                      else
                        0x13960d5b2bdc948865f5b2e61dfa2d2cc0abd72527d666a2d432b9
                    else
                      0xbd2d081d7ffb3a345e2d1b601e1000318bee1d4b89de32a6e2c7b
                  else
                    if natLeBool 6 k' then
                      if natLeBool 7 k' then
                        0x6d3b89eba0733ce4407e904a4d772b3a9b0c72dbaf46f0e6dbd02
                      else
                        0x3b5d62523b44eaf3092b207cc61885b9f7c1613360359efc1ff6d
                    else
                      0x1d8bad26fbcb7b1c9804a11af1e560231b2be823a0c22b28c3257
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0xcc71fa38434b45a539c1bc1bb54e18645874884d9b41acc00e1c
                      else
                        0x443eba71c0de0fc46fe01b1b086e51b0a9e444be9854046a22b7
                    else
                      0xc8e8cf4c7311795e95096ac8f16fc1ddd5892eeb720abcbe8a1
                  else
                    if natLeBool 1 k' then
                      0x65961405236766843b3d81bb72141efe54035beddfb4c1f027
                    else
                      0x4bdab22e4363d6377ea33592cf06a2039178e88606294c5f
            else 0
        else
          if natLeBool (k' + 1) 22 then
            if natLeBool 11 k' then
              if natLeBool 16 k' then
                if natLeBool 19 k' then
                  if natLeBool 20 k' then
                    if natLeBool 21 k' then
                      0x2efac55fd82718d447bd66c93c643a7dd49b22680c645a5625f65
                    else
                      0x21f8616d992e23145bb3c9bc4290292722cf208a1c5a882fa9f62
                  else
                    0x1868798cd69f4fbbf2f67c10b3ed4c5b0b96775ffc7800ceae32b
                else
                  if natLeBool 17 k' then
                    if natLeBool 18 k' then
                      0x116a19461a13bc0f54c7b0fa22a64d3b2448c5771ca7268c40581
                    else
                      0xc53c537c6438960fbec5c82add9cfc179d2ad330987f9cd1bfe3
                  else
                    0x8a62e1a78ef195a7acccca1ef18897e7d05b7b0a7ff30204b8fd
              else
                if natLeBool 13 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      0x602010ac26c89e855643e9b041b7a3431a4f88d7e4900b25fa4d
                    else
                      0x4201e20b7972a90128ec2d6af42a8fd3a052522440f1cdbe3e8e
                  else
                    0x2cba7a38fe2f38ecc674e91839d16cd9969aefcacb344490a95e
                else
                  if natLeBool 12 k' then
                    0x1dd7c40fb63b53ee96267bfa2e51828c2f64e90e3f5a640f0f74
                  else
                    0x138c7a0930c1e966d633b99005dc63cbb868f2a1bcfacd0341d2
            else
              if natLeBool 5 k' then
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0xc8680772a6f61377241320849de12fc73332f0ecc02df1f6c77
                    else
                      0x7cf6c2cd66de5db22963a264dbfe66ce10faed12aec6740491c
                  else
                    0x4b4cb179e3577c19dc129c557f786578c48867335e1dc40137f
                else
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x2b6545d5350ab87c56b763181f6d59863994f6340e7f5453dc4
                    else
                      0x1789517d01b1cd3ee74e27edd56118d90ca270cd3e64b0bf863
                  else
                    0xbb0520294f75f406a624f7242dc8ea7ff78cb10d15bbb34dc8
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x50b2e354720d53e75fc742fb812b3f586929e977769e6bbb71
                    else
                      0x1ae0b8b9dd4a7f91cceb92d943957fa62dfbd4058b0a84a9a6
                  else
                    0x4f068353d56c5a936a615e046b61fc323a0a5dc548a1449ae
                else
                  if natLeBool 1 k' then
                    0x27fdd90098866b10a51e48d0aee67860ca51d3b2eb1063b6
                  else
                    0x1dda7ca7d64300c85ec2c4bbff90a040c037d5af03a786
          else 0
    else
      if natLeBool 3 b then
        if natLeBool 4 b then
          if natLeBool 5 b then
            if natLeBool (k' + 1) 22 then
              if natLeBool 11 k' then
                if natLeBool 16 k' then
                  if natLeBool 19 k' then
                    if natLeBool 20 k' then
                      if natLeBool 21 k' then
                        0x12863a97fff7831ca21573dd3cdaba3da6678b707d86f9b245f
                      else
                        0xd6493f02456737fd743f2fe157a92b6c4e7e7df3be7f7b907f
                    else
                      0x99f27890c846a5826f11119cb063ab9462acd1dfb2f4c047ad
                  else
                    if natLeBool 17 k' then
                      if natLeBool 18 k' then
                        0x6dd272fdcdef42599d6bd9c3953ad2f39f63b580f67db23706
                      else
                        0x4dbad759a101d00bfc3c18fd46699041732f710b020e9f888a
                    else
                      0x3687c3857d64776ff8254dfe407765738c26852e671ea6c24f
                else
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      if natLeBool 15 k' then
                        0x25df65eb88d677b4e4501b1b3ecc7bf392e39cfe017df6ea35
                      else
                        0x1a00c668205c6861c7dedfb629df19661fab6087f58239f2c9
                    else
                      0x119e3bc727532de1f56ddf60a3fb16ab17b68c5dd9f4aa78cb
                  else
                    if natLeBool 12 k' then
                      0xbc0d871b4b3eb1b5ecd7fd04c239f2ee7bd2cd2e29c8df8b8
                    else
                      0x7b2b6c8a3753973d3ee5b744db0d0e6dfe4ec18adf6986a42
              else
                if natLeBool 5 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      if natLeBool 10 k' then
                        0x4ee882de4eef3756f6ecc730db3890adee8f6251879dabf34
                      else
                        0x31328bc251b9dc15f23b9bd0ea0b131bb412c12eddabe5817
                    else
                      0x1da43416a99b36eedcbe9074c5cbbd8f6bbac48301a3d7ab9
                  else
                    if natLeBool 6 k' then
                      if natLeBool 7 k' then
                        0x1114a09883a31253cfb2fd612440d816efd6709c3277ec7fd
                      else
                        0x943519ccc6e0b62638725d94aed578187c1b28e10047ce27
                    else
                      0x4998a09b74c8fe1a3a86c8591de2a64d3c83b9044a9c62ce
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0x1fc10b180dce9f0c26b523257c3617ad7d59001e61fd7879
                      else
                        0xa9363262fb4051ab4fc6605633c8f5e30fb956b81a086d2
                    else
                      0x1f18d985417c3e9e118535a946b81de2e6b5c66cbe37453
                  else
                    if natLeBool 1 k' then
                      0xfbcda9a7a57b5e43414cb35d36a97a25233ac2d8a778a
                    else
                      0xbbf6389acb1d3fab01b5ee1bfb70014fed286a6e7b2
            else 0
          else
            if natLeBool (k' + 1) 22 then
              if natLeBool 11 k' then
                if natLeBool 16 k' then
                  if natLeBool 19 k' then
                    if natLeBool 20 k' then
                      if natLeBool 21 k' then
                        0x74a0a8f139dbe93a6d193f439ca9f305c5af6cbea0a5a67b
                      else
                        0x545217b22a9942c3564fa5e6a1825a534ec57c0c15a901f4
                    else
                      0x3c93e7a32cc7ce68f0a6faad1dc128ccebe672b93fbf7dd8
                  else
                    if natLeBool 17 k' then
                      if natLeBool 18 k' then
                        0x2b36fed1f84377b0012ab4fcaccaf51de8bc110003655e9b
                      else
                        0x1e9632e3ce308c998b2764380e61ba857323beca3a1102ad
                    else
                      0x1575325364837a162264a3149bba12762b64fd9dbd8e20c8
                else
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      if natLeBool 15 k' then
                        0xee72e1925b129a4c2a8f8ad82e45efbd0a4a98186acfb5f
                      else
                        0xa3b7c197f301e90a9f525456c076743a838155fe2ee1a21
                    else
                      0x6eed18a7e3ef1855538c87729d52b72879d649b4093d582
                  else
                    if natLeBool 12 k' then
                      0x4a0047999a1c3f6b334233ff51b1346810e336a6034dfe9
                    else
                      0x30781b9e0ba3031a1b625a9856016eb9be448f4defd311f
              else
                if natLeBool 5 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      if natLeBool 10 k' then
                        0x1f0d4b8b5a8789e499b1c65c74ec5df3fb16a12416ffaa6
                      else
                        0x135c417f356503fa055efe7f593c69ffea63ca2f1293273
                    else
                      0xbaa2e08c7d4456bb0580ced44cacb3ebcd15dc042d7505
                  else
                    if natLeBool 6 k' then
                      if natLeBool 7 k' then
                        0x6b8c8b5fb85770f25dc08e70ea3dee2670b8f8b0d3c0f5
                      else
                        0x3a537654c08ebeecd59dfa7b1db2f758a0d3d9d379f069
                    else
                      0x1cf6c9ed6eaef6113151c20089d12562cf2d3d51691c5a
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0xc7f530cc0a875b52fbc7338a1962c21d0493129d9e684
                      else
                        0x429996a6bb24148b2228e457ea03406c5f3b86599c40b
                    else
                      0xc3da7abdbed5b099446e8790acc48b2873e6628d70d6
                  else
                    if natLeBool 1 k' then
                      0x6322b7c8b6ffded85c04dc347bfd1dce7b576495598
                    else
                      0x49f72950f1bffa25be6a53702434fa7657da549f8
            else 0
        else
          if natLeBool (k' + 1) 22 then
            if natLeBool 11 k' then
              if natLeBool 16 k' then
                if natLeBool 19 k' then
                  if natLeBool 20 k' then
                    if natLeBool 21 k' then
                      0x2de7303a819b1a961c292436236404006d86748469a410
                    else
                      0x2130a4f83594608c9701b04cceb3512f8bff9ab7c57110
                  else
                    0x17d8a47f95a552a547b216f6eb59dc4c43107427a0359a
                else
                  if natLeBool 17 k' then
                    if natLeBool 18 k' then
                      0x110343bfae3638ec4b55826cf3b17be43d6387d320d9ff
                    else
                      0xc0ad61c3171f883feb32af5d6c5c8c81a69ae9315926f
                  else
                    0x872eb0435b2420f285b559ac9dcac900e255f0a169f75
              else
                if natLeBool 13 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      0x5de578f31d17c8b325729d072ea2045fd94d2ec5de9b1
                    else
                      0x4079910e972b56d38c655fba880aa7e12b856df582a23
                  else
                    0x2bb05fc0ec4bd60a391e72b355a0819f8266a5fcdf6b0
                else
                  if natLeBool 12 k' then
                    0x1d261d70b1f9bc00e34e5144b8d00de4799650cacf925
                  else
                    0x131816f839d59376f3f4b3af363bf32e9ae7f65473b42
            else
              if natLeBool 5 k' then
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0xc3bf6b36cd03500991d2f42c3558e5c61c6b3af949c4
                    else
                      0x7a100550a1dacf2dff4453cd8c81e2f68d8774d82d27
                  else
                    0x498e2884212050fc113e47944651e832674901e008c8
                else
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x2a64e5d4538ebfb60f79800c9cea11c8368eb90979c5
                    else
                      0x16ff197326f03e778d75ef3bfa7854295f4f26977019
                  else
                    0xb6c57371ac4c2eb20f4ce6c6eb6d68e238693a7db91
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x4ee55bac06279ad1c9ca596422806fa888ecc13d95f
                    else
                      0x1a4c02488a4c8dd5fcc2f233857bd6b643e49755855
                  else
                    0x4d734b6e9dc7682e0d9f176952860d5084654d0371
                else
                  if natLeBool 1 k' then
                    0x274e67f99d59364ce3e953f9ca890e0002369cfbd
                  else
                    0x1d1e0c41506cee69cb1382fdeb198c4c2ae8451
          else 0
      else
        if natLeBool 1 b then
          if natLeBool 2 b then
            if natLeBool (k' + 1) 22 then
              if natLeBool 11 k' then
                if natLeBool 16 k' then
                  if natLeBool 19 k' then
                    if natLeBool 20 k' then
                      if natLeBool 21 k' then
                        0x121faf54595606f8f9804e4cf220093c92f410cecba1
                      else
                        0xd1b266d653fbd7af0cb29e22cd617ec874ac60edbb9
                    else
                      0x96aee136d1f8ec41657cc424fd8baba5494e18a472e
                  else
                    if natLeBool 17 k' then
                      if natLeBool 18 k' then
                        0x6b849995472084379d40ead482c22172454a8245018
                      else
                        0x4c1df3e631d2ddeb1d13587779049d4f08e30b9ad24
                    else
                      0x3569796df01978458c530b546dca0b73b8ef2e4966c
                else
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      if natLeBool 15 k' then
                        0x251b045eae61bc6ea109dc3984690eeda2ab7f9fda3
                      else
                        0x197bb82efd511aae779013323cdd9fac374e4090d3d
                    else
                      0x11455cd0d58dae526eee92beeb99160bc81cc787783
                  else
                    if natLeBool 12 k' then
                      0xb8678e43032d7d606783d47c6131af005ded9cb0f9
                    else
                      0x78d20cdf25e9454a97b67739b9588c02e4f44e40ab
              else
                if natLeBool 5 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      if natLeBool 10 k' then
                        0x4d6e7fd3ff83f26667cbcbb42505a06ea650fd106f
                      else
                        0x304be3b8d90b94648978dbf60fdb0d8bebfba9fe14
                    else
                      0x1d1ca9c72ece75e1a5cf59de0726095de17d401429
                  else
                    if natLeBool 6 k' then
                      if natLeBool 7 k' then
                        0x10c8d2bb7b0b82d02e7da37dbe0c1ec6c4162006fc
                      else
                        0x91bb74063d2a8d8153541ed9a928e50a8b8a970dd
                    else
                      0x486d493d02d99e85fb827d6ea620e5637d2ebe9f8
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0x1f49206b5f1d9c125dad33c595742776e387ecb0b
                      else
                        0xa706da15deedc720357c43acf038cfe4dfb39f4d
                    else
                      0x1ecf8f0481ed6c4e978368fd1076f2272d818b25
                  else
                    if natLeBool 1 k' then
                      0xfaf062bc49a96e0394b5cebab219cb844ff3b7
                    else
                      0xb86b878f3321c91022e279a96c8f798d9540
            else 0
          else
            if natLeBool (k' + 1) 22 then
              if natLeBool 11 k' then
                if natLeBool 16 k' then
                  if natLeBool 19 k' then
                    if natLeBool 20 k' then
                      if natLeBool 21 k' then
                        0x7383da9f5e81a8632954b28df8b670969d8c6cfdf
                      else
                        0x536517318cdab9bf0036f551e83f9134aa2effb07
                    else
                      0x3bd3be6a3afdd1efe6abdc93760a32889c0d9dab1
                  else
                    if natLeBool 17 k' then
                      if natLeBool 18 k' then
                        0x2a9ea635087140cdb41ff9806da46267cd3c5a54f
                      else
                        0x1e1fdabe9b106f2e4a97e130543a6b926292d455e
                    else
                      0x151b06a349b3f8ac550e5d91929c350081498db4f
                else
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      if natLeBool 15 k' then
                        0xea3c653e9d7d3a1cf78896780edef4fd59e4cf62
                      else
                        0xa0a12360b5319ce8bf7b16175490dcf22a124c98
                    else
                      0x6cb557424646a217c810577367c9983ff745829d
                  else
                    if natLeBool 12 k' then
                      0x4871a0d52d5e5d8bb8e62ab6d93e50b81e454274
                    else
                      0x2f672c0518b8ddec2115cd0234f1b5ba4c950a2a
              else
                if natLeBool 5 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      if natLeBool 10 k' then
                        0x1e57d0871d516dc9d07e3981a4c886633e526d65
                      else
                        0x12e7bc590e0030d186997286ad8dcb46f5a22440
                    else
                      0xb628d48f25d0897d38603d780912ca8f833c174
                  else
                    if natLeBool 6 k' then
                      if natLeBool 7 k' then
                        0x68f2cb395f228d95b9c474b704a264d41bd0134
                      else
                        0x38edc1c82a5b817347c011188f2925f533c959f
                    else
                      0x1c4bc25f6fc388a1dceff8122736dc0e2194054
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0xc3bfba5f63bd56bef332fae393c8e91b7d7e35
                      else
                        0x4173d7df34a5dccc43c80c2bcca9ece42603d3
                    else
                      0xc0a4599d58419494411d68da7aee4d9555419
                  else
                    if natLeBool 1 k' then
                      0x3dd6d49cf80afec7f24358a0af0d4877414b
                    else
                      0x0
            else 0
        else
          if natLeBool (k' + 1) 22 then
            if natLeBool 11 k' then
              if natLeBool 16 k' then
                if natLeBool 19 k' then
                  if natLeBool 20 k' then
                    if natLeBool 21 k' then
                      0x2cd8b56d13cb4897c06b74c942e595d4a8278a8
                    else
                      0x2042a2db3287f7a505901a5763f429fef5adac9
                  else
                    0x170e2c7bfcd3e2d0297373223e239127d09bf56
                else
                  if natLeBool 17 k' then
                    if natLeBool 18 k' then
                      0x105b8b1bd03e9be5ff9c827a553166694c56290
                    else
                      0xb82f2421699bde1aab1be643beffe6035b85ff
                  else
                    0x806f1abc8be9609d193c66027f1e26d099f8fd
              else
                if natLeBool 13 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      0x58a134cdc5ad74b52aa8649db4a58429d185ef
                    else
                      0x3c6f4d63eacc22dc5b37708a54eaba8474d03a
                  else
                    0x28a47f1b4f976909d8c4ae834d8e032037b21d
                else
                  if natLeBool 12 k' then
                    0x1ae469f0ec78400114d3399359026f423f4b56
                  else
                    0x1174397bfdaa3cf865be805316ff4cebd02363
            else
              if natLeBool 5 k' then
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0xb113132300fba8b108810fe09b564356847ee
                    else
                      0x6d1810566c6e27065a36dc56764fb87bf654f
                  else
                    0x40ce7868e838ae7120d65fa20d4be06ad9c24
                else
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x24b3ce3e6c0d30ae58b0a3e6e82d086ccb2f4
                    else
                      0x13775bef21c16ecf3e2e0f4acf51c2d4b808b
                  else
                    0x9605c0bcf39e0e4faf096c75ad7ccf6da936
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x3dcd7de66d6a69a82dc55ef9e853651e5871
                    else
                      0x12eda74e4272ab2c60fd5ab4eff449e091f9
                  else
                    0x2d1fad1ed35ac5df326dab04b213c0423d4
                else
                  if natLeBool 1 k' then
                    0x8d72e8e7245274d2f9f3c5bc604d5fe92
                  else
                    0x0
          else 0
  else 0

theorem seed_ok_21_32 :
    ((List.range (21 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (21 - k')) (valT_21_32 11 k')) = true := by
  decide +kernel

private def part0_21_32 := checkRowStep fullLow 32 0 21 (valT_21_32 0) (valT_21_32 1)
private theorem part0_21_32at0 : CellCommon.checkRange 0 2 part0_21_32 = true := by decide +kernel
private theorem part0_21_32at2 : CellCommon.checkRange 2 5 part0_21_32 = true := by decide +kernel
private theorem part0_21_32at5 : CellCommon.checkRange 5 9 part0_21_32 = true := by decide +kernel
private theorem part0_21_32at9 : CellCommon.checkRange 9 15 part0_21_32 = true := by decide +kernel
private theorem part0_21_32at15 : CellCommon.checkRange 15 22 part0_21_32 = true := by decide +kernel
theorem blk0_ok_21_32 :
    checkBlockStep fullLow 21 32 0 (valT_21_32 0) (valT_21_32 1) = true :=
  scalarAllOfRange (p := part0_21_32) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part0_21_32) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part0_21_32at0, part0_21_32at2, part0_21_32at5, part0_21_32at9, part0_21_32at15, trivial⟩)

private def part1_21_32 := checkRowStep fullLow 32 1 21 (valT_21_32 1) (valT_21_32 2)
private theorem part1_21_32at0 : CellCommon.checkRange 0 2 part1_21_32 = true := by decide +kernel
private theorem part1_21_32at2 : CellCommon.checkRange 2 5 part1_21_32 = true := by decide +kernel
private theorem part1_21_32at5 : CellCommon.checkRange 5 9 part1_21_32 = true := by decide +kernel
private theorem part1_21_32at9 : CellCommon.checkRange 9 15 part1_21_32 = true := by decide +kernel
private theorem part1_21_32at15 : CellCommon.checkRange 15 22 part1_21_32 = true := by decide +kernel
theorem blk1_ok_21_32 :
    checkBlockStep fullLow 21 32 1 (valT_21_32 1) (valT_21_32 2) = true :=
  scalarAllOfRange (p := part1_21_32) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part1_21_32) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part1_21_32at0, part1_21_32at2, part1_21_32at5, part1_21_32at9, part1_21_32at15, trivial⟩)

private def part2_21_32 := checkRowStep fullLow 32 2 21 (valT_21_32 2) (valT_21_32 3)
private theorem part2_21_32at0 : CellCommon.checkRange 0 2 part2_21_32 = true := by decide +kernel
private theorem part2_21_32at2 : CellCommon.checkRange 2 5 part2_21_32 = true := by decide +kernel
private theorem part2_21_32at5 : CellCommon.checkRange 5 9 part2_21_32 = true := by decide +kernel
private theorem part2_21_32at9 : CellCommon.checkRange 9 15 part2_21_32 = true := by decide +kernel
private theorem part2_21_32at15 : CellCommon.checkRange 15 22 part2_21_32 = true := by decide +kernel
theorem blk2_ok_21_32 :
    checkBlockStep fullLow 21 32 2 (valT_21_32 2) (valT_21_32 3) = true :=
  scalarAllOfRange (p := part2_21_32) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part2_21_32) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part2_21_32at0, part2_21_32at2, part2_21_32at5, part2_21_32at9, part2_21_32at15, trivial⟩)

private def part3_21_32 := checkRowStep fullLow 32 3 21 (valT_21_32 3) (valT_21_32 4)
private theorem part3_21_32at0 : CellCommon.checkRange 0 2 part3_21_32 = true := by decide +kernel
private theorem part3_21_32at2 : CellCommon.checkRange 2 5 part3_21_32 = true := by decide +kernel
private theorem part3_21_32at5 : CellCommon.checkRange 5 9 part3_21_32 = true := by decide +kernel
private theorem part3_21_32at9 : CellCommon.checkRange 9 15 part3_21_32 = true := by decide +kernel
private theorem part3_21_32at15 : CellCommon.checkRange 15 22 part3_21_32 = true := by decide +kernel
theorem blk3_ok_21_32 :
    checkBlockStep fullLow 21 32 3 (valT_21_32 3) (valT_21_32 4) = true :=
  scalarAllOfRange (p := part3_21_32) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part3_21_32) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part3_21_32at0, part3_21_32at2, part3_21_32at5, part3_21_32at9, part3_21_32at15, trivial⟩)

private def part4_21_32 := checkRowStep fullLow 32 4 21 (valT_21_32 4) (valT_21_32 5)
private theorem part4_21_32at0 : CellCommon.checkRange 0 2 part4_21_32 = true := by decide +kernel
private theorem part4_21_32at2 : CellCommon.checkRange 2 5 part4_21_32 = true := by decide +kernel
private theorem part4_21_32at5 : CellCommon.checkRange 5 9 part4_21_32 = true := by decide +kernel
private theorem part4_21_32at9 : CellCommon.checkRange 9 15 part4_21_32 = true := by decide +kernel
private theorem part4_21_32at15 : CellCommon.checkRange 15 22 part4_21_32 = true := by decide +kernel
theorem blk4_ok_21_32 :
    checkBlockStep fullLow 21 32 4 (valT_21_32 4) (valT_21_32 5) = true :=
  scalarAllOfRange (p := part4_21_32) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part4_21_32) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part4_21_32at0, part4_21_32at2, part4_21_32at5, part4_21_32at9, part4_21_32at15, trivial⟩)

private def part5_21_32 := checkRowStep fullLow 32 5 21 (valT_21_32 5) (valT_21_32 6)
private theorem part5_21_32at0 : CellCommon.checkRange 0 2 part5_21_32 = true := by decide +kernel
private theorem part5_21_32at2 : CellCommon.checkRange 2 5 part5_21_32 = true := by decide +kernel
private theorem part5_21_32at5 : CellCommon.checkRange 5 9 part5_21_32 = true := by decide +kernel
private theorem part5_21_32at9 : CellCommon.checkRange 9 15 part5_21_32 = true := by decide +kernel
private theorem part5_21_32at15 : CellCommon.checkRange 15 22 part5_21_32 = true := by decide +kernel
theorem blk5_ok_21_32 :
    checkBlockStep fullLow 21 32 5 (valT_21_32 5) (valT_21_32 6) = true :=
  scalarAllOfRange (p := part5_21_32) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part5_21_32) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part5_21_32at0, part5_21_32at2, part5_21_32at5, part5_21_32at9, part5_21_32at15, trivial⟩)

private def part6_21_32 := checkRowStep fullLow 32 6 21 (valT_21_32 6) (valT_21_32 7)
private theorem part6_21_32at0 : CellCommon.checkRange 0 2 part6_21_32 = true := by decide +kernel
private theorem part6_21_32at2 : CellCommon.checkRange 2 5 part6_21_32 = true := by decide +kernel
private theorem part6_21_32at5 : CellCommon.checkRange 5 9 part6_21_32 = true := by decide +kernel
private theorem part6_21_32at9 : CellCommon.checkRange 9 15 part6_21_32 = true := by decide +kernel
private theorem part6_21_32at15 : CellCommon.checkRange 15 22 part6_21_32 = true := by decide +kernel
theorem blk6_ok_21_32 :
    checkBlockStep fullLow 21 32 6 (valT_21_32 6) (valT_21_32 7) = true :=
  scalarAllOfRange (p := part6_21_32) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part6_21_32) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part6_21_32at0, part6_21_32at2, part6_21_32at5, part6_21_32at9, part6_21_32at15, trivial⟩)

private def part7_21_32 := checkRowStep fullLow 32 7 21 (valT_21_32 7) (valT_21_32 8)
private theorem part7_21_32at0 : CellCommon.checkRange 0 2 part7_21_32 = true := by decide +kernel
private theorem part7_21_32at2 : CellCommon.checkRange 2 5 part7_21_32 = true := by decide +kernel
private theorem part7_21_32at5 : CellCommon.checkRange 5 9 part7_21_32 = true := by decide +kernel
private theorem part7_21_32at9 : CellCommon.checkRange 9 15 part7_21_32 = true := by decide +kernel
private theorem part7_21_32at15 : CellCommon.checkRange 15 22 part7_21_32 = true := by decide +kernel
theorem blk7_ok_21_32 :
    checkBlockStep fullLow 21 32 7 (valT_21_32 7) (valT_21_32 8) = true :=
  scalarAllOfRange (p := part7_21_32) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part7_21_32) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part7_21_32at0, part7_21_32at2, part7_21_32at5, part7_21_32at9, part7_21_32at15, trivial⟩)

private def part8_21_32 := checkRowStep fullLow 32 8 21 (valT_21_32 8) (valT_21_32 9)
private theorem part8_21_32at0 : CellCommon.checkRange 0 2 part8_21_32 = true := by decide +kernel
private theorem part8_21_32at2 : CellCommon.checkRange 2 5 part8_21_32 = true := by decide +kernel
private theorem part8_21_32at5 : CellCommon.checkRange 5 9 part8_21_32 = true := by decide +kernel
private theorem part8_21_32at9 : CellCommon.checkRange 9 15 part8_21_32 = true := by decide +kernel
private theorem part8_21_32at15 : CellCommon.checkRange 15 22 part8_21_32 = true := by decide +kernel
theorem blk8_ok_21_32 :
    checkBlockStep fullLow 21 32 8 (valT_21_32 8) (valT_21_32 9) = true :=
  scalarAllOfRange (p := part8_21_32) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part8_21_32) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part8_21_32at0, part8_21_32at2, part8_21_32at5, part8_21_32at9, part8_21_32at15, trivial⟩)

private def part9_21_32 := checkRowStep fullLow 32 9 21 (valT_21_32 9) (valT_21_32 10)
private theorem part9_21_32at0 : CellCommon.checkRange 0 2 part9_21_32 = true := by decide +kernel
private theorem part9_21_32at2 : CellCommon.checkRange 2 5 part9_21_32 = true := by decide +kernel
private theorem part9_21_32at5 : CellCommon.checkRange 5 9 part9_21_32 = true := by decide +kernel
private theorem part9_21_32at9 : CellCommon.checkRange 9 15 part9_21_32 = true := by decide +kernel
private theorem part9_21_32at15 : CellCommon.checkRange 15 22 part9_21_32 = true := by decide +kernel
theorem blk9_ok_21_32 :
    checkBlockStep fullLow 21 32 9 (valT_21_32 9) (valT_21_32 10) = true :=
  scalarAllOfRange (p := part9_21_32) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part9_21_32) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part9_21_32at0, part9_21_32at2, part9_21_32at5, part9_21_32at9, part9_21_32at15, trivial⟩)

private def part10_21_32 := checkRowStep fullLow 32 10 21 (valT_21_32 10) (valT_21_32 11)
private theorem part10_21_32at0 : CellCommon.checkRange 0 2 part10_21_32 = true := by decide +kernel
private theorem part10_21_32at2 : CellCommon.checkRange 2 5 part10_21_32 = true := by decide +kernel
private theorem part10_21_32at5 : CellCommon.checkRange 5 9 part10_21_32 = true := by decide +kernel
private theorem part10_21_32at9 : CellCommon.checkRange 9 15 part10_21_32 = true := by decide +kernel
private theorem part10_21_32at15 : CellCommon.checkRange 15 22 part10_21_32 = true := by decide +kernel
theorem blk10_ok_21_32 :
    checkBlockStep fullLow 21 32 10 (valT_21_32 10) (valT_21_32 11) = true :=
  scalarAllOfRange (p := part10_21_32) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part10_21_32) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part10_21_32at0, part10_21_32at2, part10_21_32at5, part10_21_32at9, part10_21_32at15, trivial⟩)

theorem blk_all_ok_21_32 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 21 32 b (valT_21_32 b) (valT_21_32 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_21_32
  · exact blk1_ok_21_32
  · exact blk2_ok_21_32
  · exact blk3_ok_21_32
  · exact blk4_ok_21_32
  · exact blk5_ok_21_32
  · exact blk6_ok_21_32
  · exact blk7_ok_21_32
  · exact blk8_ok_21_32
  · exact blk9_ok_21_32
  · exact blk10_ok_21_32

theorem root_ok_21_32 :
    ((List.range (21 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_21_32 0 k') (Cell21_32.scalar0_21_32 k') else true) = true := by
  decide +kernel

theorem rad_ok_21_32 :
    checkCellRadii fullLow 21 32 valT_21_32 Cell21_32.rad21_32 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(21, 32)`. -/
theorem cellScalar_ok_21_32 :
    checkCellScalar fullLow 21 32 valT_21_32 Cell21_32.scalar0_21_32 Cell21_32.rad21_32 = true :=
  cellScalar_of_parts seed_ok_21_32 blk_all_ok_21_32 root_ok_21_32 rad_ok_21_32

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell21_32.rad21_32` for Product cell `(21, 32)`. -/
theorem fullRadius_21_32 {b : ℕ} (hb : b < 11)
    (s : Fin 21 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 32 b s (111 / 100)
      (fun i => (valT_21_32 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell21_32.rad21_32 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 21 ≤ 28)
    cellScalar_ok_21_32 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(21, 32)` (`k = 1`, `i = 20`). -/
theorem scalarRootBound_21_32 :
    CellCommon.ScalarRootBound (1 : Fin 3)
      (fun j : Fin 21 => nuLawProd (1 : Fin 3) 21 (j.val + 1))
      (fun _ => Reentry.ZProd (1 : Fin 3) 21)
      Cell21_32.L21_32 :=
  scalarRootBound_of_cellScalar (k := (1 : Fin 3)) (Or.inr rfl)
    (by norm_num : 21 ≤ 28) Cell21_32.V21_32 fullLow_template_le
    (cellScalar_ok_21_32 :
      checkCellScalar fullLow 21 (Event.width (1 : Fin 3))
        valT_21_32 Cell21_32.scalar0_21_32 Cell21_32.rad21_32 = true)

end

#print axioms seed_ok_21_32
#print axioms part0_21_32at0
#print axioms part0_21_32at2
#print axioms part0_21_32at5
#print axioms part0_21_32at9
#print axioms part0_21_32at15
#print axioms blk0_ok_21_32
#print axioms part1_21_32at0
#print axioms part1_21_32at2
#print axioms part1_21_32at5
#print axioms part1_21_32at9
#print axioms part1_21_32at15
#print axioms blk1_ok_21_32
#print axioms part2_21_32at0
#print axioms part2_21_32at2
#print axioms part2_21_32at5
#print axioms part2_21_32at9
#print axioms part2_21_32at15
#print axioms blk2_ok_21_32
#print axioms part3_21_32at0
#print axioms part3_21_32at2
#print axioms part3_21_32at5
#print axioms part3_21_32at9
#print axioms part3_21_32at15
#print axioms blk3_ok_21_32
#print axioms part4_21_32at0
#print axioms part4_21_32at2
#print axioms part4_21_32at5
#print axioms part4_21_32at9
#print axioms part4_21_32at15
#print axioms blk4_ok_21_32
#print axioms part5_21_32at0
#print axioms part5_21_32at2
#print axioms part5_21_32at5
#print axioms part5_21_32at9
#print axioms part5_21_32at15
#print axioms blk5_ok_21_32
#print axioms part6_21_32at0
#print axioms part6_21_32at2
#print axioms part6_21_32at5
#print axioms part6_21_32at9
#print axioms part6_21_32at15
#print axioms blk6_ok_21_32
#print axioms part7_21_32at0
#print axioms part7_21_32at2
#print axioms part7_21_32at5
#print axioms part7_21_32at9
#print axioms part7_21_32at15
#print axioms blk7_ok_21_32
#print axioms part8_21_32at0
#print axioms part8_21_32at2
#print axioms part8_21_32at5
#print axioms part8_21_32at9
#print axioms part8_21_32at15
#print axioms blk8_ok_21_32
#print axioms part9_21_32at0
#print axioms part9_21_32at2
#print axioms part9_21_32at5
#print axioms part9_21_32at9
#print axioms part9_21_32at15
#print axioms blk9_ok_21_32
#print axioms part10_21_32at0
#print axioms part10_21_32at2
#print axioms part10_21_32at5
#print axioms part10_21_32at9
#print axioms part10_21_32at15
#print axioms blk10_ok_21_32
#print axioms blk_all_ok_21_32
#print axioms root_ok_21_32
#print axioms rad_ok_21_32
#print axioms cellScalar_ok_21_32
#print axioms fullRadius_21_32
#print axioms scalarRootBound_21_32
end Uniform2754.ChainDetailed.Product
