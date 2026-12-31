import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell21_16Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `21_16`. -/
def valT_21_16 (b k' : ℕ) : ℕ :=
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
                        0x545233b4c6e5317e98f5e6264acfd46e17cdadab591470e5
                    else
                      0x3c9410640d521ec9387dd778eab672c3c250b678805be371
                  else
                    if natLeBool 17 k' then
                      if natLeBool 18 k' then
                        0x2b372b07ca72bdf7143cdf81f81cc56c2b572dc046efe4d9
                      else
                        0x1e965d3e697b49b540a12b93205c7b27b7e1734a4cebc354
                    else
                      0x15755816a84231db0f6fc1f8e86c62836f6599e14844935d
                else
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      if natLeBool 15 k' then
                        0xee74e27de22b31a0914802269100761b96c2a573c1de562
                      else
                        0xa3b964fbe515a9e7c6517c0f9dffaf78b308a5a4e708d3d
                    else
                      0x6eee64fcaff555c470c3fc67dc5d99abe9b039b29a58565
                  else
                    if natLeBool 12 k' then
                      0x4a01479f1540cac17a6e985644110359a699a48a7198c05
                    else
                      0x3078db95d5c47ca6bb8d0244ac6c758633b69bea40249bc
              else
                if natLeBool 5 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      if natLeBool 10 k' then
                        0x1f0dd7933a4a6737ed33308dcc985e4af2439b0a6384a1c
                      else
                        0x135ca4aa1658dd259132669e9ee7be00bec57d93127545b
                    else
                      0xbaa71f2a21964dc93390262b2d54a91f5fec340c13b840
                  else
                    if natLeBool 6 k' then
                      if natLeBool 7 k' then
                        0x6b8f5641afd05a14c8c4a8cd9e486568e776f7f68429c3
                      else
                        0x3a5535396f41ffb31ecb227998c6f73550b40be1ba6c5e
                    else
                      0x1cf7ce70d3d07c8809ae755bdcd8ba0d8a8ede6e8df029
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0xc7fdb8e65e37ce2504505ab2346e8b873af3bd63e38f9
                      else
                        0x429d47d392527f1dfe069377283183e6696b4c6d9a2a8
                    else
                      0xc3eaa52bd7c1972c94ad8ad0d53444a3fdd0fdf5856f
                  else
                    if natLeBool 1 k' then
                      0x632faa545cdd49c80e29e912e13504eec6b2259ab51
                    else
                      0x49f72af41bf117189915c2d8c27509d189dd1c38b
            else 0
        else
          if natLeBool (k' + 1) 22 then
            if natLeBool 11 k' then
              if natLeBool 16 k' then
                if natLeBool 19 k' then
                  if natLeBool 20 k' then
                    if natLeBool 21 k' then
                      0x2de9b10e04d77d5e863d49bcb8befbe11f2f66744d1dcc
                    else
                      0x21332d56a05fc25ce53dca81d498c4822ddd70234b3c53
                  else
                    0x17dafec71743759e81d662caff3ebb83cecc44d1f9e4bc
                else
                  if natLeBool 17 k' then
                    if natLeBool 18 k' then
                      0x110555abaa3840bfab0e9e438e00c35eb9de6fbb0c64a8
                    else
                      0xc0c968c0eb4b7e651c2a4b251815cd8344c406daba7a5
                  else
                    0x8745b0f8ea750bf19537dd50829aaaa6f2d6da5451823
              else
                if natLeBool 13 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      0x5df7deda977f7aac50f3e92f6ab542c2615ffdb6aa037
                    else
                      0x4087f213cdfa3d9c87111d512298c855e20dc13dcc461
                  else
                    0x2bbb5e8efc307c6d6d9cb6b8dfeb014bdaa5434182ddf
                else
                  if natLeBool 12 k' then
                    0x1d2e57d9755347058f0cdd91a117d2cba482242588ed4
                  else
                    0x131e1c64c924e6d44936cb84a8b01595a9e3081294804
            else
              if natLeBool 5 k' then
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0xc4043c7042766dae609c8cc1e4a86031c84a33ac1ff7
                    else
                      0x7a3fdcd5394d76be39b6d2eb26f2dba0169f0df2dbef
                  else
                    0x49ae6072f6060e4a6828564ca7ae0fa1507c3694e508
                else
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x2a79c3a46a134bb59acdf702f9328088f7fa26c06cb1
                    else
                      0x170bf260f13a2ff789d82dc22424d6d2235f541d3231
                  else
                    0xb73b7118ce0a308d8c57f243da768e6aa4180089dbd
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x4f2228f3122d45db6f1d472716c971cf566996851cf
                    else
                      0x1a65cf787f2f17df13712b4487c584f8fa554558c78
                  else
                    0x4de22198ace5b0eaaea8ac4b315cb5ea7088ed4e87
                else
                  if natLeBool 1 k' then
                    0x27a74f130337d6c9d1373219b8e473abe8dc657db
                  else
                    0x1d2108c28d14361bcad85fb3d47c5046f8b6e53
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
                        0x123137d230d768b9339de6fe82c67d263beb39be34db
                      else
                        0xd2898732955ec1eb8102d9b7a2e34d5d9ea222194b5
                    else
                      0x97528f95a2c4e89dfd957d91fcd68c0b7d7e13b5c6c
                  else
                    if natLeBool 17 k' then
                      if natLeBool 18 k' then
                        0x6c001d0619b2a15c600a5d7d7b79843dcc99ca2916d
                      else
                        0x4c7a567f9f3ac59684db674633d2a14520943a97939
                    else
                      0x35adebf5d4bf206ea36305b05fba0a127b48b32c598
                else
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      if natLeBool 15 k' then
                        0x254d343c87d9d99774c76beecf65a980732a0760302
                      else
                        0x19a018759a6eaf92c2c697b067ab2329586269c3aa6
                    else
                      0x115f638b6e3dc4511b5efdb5a8663aeb80da80bb529
                  else
                    if natLeBool 12 k' then
                      0xb98d1fc744d55827a2f7fd2656d3728f2b0d085e54
                    else
                      0x799d7e794d9ac69c183b88d43040d1f1255b4b8da7
              else
                if natLeBool 5 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      if natLeBool 10 k' then
                        0x4df8a9546e0978c99ccd68e6eb895dc54e14510478
                      else
                        0x30a773f5ed481c617c78e8e2caa800a70bf38ab6a0
                    else
                      0x1d5788c8e92bdb77c90ea5a44323e1d0a082f6b8b8
                  else
                    if natLeBool 6 k' then
                      if natLeBool 7 k' then
                        0x10ed3bc38f3137e4bd5d77e4a99f093bc5a772b144
                      else
                        0x93117c8819b9a70833c1246084031446ba398ab6b
                    else
                      0x4927bfedad76e017723894ba92e09408d7ec0cf4e
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0x1fa3a20d459bff787e6b9a66c9818b6be9da807b2
                      else
                        0xa94027275310f66e0601a37cf7df087e6997edcc
                    else
                      0x1f58bfc2ab9b88e1104e9e574a1613934baf40f8
                  else
                    if natLeBool 1 k' then
                      0x10100f8b269554291e5b5b640bdc869bd960a5e
                    else
                      0xb9be63f29fe52b3da2ddfb7dc7b47f1e43d4
            else 0
          else
            if natLeBool (k' + 1) 22 then
              if natLeBool 11 k' then
                if natLeBool 16 k' then
                  if natLeBool 19 k' then
                    if natLeBool 20 k' then
                      if natLeBool 21 k' then
                        0x7507c7268ea97872c148640c7aec7b3e953bc0498
                      else
                        0x5466bad937d7046a05f3e5303c52e409493254d53
                    else
                      0x3c7c1cac9d13579b54418b3e50e8d30a12125cc3e
                  else
                    if natLeBool 17 k' then
                      if natLeBool 18 k' then
                        0x2b0a8aead1380e2d626740aebb26bb003ac917f67
                      else
                        0x1e635321fe47ccbd9bd9cbf1e17bb414e3aabc2e7
                    else
                      0x1543e77c50143b64e342b0d7997b8fadf07b55689
                else
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      if natLeBool 15 k' then
                        0xebb7f6cf5ba66443f5d4dbb3e1ec73951ffa3ae1
                      else
                        0xa16fec520d194334d56216a6377ecdd363a22559
                    else
                      0x6d1acd074dee372449f2ce8827a976bec0c009d5
                  else
                    if natLeBool 12 k' then
                      0x4899acef1647c702ee7c3a04db5a8b9668e321b4
                    else
                      0x2f6db85e63740c7aa38c415ce3c726e28292bb4b
              else
                if natLeBool 5 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      if natLeBool 10 k' then
                        0x1e4e0ffa229b9535a6f630eb0a73232f16c48254
                      else
                        0x12d7d461f8aa6cc9289c88e2b9fd6a653f581d7d
                    else
                      0xb5218edd7b0a345cdd14f6da4d7f0f40f3772eb
                  else
                    if natLeBool 6 k' then
                      if natLeBool 7 k' then
                        0x680ef8b2da5ee263344e9f55e2ee1959e1d2af4
                      else
                        0x383e3f89f41bd4efb60ec35e8ebe0237bbbbacb
                    else
                      0x1bd1e0c1fdb145603d732995045a480742334ae
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0xbf0f6c2fb74bb093b548a20d31f22ec62aa049
                      else
                        0x3f0b24d84685679311b9d8dbce82e3a9e1718e
                    else
                      0xb2eea5b3fd85f19148f13908b739c8b8ad877
                  else
                    if natLeBool 1 k' then
                      0x26de5d4ef2446bb928d17c950195a5444b77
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
                      0x2b19ae70ae6ecdaa0b46cde08d32833de826c8e
                    else
                      0x1ef6084b5da8608b2c2faed70232a3f872d45dd
                  else
                    0x161805d2972d3dedfae02636bede18b75c5d269
                else
                  if natLeBool 17 k' then
                    if natLeBool 18 k' then
                      0xfa673a78f82ca6fb5fc5196c04ad8699e57520
                    else
                      0xafe999c723293def627e3992b31deb9a1f9faa
                  else
                    0x7a6f14851ec61bffabb22eba208847f0d785d6
              else
                if natLeBool 13 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      0x54506a87ae48f3aaf1adb7851f097f6057dffd
                    else
                      0x395c5bcd9233506fdfcdf0907908df533e40ad
                  else
                    0x267a36d69032cd9fb406c71e1b6aad88b0c5cd
                else
                  if natLeBool 12 k' then
                    0x19631990938a03d72d6a63690670d1304b121a
                  else
                    0x106c822cb9bdb9e9d6d220c8e8517880e50458
            else
              if natLeBool 5 k' then
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0xa600ded17e3760293d7c64eac1a40c76dac06
                    else
                      0x65d3b7253a76a24c1ac0efa35f4ed326fbd0f
                  else
                    0x3c2c4cd74136ade93fe3ee9a29b092b5a71f9
                else
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x21db87ff5ca1190474b4b005598b1174813e3
                    else
                      0x11ce99cacf6879835634e9880ff3c67b25df9
                  else
                    0x87a6048a48250f98dfbd7897f0f8d69ad8f3
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x36e38e76eabd2c83773e7c365b1e7a8b727c
                    else
                      0x1041964a624b7b2cbf24e1276d304d89a7c4
                  else
                    0x23475a6090bf6686f7f4b0634ae25a6aa20
                else
                  if natLeBool 1 k' then
                    0x58e8211e47458c4e49e8f7c4be5082c91
                  else
                    0x0
          else 0
  else 0

theorem seed_ok_21_16 :
    ((List.range (21 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (21 - k')) (valT_21_16 11 k')) = true := by
  decide +kernel

private def part0_21_16 := checkRowStep fullLow 16 0 21 (valT_21_16 0) (valT_21_16 1)
private theorem part0_21_16at0 : CellCommon.checkRange 0 2 part0_21_16 = true := by decide +kernel
private theorem part0_21_16at2 : CellCommon.checkRange 2 5 part0_21_16 = true := by decide +kernel
private theorem part0_21_16at5 : CellCommon.checkRange 5 9 part0_21_16 = true := by decide +kernel
private theorem part0_21_16at9 : CellCommon.checkRange 9 15 part0_21_16 = true := by decide +kernel
private theorem part0_21_16at15 : CellCommon.checkRange 15 22 part0_21_16 = true := by decide +kernel
theorem blk0_ok_21_16 :
    checkBlockStep fullLow 21 16 0 (valT_21_16 0) (valT_21_16 1) = true :=
  scalarAllOfRange (p := part0_21_16) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part0_21_16) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part0_21_16at0, part0_21_16at2, part0_21_16at5, part0_21_16at9, part0_21_16at15, trivial⟩)

private def part1_21_16 := checkRowStep fullLow 16 1 21 (valT_21_16 1) (valT_21_16 2)
private theorem part1_21_16at0 : CellCommon.checkRange 0 2 part1_21_16 = true := by decide +kernel
private theorem part1_21_16at2 : CellCommon.checkRange 2 5 part1_21_16 = true := by decide +kernel
private theorem part1_21_16at5 : CellCommon.checkRange 5 9 part1_21_16 = true := by decide +kernel
private theorem part1_21_16at9 : CellCommon.checkRange 9 15 part1_21_16 = true := by decide +kernel
private theorem part1_21_16at15 : CellCommon.checkRange 15 22 part1_21_16 = true := by decide +kernel
theorem blk1_ok_21_16 :
    checkBlockStep fullLow 21 16 1 (valT_21_16 1) (valT_21_16 2) = true :=
  scalarAllOfRange (p := part1_21_16) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part1_21_16) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part1_21_16at0, part1_21_16at2, part1_21_16at5, part1_21_16at9, part1_21_16at15, trivial⟩)

private def part2_21_16 := checkRowStep fullLow 16 2 21 (valT_21_16 2) (valT_21_16 3)
private theorem part2_21_16at0 : CellCommon.checkRange 0 2 part2_21_16 = true := by decide +kernel
private theorem part2_21_16at2 : CellCommon.checkRange 2 5 part2_21_16 = true := by decide +kernel
private theorem part2_21_16at5 : CellCommon.checkRange 5 9 part2_21_16 = true := by decide +kernel
private theorem part2_21_16at9 : CellCommon.checkRange 9 15 part2_21_16 = true := by decide +kernel
private theorem part2_21_16at15 : CellCommon.checkRange 15 22 part2_21_16 = true := by decide +kernel
theorem blk2_ok_21_16 :
    checkBlockStep fullLow 21 16 2 (valT_21_16 2) (valT_21_16 3) = true :=
  scalarAllOfRange (p := part2_21_16) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part2_21_16) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part2_21_16at0, part2_21_16at2, part2_21_16at5, part2_21_16at9, part2_21_16at15, trivial⟩)

private def part3_21_16 := checkRowStep fullLow 16 3 21 (valT_21_16 3) (valT_21_16 4)
private theorem part3_21_16at0 : CellCommon.checkRange 0 2 part3_21_16 = true := by decide +kernel
private theorem part3_21_16at2 : CellCommon.checkRange 2 5 part3_21_16 = true := by decide +kernel
private theorem part3_21_16at5 : CellCommon.checkRange 5 9 part3_21_16 = true := by decide +kernel
private theorem part3_21_16at9 : CellCommon.checkRange 9 15 part3_21_16 = true := by decide +kernel
private theorem part3_21_16at15 : CellCommon.checkRange 15 22 part3_21_16 = true := by decide +kernel
theorem blk3_ok_21_16 :
    checkBlockStep fullLow 21 16 3 (valT_21_16 3) (valT_21_16 4) = true :=
  scalarAllOfRange (p := part3_21_16) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part3_21_16) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part3_21_16at0, part3_21_16at2, part3_21_16at5, part3_21_16at9, part3_21_16at15, trivial⟩)

private def part4_21_16 := checkRowStep fullLow 16 4 21 (valT_21_16 4) (valT_21_16 5)
private theorem part4_21_16at0 : CellCommon.checkRange 0 2 part4_21_16 = true := by decide +kernel
private theorem part4_21_16at2 : CellCommon.checkRange 2 5 part4_21_16 = true := by decide +kernel
private theorem part4_21_16at5 : CellCommon.checkRange 5 9 part4_21_16 = true := by decide +kernel
private theorem part4_21_16at9 : CellCommon.checkRange 9 15 part4_21_16 = true := by decide +kernel
private theorem part4_21_16at15 : CellCommon.checkRange 15 22 part4_21_16 = true := by decide +kernel
theorem blk4_ok_21_16 :
    checkBlockStep fullLow 21 16 4 (valT_21_16 4) (valT_21_16 5) = true :=
  scalarAllOfRange (p := part4_21_16) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part4_21_16) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part4_21_16at0, part4_21_16at2, part4_21_16at5, part4_21_16at9, part4_21_16at15, trivial⟩)

private def part5_21_16 := checkRowStep fullLow 16 5 21 (valT_21_16 5) (valT_21_16 6)
private theorem part5_21_16at0 : CellCommon.checkRange 0 2 part5_21_16 = true := by decide +kernel
private theorem part5_21_16at2 : CellCommon.checkRange 2 5 part5_21_16 = true := by decide +kernel
private theorem part5_21_16at5 : CellCommon.checkRange 5 9 part5_21_16 = true := by decide +kernel
private theorem part5_21_16at9 : CellCommon.checkRange 9 15 part5_21_16 = true := by decide +kernel
private theorem part5_21_16at15 : CellCommon.checkRange 15 22 part5_21_16 = true := by decide +kernel
theorem blk5_ok_21_16 :
    checkBlockStep fullLow 21 16 5 (valT_21_16 5) (valT_21_16 6) = true :=
  scalarAllOfRange (p := part5_21_16) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part5_21_16) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part5_21_16at0, part5_21_16at2, part5_21_16at5, part5_21_16at9, part5_21_16at15, trivial⟩)

private def part6_21_16 := checkRowStep fullLow 16 6 21 (valT_21_16 6) (valT_21_16 7)
private theorem part6_21_16at0 : CellCommon.checkRange 0 2 part6_21_16 = true := by decide +kernel
private theorem part6_21_16at2 : CellCommon.checkRange 2 5 part6_21_16 = true := by decide +kernel
private theorem part6_21_16at5 : CellCommon.checkRange 5 9 part6_21_16 = true := by decide +kernel
private theorem part6_21_16at9 : CellCommon.checkRange 9 15 part6_21_16 = true := by decide +kernel
private theorem part6_21_16at15 : CellCommon.checkRange 15 22 part6_21_16 = true := by decide +kernel
theorem blk6_ok_21_16 :
    checkBlockStep fullLow 21 16 6 (valT_21_16 6) (valT_21_16 7) = true :=
  scalarAllOfRange (p := part6_21_16) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part6_21_16) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part6_21_16at0, part6_21_16at2, part6_21_16at5, part6_21_16at9, part6_21_16at15, trivial⟩)

private def part7_21_16 := checkRowStep fullLow 16 7 21 (valT_21_16 7) (valT_21_16 8)
private theorem part7_21_16at0 : CellCommon.checkRange 0 2 part7_21_16 = true := by decide +kernel
private theorem part7_21_16at2 : CellCommon.checkRange 2 5 part7_21_16 = true := by decide +kernel
private theorem part7_21_16at5 : CellCommon.checkRange 5 9 part7_21_16 = true := by decide +kernel
private theorem part7_21_16at9 : CellCommon.checkRange 9 15 part7_21_16 = true := by decide +kernel
private theorem part7_21_16at15 : CellCommon.checkRange 15 22 part7_21_16 = true := by decide +kernel
theorem blk7_ok_21_16 :
    checkBlockStep fullLow 21 16 7 (valT_21_16 7) (valT_21_16 8) = true :=
  scalarAllOfRange (p := part7_21_16) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part7_21_16) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part7_21_16at0, part7_21_16at2, part7_21_16at5, part7_21_16at9, part7_21_16at15, trivial⟩)

private def part8_21_16 := checkRowStep fullLow 16 8 21 (valT_21_16 8) (valT_21_16 9)
private theorem part8_21_16at0 : CellCommon.checkRange 0 2 part8_21_16 = true := by decide +kernel
private theorem part8_21_16at2 : CellCommon.checkRange 2 5 part8_21_16 = true := by decide +kernel
private theorem part8_21_16at5 : CellCommon.checkRange 5 9 part8_21_16 = true := by decide +kernel
private theorem part8_21_16at9 : CellCommon.checkRange 9 15 part8_21_16 = true := by decide +kernel
private theorem part8_21_16at15 : CellCommon.checkRange 15 22 part8_21_16 = true := by decide +kernel
theorem blk8_ok_21_16 :
    checkBlockStep fullLow 21 16 8 (valT_21_16 8) (valT_21_16 9) = true :=
  scalarAllOfRange (p := part8_21_16) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part8_21_16) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part8_21_16at0, part8_21_16at2, part8_21_16at5, part8_21_16at9, part8_21_16at15, trivial⟩)

private def part9_21_16 := checkRowStep fullLow 16 9 21 (valT_21_16 9) (valT_21_16 10)
private theorem part9_21_16at0 : CellCommon.checkRange 0 2 part9_21_16 = true := by decide +kernel
private theorem part9_21_16at2 : CellCommon.checkRange 2 5 part9_21_16 = true := by decide +kernel
private theorem part9_21_16at5 : CellCommon.checkRange 5 9 part9_21_16 = true := by decide +kernel
private theorem part9_21_16at9 : CellCommon.checkRange 9 15 part9_21_16 = true := by decide +kernel
private theorem part9_21_16at15 : CellCommon.checkRange 15 22 part9_21_16 = true := by decide +kernel
theorem blk9_ok_21_16 :
    checkBlockStep fullLow 21 16 9 (valT_21_16 9) (valT_21_16 10) = true :=
  scalarAllOfRange (p := part9_21_16) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part9_21_16) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part9_21_16at0, part9_21_16at2, part9_21_16at5, part9_21_16at9, part9_21_16at15, trivial⟩)

private def part10_21_16 := checkRowStep fullLow 16 10 21 (valT_21_16 10) (valT_21_16 11)
private theorem part10_21_16at0 : CellCommon.checkRange 0 2 part10_21_16 = true := by decide +kernel
private theorem part10_21_16at2 : CellCommon.checkRange 2 5 part10_21_16 = true := by decide +kernel
private theorem part10_21_16at5 : CellCommon.checkRange 5 9 part10_21_16 = true := by decide +kernel
private theorem part10_21_16at9 : CellCommon.checkRange 9 15 part10_21_16 = true := by decide +kernel
private theorem part10_21_16at15 : CellCommon.checkRange 15 22 part10_21_16 = true := by decide +kernel
theorem blk10_ok_21_16 :
    checkBlockStep fullLow 21 16 10 (valT_21_16 10) (valT_21_16 11) = true :=
  scalarAllOfRange (p := part10_21_16) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part10_21_16) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part10_21_16at0, part10_21_16at2, part10_21_16at5, part10_21_16at9, part10_21_16at15, trivial⟩)

theorem blk_all_ok_21_16 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 21 16 b (valT_21_16 b) (valT_21_16 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_21_16
  · exact blk1_ok_21_16
  · exact blk2_ok_21_16
  · exact blk3_ok_21_16
  · exact blk4_ok_21_16
  · exact blk5_ok_21_16
  · exact blk6_ok_21_16
  · exact blk7_ok_21_16
  · exact blk8_ok_21_16
  · exact blk9_ok_21_16
  · exact blk10_ok_21_16

theorem root_ok_21_16 :
    ((List.range (21 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_21_16 0 k') (Cell21_16.scalar0_21_16 k') else true) = true := by
  decide +kernel

theorem rad_ok_21_16 :
    checkCellRadii fullLow 21 16 valT_21_16 Cell21_16.rad21_16 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(21, 16)`. -/
theorem cellScalar_ok_21_16 :
    checkCellScalar fullLow 21 16 valT_21_16 Cell21_16.scalar0_21_16 Cell21_16.rad21_16 = true :=
  cellScalar_of_parts seed_ok_21_16 blk_all_ok_21_16 root_ok_21_16 rad_ok_21_16

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell21_16.rad21_16` for Product cell `(21, 16)`. -/
theorem fullRadius_21_16 {b : ℕ} (hb : b < 11)
    (s : Fin 21 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_21_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell21_16.rad21_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 21 ≤ 28)
    cellScalar_ok_21_16 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(21, 16)` (`k = 0`, `i = 20`). -/
theorem scalarRootBound_21_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 21 => nuLawProd (0 : Fin 3) 21 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 21)
      Cell21_16.L21_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 21 ≤ 28) Cell21_16.V21_16 fullLow_template_le
    (cellScalar_ok_21_16 :
      checkCellScalar fullLow 21 (Event.width (0 : Fin 3))
        valT_21_16 Cell21_16.scalar0_21_16 Cell21_16.rad21_16 = true)

end

#print axioms seed_ok_21_16
#print axioms part0_21_16at0
#print axioms part0_21_16at2
#print axioms part0_21_16at5
#print axioms part0_21_16at9
#print axioms part0_21_16at15
#print axioms blk0_ok_21_16
#print axioms part1_21_16at0
#print axioms part1_21_16at2
#print axioms part1_21_16at5
#print axioms part1_21_16at9
#print axioms part1_21_16at15
#print axioms blk1_ok_21_16
#print axioms part2_21_16at0
#print axioms part2_21_16at2
#print axioms part2_21_16at5
#print axioms part2_21_16at9
#print axioms part2_21_16at15
#print axioms blk2_ok_21_16
#print axioms part3_21_16at0
#print axioms part3_21_16at2
#print axioms part3_21_16at5
#print axioms part3_21_16at9
#print axioms part3_21_16at15
#print axioms blk3_ok_21_16
#print axioms part4_21_16at0
#print axioms part4_21_16at2
#print axioms part4_21_16at5
#print axioms part4_21_16at9
#print axioms part4_21_16at15
#print axioms blk4_ok_21_16
#print axioms part5_21_16at0
#print axioms part5_21_16at2
#print axioms part5_21_16at5
#print axioms part5_21_16at9
#print axioms part5_21_16at15
#print axioms blk5_ok_21_16
#print axioms part6_21_16at0
#print axioms part6_21_16at2
#print axioms part6_21_16at5
#print axioms part6_21_16at9
#print axioms part6_21_16at15
#print axioms blk6_ok_21_16
#print axioms part7_21_16at0
#print axioms part7_21_16at2
#print axioms part7_21_16at5
#print axioms part7_21_16at9
#print axioms part7_21_16at15
#print axioms blk7_ok_21_16
#print axioms part8_21_16at0
#print axioms part8_21_16at2
#print axioms part8_21_16at5
#print axioms part8_21_16at9
#print axioms part8_21_16at15
#print axioms blk8_ok_21_16
#print axioms part9_21_16at0
#print axioms part9_21_16at2
#print axioms part9_21_16at5
#print axioms part9_21_16at9
#print axioms part9_21_16at15
#print axioms blk9_ok_21_16
#print axioms part10_21_16at0
#print axioms part10_21_16at2
#print axioms part10_21_16at5
#print axioms part10_21_16at9
#print axioms part10_21_16at15
#print axioms blk10_ok_21_16
#print axioms blk_all_ok_21_16
#print axioms root_ok_21_16
#print axioms rad_ok_21_16
#print axioms cellScalar_ok_21_16
#print axioms fullRadius_21_16
#print axioms scalarRootBound_21_16
end Uniform2754.ChainDetailed.Product
