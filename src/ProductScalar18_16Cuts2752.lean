import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell18_16Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `18_16`. -/
def valT_18_16 (b k' : ℕ) : ℕ :=
  if natLeBool (b + 1) 12 then
    if natLeBool 6 b then
      if natLeBool 9 b then
        if natLeBool 10 b then
          if natLeBool 11 b then
            if natLeBool (k' + 1) 19 then
              if natLeBool 9 k' then
                if natLeBool 14 k' then
                  if natLeBool 16 k' then
                    if natLeBool 17 k' then
                      if natLeBool 18 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 15 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                else
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 10 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
              else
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
                      0x337f39ce242ac220f7e5e13e3adcd7a421ee5c4d2191e09399949d564fbb8
                    else
                      0x139af86bd76ea6df64b5c7acd814b38506aef1679df60c1845856a82b18ab
                  else
                    if natLeBool 1 k' then
                      0xda6567fc3edfc7c692073719d6498368206699aa0f2d60523425e9414ba
                    else
                      0x8fde69e73ea87a6de2b8c7d1ddb1e6dfdb152b654b7f0d1be12ce4b870
            else 0
          else
            if natLeBool (k' + 1) 19 then
              if natLeBool 9 k' then
                if natLeBool 14 k' then
                  if natLeBool 16 k' then
                    if natLeBool 17 k' then
                      if natLeBool 18 k' then
                        0x125228487698c4e87ac92b8d1c7e2ee20b830c5ee23ee777435b45b949dc63
                      else
                        0xd2e63a2138e8445bdafe35e4728d96cf0bff83ef91d83f3f4ec12494be5c7
                    else
                      0x9679a1c1740794586d411f1f714fbffffd73228927ca059a01b16244187d4
                  else
                    if natLeBool 15 k' then
                      0x6a5d71d169d294f58b7b793d0aeca20b207bc0c13ca8cffaf28e4f97a37eb
                    else
                      0x4a651923326b3234ff7399f823b4bf135a8fd66e02bf327c090ef25731a81
                else
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0x33688fb08c53ff3ff2468a471056dd77a06be8781be48683d4ec87fcdca0d
                      else
                        0x230788b4707c2e77bfd835e502f623f1f56b84d07ae5ade29b4fe4a67b110
                    else
                      0x177a4911ec7a6ce0e7a3ce3d79556a6b57bee188eacdf86a087863b123e87
                  else
                    if natLeBool 10 k' then
                      0xf6d2cfaf52b50b380f67e9d7c6dc7697725ae327c773720f2632e92034a3
                    else
                      0x9e487101e520477ad742bf9a6677d08e2ff4a5d5e1c020ce9a53f2ba39f7
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x62701ec8a8eb6fec15a81faa03ddc0d277761618156dec98220ec1e7ef57
                      else
                        0x3ad11e825fcb68bf307f7c190060b6ab87bbd44fedf7dbb8f209b55fc9d6
                    else
                      0x2145554253b3cb12289b9009c03db782228b3dfd1e9d93e883bc455e7b49
                  else
                    if natLeBool 5 k' then
                      0x11602544a2ad3fb0033e847a72e2b7199c45a0ff165a6651e7daf7145458
                    else
                      0x7fb84c19f10cc02ec7946eb4269d7ba626641c6e4baa2a27238c24de290
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x2e3b312c8b26dbeec54473a24c80b965e142eb6a84b6afa2f6f90dd27e3
                    else
                      0x98ce69716672f1775042cce6c930e09371cd0d575d0a2f5da12eb7714e
                  else
                    if natLeBool 1 k' then
                      0x567b96fa0ba9c53ca5ccbd355b25983538f654cf24ddcd03fef1aec17
                    else
                      0x2f91fa56f3155e7ba7c51f151fbf9e3fd9bb30157e45ca2d5a7caec
            else 0
        else
          if natLeBool (k' + 1) 19 then
            if natLeBool 9 k' then
              if natLeBool 14 k' then
                if natLeBool 16 k' then
                  if natLeBool 17 k' then
                    if natLeBool 18 k' then
                      0xbaa8e83e47d6ecf8aa799c8843e6c6de63b184759ab42735c9bddcc0f06
                    else
                      0x84f3efe1dfda901d08d9b303b23f7ca72521c954e4a8039ae25dc152a48
                  else
                    0x5de285e82dd7d06e1c8339faf8fa19993e27813914c299bb9551c7c8547
                else
                  if natLeBool 15 k' then
                    0x41a699d566050a71625196f5261eef8c222973eb61118c1fa48d864b4ca
                  else
                    0x2d655b470e0cfc307cbd6a54c31d149ea96ad815752dce1dad44116fc16
              else
                if natLeBool 11 k' then
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      0x1efc760b3056b81059db46ad62606ed0af0ab32fb17a26a3f4ac35a2ef4
                    else
                      0x14d51e05b191dfdffb472ef3a18c37f03484336ca2730cc1329fc036c5a
                  else
                    0xdc1be787a33476f1b2bd60595685cb23659ce530aa01ff7abf9d26f339
                else
                  if natLeBool 10 k' then
                    0x8e3d76875fb9f24a4e3e76ce0df57d599c44295293c7417f2bf66498df
                  else
                    0x598226e12fe9176ff9315aa441e40e8512877b0de72420a41ce7ac1724
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x367872d653543e68f89559ddc637d49d46acba3cc3843be37264d205c3
                    else
                      0x1fbbdfddde4a0b02f4654cb7aaea1fa1540b3f32e886aa3e101c7ce6ff
                  else
                    0x116c27399eb369f15fd52bb413d85283ea8255440424060b6c120987e7
                else
                  if natLeBool 5 k' then
                    0x8c6bd1fcae9f5fd65d30d145f2ed9f875df534160883b90e3fe022ed5
                  else
                    0x3dab14a8df55d7976e3cf9312cf79acb4949a4740d15d93f7850b4041
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x150983bd02469d5fc37a415218f5c5029ec47a1b1c31fab110b57e59b
                  else
                    0x400d169290024723e8c669a13f5841516022a693882d2bca9e8ed57c
                else
                  if natLeBool 1 k' then
                    0x1e8285ac002a23f6f9b4102aa2107947137681e4207753cae5d10b3
                  else
                    0x13a1436cdc9b4642bfa4fa6892b5bb0a159b3f1ee96b09ea0c435
          else 0
      else
        if natLeBool 7 b then
          if natLeBool 8 b then
            if natLeBool (k' + 1) 19 then
              if natLeBool 9 k' then
                if natLeBool 14 k' then
                  if natLeBool 16 k' then
                    if natLeBool 17 k' then
                      if natLeBool 18 k' then
                        0x54d6d7d61caf7040bd153e56c5e9b01b8411a6f767909184c918f2703
                      else
                        0x3c26f93904212baf0e1d0ff4e6a1dec8a0fb544335557772130332b6f
                    else
                      0x2a46500bab7c0e9e57045a4e53f773c76da76ede7a4aafca074ec7cba
                  else
                    if natLeBool 15 k' then
                      0x1d6a39493970dd69cf4dc4a00267768ccb0bba62a8201e007fdeb2287
                    else
                      0x143bff7ffbf7ba25724780b714362a9bf39d0071ea0f348c596710127
                else
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0xdbc83dea300bd779e5260745d123d5e49ccb31bad4203935aae74e27
                      else
                        0x92ea40cbdd4f61df8cc7e50f10c66b14621311bdfa4e857f3a02d5a1
                    else
                      0x606cc1e6dab1a1cd67ab1a10f5afb1dc29ef9413c58c135cb3415cd5
                  else
                    if natLeBool 10 k' then
                      0x3de7f3d73101a57dc055ccad135d0d4850b1faaa329e7eccb73706a4
                    else
                      0x26ae87e1ced367f849c3aa21501462b79508fb8e633d6814c30ee429
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x175bc4c1feee6631a7909cb97f33931e6e2b0acd427c0dcced90e86f
                      else
                        0xd7dd77b62ca61c10958c1e89bdc43dd7e85ab9b9a7567e47731f151
                    else
                      0x7559f2ed079008498d06e3a7249c6d80eb25675a8446d099aafbd1e
                  else
                    if natLeBool 5 k' then
                      0x3a6ce7dd9ab4397ccaca3c24a368016822fa46b6b7c1ae057b7ff58
                    else
                      0x194804e02668d4ec8fdec6506fb4bbee41d0fd9f4957faa08cd750c
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x872ca5106afc130841e743cda3ddcc9a914c7bf1e72976dae19ead
                    else
                      0x18e84d05fb0f008db5e2b45ea355a78b854bf921cc2bdaa691ee2d
                  else
                    if natLeBool 1 k' then
                      0xbd2271edf2c654a5ef59d6f3074b54ea3661c9e6526bf754b61a
                    else
                      0x79d3a01e158138044d9c56632134141a9ed24c9e1dc30fd630
            else 0
          else
            if natLeBool (k' + 1) 19 then
              if natLeBool 9 k' then
                if natLeBool 14 k' then
                  if natLeBool 16 k' then
                    if natLeBool 17 k' then
                      if natLeBool 18 k' then
                        0x21f56a2611c8770f0ad9fa15288f80fb8acb7e4be9688b8afeb5baf
                      else
                        0x18080f08a04336cc92f2600f804ad2ff44ae43583b80b74a634d7d9
                    else
                      0x10db017adb9371542b0c962667b85305a3f0533379a3e8e87059fc6
                  else
                    if natLeBool 15 k' then
                      0xbb415255c62af863ade0a3d3fe46fd43972454bfd9da9159a354a0
                    else
                      0x8086374f3889bebabd34126c718b986568d880603d46aa75c84fec
                else
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0x570b0604e85b8d5ce45af4f88a547cd96868e3ac2e875cd90672f4
                      else
                        0x3a09475da0f0b5a15274d1027065693e8e18a912656c50d6d7bea6
                    else
                      0x25fc6c8ee38a86d8a34b2ed8356d96b4b28e5871ddb6285fdfedf4
                  else
                    if natLeBool 10 k' then
                      0x1850728823f708bceff2ba9d630c9ca58b88ab4089aa6950458199
                    else
                      0xf2465e4e10f97ae6889b38da49865050273de8fcfc0c79ec81a92
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x91c0ee9a5f005f46c78a127e2c696836530008d511b30819e6732
                      else
                        0x53d269b925378419b3595112fee38d039efba402a578dd7531658
                    else
                      0x2d54fe961ff485dcf0665159ee7ee375023df5953ebd0539272af
                  else
                    if natLeBool 5 k' then
                      0x166b8493185a532f2157315cbc1872c6cb87d094b13a16bd2fb5f
                    else
                      0x99c7b494209310c3ca8c9bc11a266e650514499074c51710f273
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x329cce5ac087518d6165af11aa2ee5c47c7bfa136a13ea70a8dd
                    else
                      0x90ccf07092fb58bdba8808dc2c4b1e026fb13b3abaf41a4a204
                  else
                    if natLeBool 1 k' then
                      0x44d8b138fdb96f9a12c07f7e855d6939c42a98ce67b2e7a452
                    else
                      0x2de7cb6e06f2a06af31098d323b82531d53887499c04100e
            else 0
        else
          if natLeBool (k' + 1) 19 then
            if natLeBool 9 k' then
              if natLeBool 14 k' then
                if natLeBool 16 k' then
                  if natLeBool 17 k' then
                    if natLeBool 18 k' then
                      0xcb3acabe1627a9dfb5ff9e562ed207c211b42d5fadaad570dc72
                    else
                      0x8fa493861a10b090f50471842383f47af4e030f879d5f4f8fbfd
                  else
                    0x649f056aad1799494ab844d0fe14e62036d598f6fbc5bf246e2e
                else
                  if natLeBool 15 k' then
                    0x45c5a9cde497818691ab3674d6eeb6d541fb1f12ecdca10834b7
                  else
                    0x2fd26babae083d915b17aa807d164983d45f24c4bb769ce9839a
              else
                if natLeBool 11 k' then
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      0x2057146c61724b99e7b265c479837083d59e56b56c47ebb0fc49
                    else
                      0x1587a9450838cc42ee03036ecc5da789232dfb8cdcbf4a336785
                  else
                    0xe11b716752d0a06febc94a51daa94bb7a1826456cf47600122d
                else
                  if natLeBool 10 k' then
                    0x8fd823cb1eaa3260bd1b422d57ab8bcdaa12f385691cf01bbb8
                  else
                    0x596c3270838be972053c5c39bad05fdaeab4520d04750716dbd
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x35b23770c1f30db7a4dd0e19248e4bbdbfd4eeab4fbb202c873
                    else
                      0x1ed1adf40e7460cbdb516b243e3400ad975e05254ff50729b02
                  else
                    0x10a1e153cd176541f8728a0a9ec4816bef5eec0816b602c99e2
                else
                  if natLeBool 5 k' then
                    0x8352531b226b399eaaa68cc16bf4b30d3b3cc00df1457452ad
                  else
                    0x382a4b444e3bd31c07b0b64fde61012b3ed82585ce8dbffa13
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x1271a6f7d0ea9d78dd689e44bd40fcbca788f0f60398ef72a5
                  else
                    0x34b700f253185e04c358bc25adc851a6357c5ace12bc4634b
                else
                  if natLeBool 1 k' then
                    0x1916166d4f811982ce5ff8671f27624b7e8f704dec24fcae
                  else
                    0x10b7c90b28b0c2f29fc9cb40a58141bfcc61b164e9acdc
          else 0
    else
      if natLeBool 3 b then
        if natLeBool 4 b then
          if natLeBool 5 b then
            if natLeBool (k' + 1) 19 then
              if natLeBool 9 k' then
                if natLeBool 14 k' then
                  if natLeBool 16 k' then
                    if natLeBool 17 k' then
                      if natLeBool 18 k' then
                        0x4a203466f836cb8b4badeb118ec2913de57e2b7b31e5947e46
                      else
                        0x3462a9ee4ce457430b2bbd99742e38d16d7d1a7d1d00e36947
                    else
                      0x24b0e7f6024706d5f54200b7e484460b566f9238630c3ad7c2
                  else
                    if natLeBool 15 k' then
                      0x197058bd0b65884d1207ec70bd30474553a1741dd096784a9c
                    else
                      0x116f0469c49a76dacbe7d76e0d824b720030b2487867aadac6
                else
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0xbc9cb9a5f36c2917220b23b01bae412eda8163aed877e9365
                      else
                        0x7d8cddd8b6965564c93a9d520d2eea73808f04cdcd87982ed
                    else
                      0x5208a87d96158bb17c7b8b16e2b4bec81da10ed326ab27947
                  else
                    if natLeBool 10 k' then
                      0x3469f18b2a703af6dad1592f5e4ab5a076be1bac929b86fc3
                    else
                      0x209480b203dfeb0f99396324462c6c9a7c2b6457bc3fd3442
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x138fbc2cfaec82f47dbc60a7d3469781d987568d1394b095f
                      else
                        0xb39e98b5d27b6f95c451def3b19b790d6301b5686dd75f12
                    else
                      0x60ed717fe5ad0498cbdcc28d73adeb8c49339c9923a2dcdc
                  else
                    if natLeBool 5 k' then
                      0x2fd3bf0a3be587a0ce776ac73b0121f8c533db96b4e11117
                    else
                      0x14743cbae64bd59b7bbb5fc04f12b139be24c7fe84904c22
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x6b77db94c34169248ac2a244861b0f82e24dbe0679ff01c
                    else
                      0x1333085fc3e5c065436716738ba7d2e54091edba222c709
                  else
                    if natLeBool 1 k' then
                      0x9231300a7c27b744eb5fa4f7a93c9def05875411d1b0d
                    else
                      0x616c4bc5659508649277bd51dccc8d91f5c3f800525
            else 0
          else
            if natLeBool (k' + 1) 19 then
              if natLeBool 9 k' then
                if natLeBool 14 k' then
                  if natLeBool 16 k' then
                    if natLeBool 17 k' then
                      if natLeBool 18 k' then
                        0x1afee25490e4ed28a66547d5c6937102a6fdcdf8e8e9d809
                      else
                        0x13140a4c8612c4e89ef92aa5b05c2bb395774199907f84ac
                    else
                      0xd5cd96c96e82e9576013141b1b4486fb306cf4c9efafea0
                  else
                    if natLeBool 15 k' then
                      0x943cb0f72101b5cd50be9d8e08a02bd7cbd2b7ef27f1ec8
                    else
                      0x6597333c70daee7163cd6270c9d396c09ba44912ef30e42
                else
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0x44b1c13ebacf3e93f015a632cc5170b736a884646ba552b
                      else
                        0x2dba30a688e50261e43ca1c1d6be4123d9068e3cad1a7b1
                    else
                      0x1de0e3385605a2f18dcbe8746fd21f9f58b9024d6200e22
                  else
                    if natLeBool 10 k' then
                      0x13173175e0a054d643e72230181c562bc0199919fbad07e
                    else
                      0xbdde90bbc863b4af8a21f14b230f9f9ca4e9be9011d5c2
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x7200a7070364297981e7cd123587e53a2e815ed8a40b9b
                      else
                        0x416d634eddbf612c502fae619cadb643e96c86e468dc58
                    else
                      0x234eba573c32f7ffe05daca521eb8d732e0bb47d49e118
                  else
                    if natLeBool 5 k' then
                      0x116c3111b2b1b8bc3713ba05936ff78100e25870c6bc73
                    else
                      0x77396f037b7c56639d9b07df510c51dcdf877be6fd514
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x2727b2a710875e3fb93b07a1540ed625c7391fb7b67ee
                    else
                      0x6ff17514e403aec39f1cef150ff198cb6c460b86030e
                  else
                    if natLeBool 1 k' then
                      0x354860e4f09e1133d2e871f3730e925d046c9d144a0
                    else
                      0x237ba101a7f29d0a624f4c09d0f5038afd21b9fcc
            else 0
        else
          if natLeBool (k' + 1) 19 then
            if natLeBool 9 k' then
              if natLeBool 14 k' then
                if natLeBool 16 k' then
                  if natLeBool 17 k' then
                    if natLeBool 18 k' then
                      0x9d5efe6f30c31592e563685d399137fb8c61319e5434e
                    else
                      0x6f3c20d2583b5a75a2690345a04a6b1f6b711472d2bfa
                  else
                    0x4dec6bf1538b419514493319ba5b319c6bd7fdf4d6aad
                else
                  if natLeBool 15 k' then
                    0x36095832fb3bb9be5baa2696c7f024da0afe8e180cbb6
                  else
                    0x250a125f4d07b874f8757a9a213783bfb0501494084cd
              else
                if natLeBool 11 k' then
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      0x190ce518df178e84b02f932fc17ab66c313ffb7ec45ad
                    else
                      0x10adb3356d0e8952700136ed0b322c19e353e804f2b69
                  else
                    0xae674f8b9d904552ad2cb8f66e3efa34ded6d7ce3b5d
                else
                  if natLeBool 10 k' then
                    0x6f75d71448f0a27188842c346ad40be82025f2a071b9
                  else
                    0x454d81bb26ccd524f21c742c510975ac071328f149d3
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x299fa7b1320a8e71212f22ef0776dc4c2cd372c95d7b
                    else
                      0x17e5889eb49259823b6346c4592bee4f170c14abde87
                  else
                    0xce6b3e49b024f23ce2b9f52d861618d373dba7331e2
                else
                  if natLeBool 5 k' then
                    0x65ea0e77eacd4fd003ab364925faec73e541d0ae427
                  else
                    0x2b9f57c9e6afd0b91f12f05fae9ff65cb7de8a9ec78
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0xe585fd8aa12488abec6515e17b9f2bb537e86b0c8f
                  else
                    0x29202b3eb51822c2cd0cadcc91c86dcc4ddcee00e4
                else
                  if natLeBool 1 k' then
                    0x139fa4de7318b881400f3dbc9cc2607044f16a9a1
                  else
                    0xcee614eaa2d37db53ef7b5e22bccb4575a9387
          else 0
      else
        if natLeBool 1 b then
          if natLeBool 2 b then
            if natLeBool (k' + 1) 19 then
              if natLeBool 9 k' then
                if natLeBool 14 k' then
                  if natLeBool 16 k' then
                    if natLeBool 17 k' then
                      if natLeBool 18 k' then
                        0x39aa257187774f8dff826bc56f5e56fb3bc076ba2c8
                      else
                        0x28c543c778894f8d3294f91c7dfbeff0d01128f9bc0
                    else
                      0x1c91c113dca40517fc7e1199657a0670d5902fd38b7
                  else
                    if natLeBool 15 k' then
                      0x13d14d63876f789497f29bb77f0ec37d37cd9fe8834
                    else
                      0xd969acaa1939692d4c63d11e7141a7ec0720585bda
                else
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0x9316efd2c9b2fb989b17a1ce1dd3651f2c5a1e142f
                      else
                        0x61f7950bf4b818a3b4ab1ac6759655ae5b254d50e1
                    else
                      0x400d009f3fb6bf7dcb3612ea3e9eeede769b3f5c3e
                  else
                    if natLeBool 10 k' then
                      0x28f3925f9ee6eea99839adb47501553f2a6a835323
                    else
                      0x197956ea9d727a0f64dd7834cf6bd6ca49377df355
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0xf4ebd9ee45a445e4e9f7f9b228ae393b8252f5d5c
                      else
                        0x8cb18b6eaca1e28172ec54557aa53503bc5d623d6
                    else
                      0x4c02457146484f709eb4c39bbd64c42fbaefd2859
                  else
                    if natLeBool 5 k' then
                      0x258f3a72e2da60d13df90811e48102b0389eb3435
                    else
                      0x10186016800ed3df9d7cf544f096c2e89b294410d
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x54d6ca11ce429e73257643d30dcbb517edd3327a
                    else
                      0xf4102b1a41a578ed1d787275168169be7e10a00
                  else
                    if natLeBool 1 k' then
                      0x74d4069d6425c49eaf33a8e307736b72920e94
                    else
                      0x4c154b286d02a499ab9bf82831efe3658e8c
            else 0
          else
            if natLeBool (k' + 1) 19 then
              if natLeBool 9 k' then
                if natLeBool 14 k' then
                  if natLeBool 16 k' then
                    if natLeBool 17 k' then
                      if natLeBool 18 k' then
                        0x156b63bc3b868b6bd6c059a3b667f4a30823ff69f
                      else
                        0xf19a4fad20a902e5f6c2c0e50d7171f8afb71dc7
                    else
                      0xa8ce1b4b4ea5945326602741b2542fd2b3af5a43
                  else
                    if natLeBool 15 k' then
                      0x74c01ef95636b59791801dcdda96e6b82479729e
                    else
                      0x4fd0b6f602774971a9e67ae206674a3ec778eb99
                else
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0x35d65a6d7f76cdaa5769c4f4762cd85916f2fced
                      else
                        0x23bfc57c8583b61836cd9aba9df9eb1a859fa4c5
                    else
                      0x174cfd073a5c1e02bb02393666ae5d243b9c8576
                  else
                    if natLeBool 10 k' then
                      0xed9be4f64b6d77af6a8130a73b3f9c048c03bf6
                    else
                      0x9352fed2341a912c88b2a59da8b23f19be54eeb
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x583a3a207fb93e5468f06dc1a44e84e2618d6bc
                      else
                        0x327f92b25a7024b089ea3d42b59ac69d346e936
                    else
                      0x1b2c6c084cbe0463168ac5d7201ec64955c999c
                  else
                    if natLeBool 5 k' then
                      0xd5de616d25f7b81c4c42c7d5b5883d53367930
                    else
                      0x5b1e88f1a09fe6a5326519c3f4315f0add8579
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x1dba564f232ba5074e30ceb2b2d1efb74bd9fb
                    else
                      0x529c969b8f9466a9c22133f912763f41e6c63
                  else
                    if natLeBool 1 k' then
                      0x110b72ed9e6a6e7667a0486ac051074dfce9
                    else
                      0x0
            else 0
        else
          if natLeBool (k' + 1) 19 then
            if natLeBool 9 k' then
              if natLeBool 14 k' then
                if natLeBool 16 k' then
                  if natLeBool 17 k' then
                    if natLeBool 18 k' then
                      0x760938555ed2b720a7372edbaf9a295630bb87
                    else
                      0x52d8174008775eab28c19214f0b703b81a67d9
                  else
                    0x399a1a0f4ad8d55d4f3d94bf5c9c2622b80319
                else
                  if natLeBool 15 k' then
                    0x27a05bf90f6f8db8dfafddf9d1307da65f4ba6
                  else
                    0x1aede038d6ac698ae42803bfc814e29696577c
              else
                if natLeBool 11 k' then
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      0x120b0697edc717f660a6b26be9ae9ea4cef7fc
                    else
                      0xbe3d772a8705cb2c6d7407e6b6ac4e41a99b8
                  else
                    0x7ae93722918945c4a094335705e85a70eaa04
                else
                  if natLeBool 10 k' then
                    0x4d88cf70d6b671c707c2dfb7377b000278761
                  else
                    0x2f7c7c4d841faaa153dc21417d0a6fc54857d
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x1c036d702261c020e34faae33f6e7a1fc77f9
                    else
                      0xfbb697ffde2594305f143642b75b5f7d4731
                  else
                    0x8417c32b4d9e5bc63b6eb7b8ff216a9ba76d
                else
                  if natLeBool 5 k' then
                    0x3eb8b3c34ddec28c5d1c337aa409dac80883
                  else
                    0x194a4fd8788e98aca6bb674ceebdee3016fe
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x77311ce118b2f766385cc62a52497b150cc
                  else
                    0xff75847cb776b35768c8291c38c08c2f2c
                else
                  if natLeBool 1 k' then
                    0x26fcce7564dbdf9605a406c3c742a3989
                  else
                    0x0
          else 0
  else 0

theorem seed_ok_18_16 :
    ((List.range (18 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (18 - k')) (valT_18_16 11 k')) = true := by
  decide +kernel

private def part0_18_16 := checkRowStep fullLow 16 0 18 (valT_18_16 0) (valT_18_16 1)
private theorem part0_18_16at0 : CellCommon.checkRange 0 2 part0_18_16 = true := by decide +kernel
private theorem part0_18_16at2 : CellCommon.checkRange 2 5 part0_18_16 = true := by decide +kernel
private theorem part0_18_16at5 : CellCommon.checkRange 5 9 part0_18_16 = true := by decide +kernel
private theorem part0_18_16at9 : CellCommon.checkRange 9 15 part0_18_16 = true := by decide +kernel
private theorem part0_18_16at15 : CellCommon.checkRange 15 19 part0_18_16 = true := by decide +kernel
theorem blk0_ok_18_16 :
    checkBlockStep fullLow 18 16 0 (valT_18_16 0) (valT_18_16 1) = true :=
  scalarAllOfRange (p := part0_18_16) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part0_18_16) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part0_18_16at0, part0_18_16at2, part0_18_16at5, part0_18_16at9, part0_18_16at15, trivial⟩)

private def part1_18_16 := checkRowStep fullLow 16 1 18 (valT_18_16 1) (valT_18_16 2)
private theorem part1_18_16at0 : CellCommon.checkRange 0 2 part1_18_16 = true := by decide +kernel
private theorem part1_18_16at2 : CellCommon.checkRange 2 5 part1_18_16 = true := by decide +kernel
private theorem part1_18_16at5 : CellCommon.checkRange 5 9 part1_18_16 = true := by decide +kernel
private theorem part1_18_16at9 : CellCommon.checkRange 9 15 part1_18_16 = true := by decide +kernel
private theorem part1_18_16at15 : CellCommon.checkRange 15 19 part1_18_16 = true := by decide +kernel
theorem blk1_ok_18_16 :
    checkBlockStep fullLow 18 16 1 (valT_18_16 1) (valT_18_16 2) = true :=
  scalarAllOfRange (p := part1_18_16) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part1_18_16) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part1_18_16at0, part1_18_16at2, part1_18_16at5, part1_18_16at9, part1_18_16at15, trivial⟩)

private def part2_18_16 := checkRowStep fullLow 16 2 18 (valT_18_16 2) (valT_18_16 3)
private theorem part2_18_16at0 : CellCommon.checkRange 0 2 part2_18_16 = true := by decide +kernel
private theorem part2_18_16at2 : CellCommon.checkRange 2 5 part2_18_16 = true := by decide +kernel
private theorem part2_18_16at5 : CellCommon.checkRange 5 9 part2_18_16 = true := by decide +kernel
private theorem part2_18_16at9 : CellCommon.checkRange 9 15 part2_18_16 = true := by decide +kernel
private theorem part2_18_16at15 : CellCommon.checkRange 15 19 part2_18_16 = true := by decide +kernel
theorem blk2_ok_18_16 :
    checkBlockStep fullLow 18 16 2 (valT_18_16 2) (valT_18_16 3) = true :=
  scalarAllOfRange (p := part2_18_16) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part2_18_16) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part2_18_16at0, part2_18_16at2, part2_18_16at5, part2_18_16at9, part2_18_16at15, trivial⟩)

private def part3_18_16 := checkRowStep fullLow 16 3 18 (valT_18_16 3) (valT_18_16 4)
private theorem part3_18_16at0 : CellCommon.checkRange 0 2 part3_18_16 = true := by decide +kernel
private theorem part3_18_16at2 : CellCommon.checkRange 2 5 part3_18_16 = true := by decide +kernel
private theorem part3_18_16at5 : CellCommon.checkRange 5 9 part3_18_16 = true := by decide +kernel
private theorem part3_18_16at9 : CellCommon.checkRange 9 15 part3_18_16 = true := by decide +kernel
private theorem part3_18_16at15 : CellCommon.checkRange 15 19 part3_18_16 = true := by decide +kernel
theorem blk3_ok_18_16 :
    checkBlockStep fullLow 18 16 3 (valT_18_16 3) (valT_18_16 4) = true :=
  scalarAllOfRange (p := part3_18_16) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part3_18_16) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part3_18_16at0, part3_18_16at2, part3_18_16at5, part3_18_16at9, part3_18_16at15, trivial⟩)

private def part4_18_16 := checkRowStep fullLow 16 4 18 (valT_18_16 4) (valT_18_16 5)
private theorem part4_18_16at0 : CellCommon.checkRange 0 2 part4_18_16 = true := by decide +kernel
private theorem part4_18_16at2 : CellCommon.checkRange 2 5 part4_18_16 = true := by decide +kernel
private theorem part4_18_16at5 : CellCommon.checkRange 5 9 part4_18_16 = true := by decide +kernel
private theorem part4_18_16at9 : CellCommon.checkRange 9 15 part4_18_16 = true := by decide +kernel
private theorem part4_18_16at15 : CellCommon.checkRange 15 19 part4_18_16 = true := by decide +kernel
theorem blk4_ok_18_16 :
    checkBlockStep fullLow 18 16 4 (valT_18_16 4) (valT_18_16 5) = true :=
  scalarAllOfRange (p := part4_18_16) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part4_18_16) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part4_18_16at0, part4_18_16at2, part4_18_16at5, part4_18_16at9, part4_18_16at15, trivial⟩)

private def part5_18_16 := checkRowStep fullLow 16 5 18 (valT_18_16 5) (valT_18_16 6)
private theorem part5_18_16at0 : CellCommon.checkRange 0 2 part5_18_16 = true := by decide +kernel
private theorem part5_18_16at2 : CellCommon.checkRange 2 5 part5_18_16 = true := by decide +kernel
private theorem part5_18_16at5 : CellCommon.checkRange 5 9 part5_18_16 = true := by decide +kernel
private theorem part5_18_16at9 : CellCommon.checkRange 9 15 part5_18_16 = true := by decide +kernel
private theorem part5_18_16at15 : CellCommon.checkRange 15 19 part5_18_16 = true := by decide +kernel
theorem blk5_ok_18_16 :
    checkBlockStep fullLow 18 16 5 (valT_18_16 5) (valT_18_16 6) = true :=
  scalarAllOfRange (p := part5_18_16) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part5_18_16) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part5_18_16at0, part5_18_16at2, part5_18_16at5, part5_18_16at9, part5_18_16at15, trivial⟩)

private def part6_18_16 := checkRowStep fullLow 16 6 18 (valT_18_16 6) (valT_18_16 7)
private theorem part6_18_16at0 : CellCommon.checkRange 0 2 part6_18_16 = true := by decide +kernel
private theorem part6_18_16at2 : CellCommon.checkRange 2 5 part6_18_16 = true := by decide +kernel
private theorem part6_18_16at5 : CellCommon.checkRange 5 9 part6_18_16 = true := by decide +kernel
private theorem part6_18_16at9 : CellCommon.checkRange 9 15 part6_18_16 = true := by decide +kernel
private theorem part6_18_16at15 : CellCommon.checkRange 15 19 part6_18_16 = true := by decide +kernel
theorem blk6_ok_18_16 :
    checkBlockStep fullLow 18 16 6 (valT_18_16 6) (valT_18_16 7) = true :=
  scalarAllOfRange (p := part6_18_16) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part6_18_16) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part6_18_16at0, part6_18_16at2, part6_18_16at5, part6_18_16at9, part6_18_16at15, trivial⟩)

private def part7_18_16 := checkRowStep fullLow 16 7 18 (valT_18_16 7) (valT_18_16 8)
private theorem part7_18_16at0 : CellCommon.checkRange 0 2 part7_18_16 = true := by decide +kernel
private theorem part7_18_16at2 : CellCommon.checkRange 2 5 part7_18_16 = true := by decide +kernel
private theorem part7_18_16at5 : CellCommon.checkRange 5 9 part7_18_16 = true := by decide +kernel
private theorem part7_18_16at9 : CellCommon.checkRange 9 15 part7_18_16 = true := by decide +kernel
private theorem part7_18_16at15 : CellCommon.checkRange 15 19 part7_18_16 = true := by decide +kernel
theorem blk7_ok_18_16 :
    checkBlockStep fullLow 18 16 7 (valT_18_16 7) (valT_18_16 8) = true :=
  scalarAllOfRange (p := part7_18_16) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part7_18_16) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part7_18_16at0, part7_18_16at2, part7_18_16at5, part7_18_16at9, part7_18_16at15, trivial⟩)

private def part8_18_16 := checkRowStep fullLow 16 8 18 (valT_18_16 8) (valT_18_16 9)
private theorem part8_18_16at0 : CellCommon.checkRange 0 2 part8_18_16 = true := by decide +kernel
private theorem part8_18_16at2 : CellCommon.checkRange 2 5 part8_18_16 = true := by decide +kernel
private theorem part8_18_16at5 : CellCommon.checkRange 5 9 part8_18_16 = true := by decide +kernel
private theorem part8_18_16at9 : CellCommon.checkRange 9 15 part8_18_16 = true := by decide +kernel
private theorem part8_18_16at15 : CellCommon.checkRange 15 19 part8_18_16 = true := by decide +kernel
theorem blk8_ok_18_16 :
    checkBlockStep fullLow 18 16 8 (valT_18_16 8) (valT_18_16 9) = true :=
  scalarAllOfRange (p := part8_18_16) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part8_18_16) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part8_18_16at0, part8_18_16at2, part8_18_16at5, part8_18_16at9, part8_18_16at15, trivial⟩)

private def part9_18_16 := checkRowStep fullLow 16 9 18 (valT_18_16 9) (valT_18_16 10)
private theorem part9_18_16at0 : CellCommon.checkRange 0 2 part9_18_16 = true := by decide +kernel
private theorem part9_18_16at2 : CellCommon.checkRange 2 5 part9_18_16 = true := by decide +kernel
private theorem part9_18_16at5 : CellCommon.checkRange 5 9 part9_18_16 = true := by decide +kernel
private theorem part9_18_16at9 : CellCommon.checkRange 9 15 part9_18_16 = true := by decide +kernel
private theorem part9_18_16at15 : CellCommon.checkRange 15 19 part9_18_16 = true := by decide +kernel
theorem blk9_ok_18_16 :
    checkBlockStep fullLow 18 16 9 (valT_18_16 9) (valT_18_16 10) = true :=
  scalarAllOfRange (p := part9_18_16) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part9_18_16) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part9_18_16at0, part9_18_16at2, part9_18_16at5, part9_18_16at9, part9_18_16at15, trivial⟩)

private def part10_18_16 := checkRowStep fullLow 16 10 18 (valT_18_16 10) (valT_18_16 11)
private theorem part10_18_16at0 : CellCommon.checkRange 0 2 part10_18_16 = true := by decide +kernel
private theorem part10_18_16at2 : CellCommon.checkRange 2 5 part10_18_16 = true := by decide +kernel
private theorem part10_18_16at5 : CellCommon.checkRange 5 9 part10_18_16 = true := by decide +kernel
private theorem part10_18_16at9 : CellCommon.checkRange 9 15 part10_18_16 = true := by decide +kernel
private theorem part10_18_16at15 : CellCommon.checkRange 15 19 part10_18_16 = true := by decide +kernel
theorem blk10_ok_18_16 :
    checkBlockStep fullLow 18 16 10 (valT_18_16 10) (valT_18_16 11) = true :=
  scalarAllOfRange (p := part10_18_16) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part10_18_16) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part10_18_16at0, part10_18_16at2, part10_18_16at5, part10_18_16at9, part10_18_16at15, trivial⟩)

theorem blk_all_ok_18_16 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 18 16 b (valT_18_16 b) (valT_18_16 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_18_16
  · exact blk1_ok_18_16
  · exact blk2_ok_18_16
  · exact blk3_ok_18_16
  · exact blk4_ok_18_16
  · exact blk5_ok_18_16
  · exact blk6_ok_18_16
  · exact blk7_ok_18_16
  · exact blk8_ok_18_16
  · exact blk9_ok_18_16
  · exact blk10_ok_18_16

theorem root_ok_18_16 :
    ((List.range (18 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_18_16 0 k') (Cell18_16.scalar0_18_16 k') else true) = true := by
  decide +kernel

theorem rad_ok_18_16 :
    checkCellRadii fullLow 18 16 valT_18_16 Cell18_16.rad18_16 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(18, 16)`. -/
theorem cellScalar_ok_18_16 :
    checkCellScalar fullLow 18 16 valT_18_16 Cell18_16.scalar0_18_16 Cell18_16.rad18_16 = true :=
  cellScalar_of_parts seed_ok_18_16 blk_all_ok_18_16 root_ok_18_16 rad_ok_18_16

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell18_16.rad18_16` for Product cell `(18, 16)`. -/
theorem fullRadius_18_16 {b : ℕ} (hb : b < 11)
    (s : Fin 18 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_18_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell18_16.rad18_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 18 ≤ 28)
    cellScalar_ok_18_16 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(18, 16)` (`k = 0`, `i = 17`). -/
theorem scalarRootBound_18_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 18 => nuLawProd (0 : Fin 3) 18 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 18)
      Cell18_16.L18_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 18 ≤ 28) Cell18_16.V18_16 fullLow_template_le
    (cellScalar_ok_18_16 :
      checkCellScalar fullLow 18 (Event.width (0 : Fin 3))
        valT_18_16 Cell18_16.scalar0_18_16 Cell18_16.rad18_16 = true)

end

#print axioms seed_ok_18_16
#print axioms part0_18_16at0
#print axioms part0_18_16at2
#print axioms part0_18_16at5
#print axioms part0_18_16at9
#print axioms part0_18_16at15
#print axioms blk0_ok_18_16
#print axioms part1_18_16at0
#print axioms part1_18_16at2
#print axioms part1_18_16at5
#print axioms part1_18_16at9
#print axioms part1_18_16at15
#print axioms blk1_ok_18_16
#print axioms part2_18_16at0
#print axioms part2_18_16at2
#print axioms part2_18_16at5
#print axioms part2_18_16at9
#print axioms part2_18_16at15
#print axioms blk2_ok_18_16
#print axioms part3_18_16at0
#print axioms part3_18_16at2
#print axioms part3_18_16at5
#print axioms part3_18_16at9
#print axioms part3_18_16at15
#print axioms blk3_ok_18_16
#print axioms part4_18_16at0
#print axioms part4_18_16at2
#print axioms part4_18_16at5
#print axioms part4_18_16at9
#print axioms part4_18_16at15
#print axioms blk4_ok_18_16
#print axioms part5_18_16at0
#print axioms part5_18_16at2
#print axioms part5_18_16at5
#print axioms part5_18_16at9
#print axioms part5_18_16at15
#print axioms blk5_ok_18_16
#print axioms part6_18_16at0
#print axioms part6_18_16at2
#print axioms part6_18_16at5
#print axioms part6_18_16at9
#print axioms part6_18_16at15
#print axioms blk6_ok_18_16
#print axioms part7_18_16at0
#print axioms part7_18_16at2
#print axioms part7_18_16at5
#print axioms part7_18_16at9
#print axioms part7_18_16at15
#print axioms blk7_ok_18_16
#print axioms part8_18_16at0
#print axioms part8_18_16at2
#print axioms part8_18_16at5
#print axioms part8_18_16at9
#print axioms part8_18_16at15
#print axioms blk8_ok_18_16
#print axioms part9_18_16at0
#print axioms part9_18_16at2
#print axioms part9_18_16at5
#print axioms part9_18_16at9
#print axioms part9_18_16at15
#print axioms blk9_ok_18_16
#print axioms part10_18_16at0
#print axioms part10_18_16at2
#print axioms part10_18_16at5
#print axioms part10_18_16at9
#print axioms part10_18_16at15
#print axioms blk10_ok_18_16
#print axioms blk_all_ok_18_16
#print axioms root_ok_18_16
#print axioms rad_ok_18_16
#print axioms cellScalar_ok_18_16
#print axioms fullRadius_18_16
#print axioms scalarRootBound_18_16
end Uniform2754.ChainDetailed.Product
