import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell18_32Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `18_32`. -/
def valT_18_32 (b k' : ℕ) : ℕ :=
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
                        0x131403ac67e9c4e131e637daaa177bb12a50f1bd667e1205
                    else
                      0xd5ccffc70393490b4f03dcc4fa3b687c4771aaecaf9724b
                  else
                    if natLeBool 15 k' then
                      0x943c10f73d6519ff172bd590a466df33696b354d94420be
                    else
                      0x65969df74307271b51c8d61273c95bc5ef532348ddb14d8
                else
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0x44b14018fdb5d424f74d61ce45729a6d6844b7e5638ede4
                      else
                        0x2db9c6b99380c9c14ecc182b4b5c6713423987893a05157
                    else
                      0x1de08ffec7f2a1e602c8dff10592f091a61c8a1de5b61eb
                  else
                    if natLeBool 10 k' then
                      0x1316f28749e259153baa788edb777d6d7d34ed93ca516b2
                    else
                      0xbddbb332db8e16e734ffb356f92856042b5029b96cb972
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x71fea53ba9a36f80aeff8ca55870040c12791dec3a9375
                      else
                        0x416c0b2488d4a1cfa450b17534ec41126ffebd3c842d5f
                    else
                      0x234de01bae32d2226751395adcdabdc29902d0fbbcdca3
                  else
                    if natLeBool 5 k' then
                      0x116bb07dea325db9bba48ee0cc5c8ad9e93e52da3e2de7
                    else
                      0x773530a6f03cfb7d21813732dd59c26fb9a9fcbbd95fc
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x2725db8b468e8848a5ed45f887db03bd908cd811b2ca6
                    else
                      0x6fe985de000753cf7e0f46a2f255da433b1efaedaf39
                  else
                    if natLeBool 1 k' then
                      0x354370eb4cef7ab6a39dfb0d226a6a4ae7b85992b1c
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
                      0x9d57634295feac9482911a3eae2aeb1f40cb547cea02a
                    else
                      0x6f343a6aa7d3d61eb029ff9d4844f93bf22f7f23b97e3
                  else
                    0x4de50ef9feffec35e15df68ea7237598661c534aa3b4c
                else
                  if natLeBool 15 k' then
                    0x3602eb84c08d082c6864ee304979f100a80309fad4e62
                  else
                    0x2504b9111b15be28d388fe8b1b43e70ff2cc4f7f7f8a8
              else
                if natLeBool 11 k' then
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      0x19089aa641302f5d1f3df8648829b49cbf03b8903bf79
                    else
                      0x10aa5ded27eff5774896abb43bbfe0fbb7362185caa3d
                  else
                    0xae3f1b6897ca405b11c94de4d709e3aef6fb5b9daa49
                else
                  if natLeBool 10 k' then
                    0x6f586c7ae3af2012a66ea37312615f56c039ef974426
                  else
                    0x4538a7176991046f9457e980b7abd1af0808eb0d7d82
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x299162b29465159b705660eff80383631ac2526fe101
                    else
                      0x17dc2c0ff6da95f094cb086bb1bba959450a123246e9
                  else
                    0xce0e14fe6e7d12f89bee2d960916d95ec5c673a0495
                else
                  if natLeBool 5 k' then
                    0x65b4313321a969631905bcdcf75306e93c37110872f
                  else
                    0x2b837416deca020697c9f130dda58b81407e8d7c649
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0xe4c8ba393b0337f41e00499f9ea0fe1697ff4e2731
                  else
                    0x28ee51c4a8e1e81109fbce793170ca5320aa5b89e6
                else
                  if natLeBool 1 k' then
                    0x1380fb5d99da517688fe2e52c6d6d7fe55f615cc3
                  else
                    0xced5ad7555068f62cc590e07fbb1b4925d225d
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
                        0x39795665c1e695b30da0607c8bac9e443a68bbe2911
                      else
                        0x28a055ec090c2393599283d142972d018e707f2add1
                    else
                      0x1c761dbd1c371129d6ade4d1d67c06abe7ed2d649de
                  else
                    if natLeBool 15 k' then
                      0x13bcdb7aea8b772a8dca57498b9393c9538ad5c53da
                    else
                      0xd87abcc09ec8e4b1d2e2d37110d172002541deee46
                else
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0x926ad6caad77e091ad283b54c5be2f49a15f98a929
                      else
                        0x617d9132b050e1d3e111a0026c48ffdabdbbf31830
                    else
                      0x3fb80c43843d6f8ca395cdd71254bc790f5a94ca2d
                  else
                    if natLeBool 10 k' then
                      0x28b9a9afcba6dece7fbc1548f98af1f069227f0391
                    else
                      0x1952db9ffdb9915963577e6a9ea567699d066a6458
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0xf35f580d21d503ce910ce5319ce2ea3d8b4c31d14
                      else
                        0x8bbc3a95baeea648f5aeda6eb97ee78573766d9c6
                    else
                      0x4b726a19444353cc0c4cd2a28be761a4e701d2d68
                  else
                    if natLeBool 5 k' then
                      0x254110c9813281e2d03dc5adfdef67ec23c8ad6fd
                    else
                      0xff2aba17b9bc5468da92b5a36d6688a4d1f3aa9c
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x53ec7ce3b92c8e80675d0b19173bbe24dabef938
                    else
                      0xf0a218fc63aa87a27ead6d87635f4c942e2c604
                  else
                    if natLeBool 1 k' then
                      0x72cde862df4bc9395e33b9ab7499f4390677ad
                    else
                      0x4baec45bee9bf8a1c28184ef435b2a291d06
            else 0
          else
            if natLeBool (k' + 1) 19 then
              if natLeBool 9 k' then
                if natLeBool 14 k' then
                  if natLeBool 16 k' then
                    if natLeBool 17 k' then
                      if natLeBool 18 k' then
                        0x152f62f761c5436df49289c45534cd5d2852a4157
                      else
                        0xef395e6a39631ad99c4e68974470799284f98a84
                    else
                      0xa755ce4ca4ee939b1889351280d018aab09aba61
                  else
                    if natLeBool 15 k' then
                      0x73df545c9609783e172b8acf39fff685317ad103
                    else
                      0x4f5085bc171ddf50269325f0edc66997951d892e
                else
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0x35921d322d5e8f79210e913ab16c52cc38eac6f2
                      else
                        0x239f701f8acb39ac3e9ccbfa4f55a7ef1cd433fa
                    else
                      0x17411b5ddeddec51d00281c1b3cea41393622cd2
                  else
                    if natLeBool 10 k' then
                      0xed8a505f514f264806d02f3d73cd18a4a1dbd54
                    else
                      0x93908b48501ab03ff4fa0da7004bc8c32253d11
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x5891569029a788b7fc4d0e9b94f275cbcc2b67a
                      else
                        0x32d3e8fbc9502c0aedc6494d3b2460ff3ca4f46
                    else
                      0x1b711b864a898636babbe56f1080a9a940fc387
                  else
                    if natLeBool 5 k' then
                      0xd8f18a2107eb2f3c982c11a605d735ca9e2acc
                    else
                      0x5d0b83fb83ac4f741c5b54d947bf4d566e60cd
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x1eb9f20d7e0b91220e5bfd4f9f2b3e9803bd9d
                    else
                      0x5857b207d60ae209114d38c3cef4f4b6a8a81
                  else
                    if natLeBool 1 k' then
                      0x1ab283a3a92ec4374d86a6f6f332ffd5ec91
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
                      0x7abcc6a719118562d4cf27982e533371097841
                    else
                      0x564833b8251ce286876d688621cbf2c5c1932d
                  else
                    0x3c18e46173d475d8b77035d2d49c8fa7286028
                else
                  if natLeBool 15 k' then
                    0x296c13cd8744802bd0916f5bcb7c516399c3c6
                  else
                    0x1c35859a78b3589238b5d427f060a6b316b597
              else
                if natLeBool 11 k' then
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      0x12f1ef3a6fe29ceda0b96f7a031ee2b270fab3
                    else
                      0xc847388d556aa7c61262d7662b4234dba2fd3
                  else
                    0x81c90294a5552aa8635d8f1d5b9776e66e8ab
                else
                  if natLeBool 10 k' then
                    0x52278b54122f293c630643babb617aaba31da
                  else
                    0x328546df49052b60688d62b5560a5205379cc
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x1df302ec9b02038725667f729dc1fd645c254
                    else
                      0x10ebe00aa94f88122a13329cbc08be85ecd5c
                  else
                    0x8f32d0a5a669833ddf1bcf9c298a1163c4a1
                else
                  if natLeBool 5 k' then
                    0x44bd24af8ebfc57023b1f0c42513e6898164
                  else
                    0x1c2fd73c524197031aba17508c81b2bb5f29
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x891eed69a1ad89c91632207088f4cfe12b2
                  else
                    0x141980419cc002c4a94b8316b648086def7
                else
                  if natLeBool 1 k' then
                    0x3d1109c4ef1054eb040fb447504c06614
                  else
                    0x0
          else 0
  else 0

theorem seed_ok_18_32 :
    ((List.range (18 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (18 - k')) (valT_18_32 11 k')) = true := by
  decide +kernel

private def part0_18_32 := checkRowStep fullLow 32 0 18 (valT_18_32 0) (valT_18_32 1)
private theorem part0_18_32at0 : CellCommon.checkRange 0 2 part0_18_32 = true := by decide +kernel
private theorem part0_18_32at2 : CellCommon.checkRange 2 5 part0_18_32 = true := by decide +kernel
private theorem part0_18_32at5 : CellCommon.checkRange 5 9 part0_18_32 = true := by decide +kernel
private theorem part0_18_32at9 : CellCommon.checkRange 9 15 part0_18_32 = true := by decide +kernel
private theorem part0_18_32at15 : CellCommon.checkRange 15 19 part0_18_32 = true := by decide +kernel
theorem blk0_ok_18_32 :
    checkBlockStep fullLow 18 32 0 (valT_18_32 0) (valT_18_32 1) = true :=
  scalarAllOfRange (p := part0_18_32) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part0_18_32) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part0_18_32at0, part0_18_32at2, part0_18_32at5, part0_18_32at9, part0_18_32at15, trivial⟩)

private def part1_18_32 := checkRowStep fullLow 32 1 18 (valT_18_32 1) (valT_18_32 2)
private theorem part1_18_32at0 : CellCommon.checkRange 0 2 part1_18_32 = true := by decide +kernel
private theorem part1_18_32at2 : CellCommon.checkRange 2 5 part1_18_32 = true := by decide +kernel
private theorem part1_18_32at5 : CellCommon.checkRange 5 9 part1_18_32 = true := by decide +kernel
private theorem part1_18_32at9 : CellCommon.checkRange 9 15 part1_18_32 = true := by decide +kernel
private theorem part1_18_32at15 : CellCommon.checkRange 15 19 part1_18_32 = true := by decide +kernel
theorem blk1_ok_18_32 :
    checkBlockStep fullLow 18 32 1 (valT_18_32 1) (valT_18_32 2) = true :=
  scalarAllOfRange (p := part1_18_32) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part1_18_32) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part1_18_32at0, part1_18_32at2, part1_18_32at5, part1_18_32at9, part1_18_32at15, trivial⟩)

private def part2_18_32 := checkRowStep fullLow 32 2 18 (valT_18_32 2) (valT_18_32 3)
private theorem part2_18_32at0 : CellCommon.checkRange 0 2 part2_18_32 = true := by decide +kernel
private theorem part2_18_32at2 : CellCommon.checkRange 2 5 part2_18_32 = true := by decide +kernel
private theorem part2_18_32at5 : CellCommon.checkRange 5 9 part2_18_32 = true := by decide +kernel
private theorem part2_18_32at9 : CellCommon.checkRange 9 15 part2_18_32 = true := by decide +kernel
private theorem part2_18_32at15 : CellCommon.checkRange 15 19 part2_18_32 = true := by decide +kernel
theorem blk2_ok_18_32 :
    checkBlockStep fullLow 18 32 2 (valT_18_32 2) (valT_18_32 3) = true :=
  scalarAllOfRange (p := part2_18_32) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part2_18_32) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part2_18_32at0, part2_18_32at2, part2_18_32at5, part2_18_32at9, part2_18_32at15, trivial⟩)

private def part3_18_32 := checkRowStep fullLow 32 3 18 (valT_18_32 3) (valT_18_32 4)
private theorem part3_18_32at0 : CellCommon.checkRange 0 2 part3_18_32 = true := by decide +kernel
private theorem part3_18_32at2 : CellCommon.checkRange 2 5 part3_18_32 = true := by decide +kernel
private theorem part3_18_32at5 : CellCommon.checkRange 5 9 part3_18_32 = true := by decide +kernel
private theorem part3_18_32at9 : CellCommon.checkRange 9 15 part3_18_32 = true := by decide +kernel
private theorem part3_18_32at15 : CellCommon.checkRange 15 19 part3_18_32 = true := by decide +kernel
theorem blk3_ok_18_32 :
    checkBlockStep fullLow 18 32 3 (valT_18_32 3) (valT_18_32 4) = true :=
  scalarAllOfRange (p := part3_18_32) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part3_18_32) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part3_18_32at0, part3_18_32at2, part3_18_32at5, part3_18_32at9, part3_18_32at15, trivial⟩)

private def part4_18_32 := checkRowStep fullLow 32 4 18 (valT_18_32 4) (valT_18_32 5)
private theorem part4_18_32at0 : CellCommon.checkRange 0 2 part4_18_32 = true := by decide +kernel
private theorem part4_18_32at2 : CellCommon.checkRange 2 5 part4_18_32 = true := by decide +kernel
private theorem part4_18_32at5 : CellCommon.checkRange 5 9 part4_18_32 = true := by decide +kernel
private theorem part4_18_32at9 : CellCommon.checkRange 9 15 part4_18_32 = true := by decide +kernel
private theorem part4_18_32at15 : CellCommon.checkRange 15 19 part4_18_32 = true := by decide +kernel
theorem blk4_ok_18_32 :
    checkBlockStep fullLow 18 32 4 (valT_18_32 4) (valT_18_32 5) = true :=
  scalarAllOfRange (p := part4_18_32) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part4_18_32) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part4_18_32at0, part4_18_32at2, part4_18_32at5, part4_18_32at9, part4_18_32at15, trivial⟩)

private def part5_18_32 := checkRowStep fullLow 32 5 18 (valT_18_32 5) (valT_18_32 6)
private theorem part5_18_32at0 : CellCommon.checkRange 0 2 part5_18_32 = true := by decide +kernel
private theorem part5_18_32at2 : CellCommon.checkRange 2 5 part5_18_32 = true := by decide +kernel
private theorem part5_18_32at5 : CellCommon.checkRange 5 9 part5_18_32 = true := by decide +kernel
private theorem part5_18_32at9 : CellCommon.checkRange 9 15 part5_18_32 = true := by decide +kernel
private theorem part5_18_32at15 : CellCommon.checkRange 15 19 part5_18_32 = true := by decide +kernel
theorem blk5_ok_18_32 :
    checkBlockStep fullLow 18 32 5 (valT_18_32 5) (valT_18_32 6) = true :=
  scalarAllOfRange (p := part5_18_32) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part5_18_32) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part5_18_32at0, part5_18_32at2, part5_18_32at5, part5_18_32at9, part5_18_32at15, trivial⟩)

private def part6_18_32 := checkRowStep fullLow 32 6 18 (valT_18_32 6) (valT_18_32 7)
private theorem part6_18_32at0 : CellCommon.checkRange 0 2 part6_18_32 = true := by decide +kernel
private theorem part6_18_32at2 : CellCommon.checkRange 2 5 part6_18_32 = true := by decide +kernel
private theorem part6_18_32at5 : CellCommon.checkRange 5 9 part6_18_32 = true := by decide +kernel
private theorem part6_18_32at9 : CellCommon.checkRange 9 15 part6_18_32 = true := by decide +kernel
private theorem part6_18_32at15 : CellCommon.checkRange 15 19 part6_18_32 = true := by decide +kernel
theorem blk6_ok_18_32 :
    checkBlockStep fullLow 18 32 6 (valT_18_32 6) (valT_18_32 7) = true :=
  scalarAllOfRange (p := part6_18_32) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part6_18_32) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part6_18_32at0, part6_18_32at2, part6_18_32at5, part6_18_32at9, part6_18_32at15, trivial⟩)

private def part7_18_32 := checkRowStep fullLow 32 7 18 (valT_18_32 7) (valT_18_32 8)
private theorem part7_18_32at0 : CellCommon.checkRange 0 2 part7_18_32 = true := by decide +kernel
private theorem part7_18_32at2 : CellCommon.checkRange 2 5 part7_18_32 = true := by decide +kernel
private theorem part7_18_32at5 : CellCommon.checkRange 5 9 part7_18_32 = true := by decide +kernel
private theorem part7_18_32at9 : CellCommon.checkRange 9 15 part7_18_32 = true := by decide +kernel
private theorem part7_18_32at15 : CellCommon.checkRange 15 19 part7_18_32 = true := by decide +kernel
theorem blk7_ok_18_32 :
    checkBlockStep fullLow 18 32 7 (valT_18_32 7) (valT_18_32 8) = true :=
  scalarAllOfRange (p := part7_18_32) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part7_18_32) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part7_18_32at0, part7_18_32at2, part7_18_32at5, part7_18_32at9, part7_18_32at15, trivial⟩)

private def part8_18_32 := checkRowStep fullLow 32 8 18 (valT_18_32 8) (valT_18_32 9)
private theorem part8_18_32at0 : CellCommon.checkRange 0 2 part8_18_32 = true := by decide +kernel
private theorem part8_18_32at2 : CellCommon.checkRange 2 5 part8_18_32 = true := by decide +kernel
private theorem part8_18_32at5 : CellCommon.checkRange 5 9 part8_18_32 = true := by decide +kernel
private theorem part8_18_32at9 : CellCommon.checkRange 9 15 part8_18_32 = true := by decide +kernel
private theorem part8_18_32at15 : CellCommon.checkRange 15 19 part8_18_32 = true := by decide +kernel
theorem blk8_ok_18_32 :
    checkBlockStep fullLow 18 32 8 (valT_18_32 8) (valT_18_32 9) = true :=
  scalarAllOfRange (p := part8_18_32) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part8_18_32) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part8_18_32at0, part8_18_32at2, part8_18_32at5, part8_18_32at9, part8_18_32at15, trivial⟩)

private def part9_18_32 := checkRowStep fullLow 32 9 18 (valT_18_32 9) (valT_18_32 10)
private theorem part9_18_32at0 : CellCommon.checkRange 0 2 part9_18_32 = true := by decide +kernel
private theorem part9_18_32at2 : CellCommon.checkRange 2 5 part9_18_32 = true := by decide +kernel
private theorem part9_18_32at5 : CellCommon.checkRange 5 9 part9_18_32 = true := by decide +kernel
private theorem part9_18_32at9 : CellCommon.checkRange 9 15 part9_18_32 = true := by decide +kernel
private theorem part9_18_32at15 : CellCommon.checkRange 15 19 part9_18_32 = true := by decide +kernel
theorem blk9_ok_18_32 :
    checkBlockStep fullLow 18 32 9 (valT_18_32 9) (valT_18_32 10) = true :=
  scalarAllOfRange (p := part9_18_32) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part9_18_32) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part9_18_32at0, part9_18_32at2, part9_18_32at5, part9_18_32at9, part9_18_32at15, trivial⟩)

private def part10_18_32 := checkRowStep fullLow 32 10 18 (valT_18_32 10) (valT_18_32 11)
private theorem part10_18_32at0 : CellCommon.checkRange 0 2 part10_18_32 = true := by decide +kernel
private theorem part10_18_32at2 : CellCommon.checkRange 2 5 part10_18_32 = true := by decide +kernel
private theorem part10_18_32at5 : CellCommon.checkRange 5 9 part10_18_32 = true := by decide +kernel
private theorem part10_18_32at9 : CellCommon.checkRange 9 15 part10_18_32 = true := by decide +kernel
private theorem part10_18_32at15 : CellCommon.checkRange 15 19 part10_18_32 = true := by decide +kernel
theorem blk10_ok_18_32 :
    checkBlockStep fullLow 18 32 10 (valT_18_32 10) (valT_18_32 11) = true :=
  scalarAllOfRange (p := part10_18_32) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part10_18_32) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part10_18_32at0, part10_18_32at2, part10_18_32at5, part10_18_32at9, part10_18_32at15, trivial⟩)

theorem blk_all_ok_18_32 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 18 32 b (valT_18_32 b) (valT_18_32 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_18_32
  · exact blk1_ok_18_32
  · exact blk2_ok_18_32
  · exact blk3_ok_18_32
  · exact blk4_ok_18_32
  · exact blk5_ok_18_32
  · exact blk6_ok_18_32
  · exact blk7_ok_18_32
  · exact blk8_ok_18_32
  · exact blk9_ok_18_32
  · exact blk10_ok_18_32

theorem root_ok_18_32 :
    ((List.range (18 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_18_32 0 k') (Cell18_32.scalar0_18_32 k') else true) = true := by
  decide +kernel

theorem rad_ok_18_32 :
    checkCellRadii fullLow 18 32 valT_18_32 Cell18_32.rad18_32 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(18, 32)`. -/
theorem cellScalar_ok_18_32 :
    checkCellScalar fullLow 18 32 valT_18_32 Cell18_32.scalar0_18_32 Cell18_32.rad18_32 = true :=
  cellScalar_of_parts seed_ok_18_32 blk_all_ok_18_32 root_ok_18_32 rad_ok_18_32

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell18_32.rad18_32` for Product cell `(18, 32)`. -/
theorem fullRadius_18_32 {b : ℕ} (hb : b < 11)
    (s : Fin 18 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 32 b s (111 / 100)
      (fun i => (valT_18_32 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell18_32.rad18_32 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 18 ≤ 28)
    cellScalar_ok_18_32 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(18, 32)` (`k = 1`, `i = 17`). -/
theorem scalarRootBound_18_32 :
    CellCommon.ScalarRootBound (1 : Fin 3)
      (fun j : Fin 18 => nuLawProd (1 : Fin 3) 18 (j.val + 1))
      (fun _ => Reentry.ZProd (1 : Fin 3) 18)
      Cell18_32.L18_32 :=
  scalarRootBound_of_cellScalar (k := (1 : Fin 3)) (Or.inr rfl)
    (by norm_num : 18 ≤ 28) Cell18_32.V18_32 fullLow_template_le
    (cellScalar_ok_18_32 :
      checkCellScalar fullLow 18 (Event.width (1 : Fin 3))
        valT_18_32 Cell18_32.scalar0_18_32 Cell18_32.rad18_32 = true)

end

#print axioms seed_ok_18_32
#print axioms part0_18_32at0
#print axioms part0_18_32at2
#print axioms part0_18_32at5
#print axioms part0_18_32at9
#print axioms part0_18_32at15
#print axioms blk0_ok_18_32
#print axioms part1_18_32at0
#print axioms part1_18_32at2
#print axioms part1_18_32at5
#print axioms part1_18_32at9
#print axioms part1_18_32at15
#print axioms blk1_ok_18_32
#print axioms part2_18_32at0
#print axioms part2_18_32at2
#print axioms part2_18_32at5
#print axioms part2_18_32at9
#print axioms part2_18_32at15
#print axioms blk2_ok_18_32
#print axioms part3_18_32at0
#print axioms part3_18_32at2
#print axioms part3_18_32at5
#print axioms part3_18_32at9
#print axioms part3_18_32at15
#print axioms blk3_ok_18_32
#print axioms part4_18_32at0
#print axioms part4_18_32at2
#print axioms part4_18_32at5
#print axioms part4_18_32at9
#print axioms part4_18_32at15
#print axioms blk4_ok_18_32
#print axioms part5_18_32at0
#print axioms part5_18_32at2
#print axioms part5_18_32at5
#print axioms part5_18_32at9
#print axioms part5_18_32at15
#print axioms blk5_ok_18_32
#print axioms part6_18_32at0
#print axioms part6_18_32at2
#print axioms part6_18_32at5
#print axioms part6_18_32at9
#print axioms part6_18_32at15
#print axioms blk6_ok_18_32
#print axioms part7_18_32at0
#print axioms part7_18_32at2
#print axioms part7_18_32at5
#print axioms part7_18_32at9
#print axioms part7_18_32at15
#print axioms blk7_ok_18_32
#print axioms part8_18_32at0
#print axioms part8_18_32at2
#print axioms part8_18_32at5
#print axioms part8_18_32at9
#print axioms part8_18_32at15
#print axioms blk8_ok_18_32
#print axioms part9_18_32at0
#print axioms part9_18_32at2
#print axioms part9_18_32at5
#print axioms part9_18_32at9
#print axioms part9_18_32at15
#print axioms blk9_ok_18_32
#print axioms part10_18_32at0
#print axioms part10_18_32at2
#print axioms part10_18_32at5
#print axioms part10_18_32at9
#print axioms part10_18_32at15
#print axioms blk10_ok_18_32
#print axioms blk_all_ok_18_32
#print axioms root_ok_18_32
#print axioms rad_ok_18_32
#print axioms cellScalar_ok_18_32
#print axioms fullRadius_18_32
#print axioms scalarRootBound_18_32
end Uniform2754.ChainDetailed.Product
