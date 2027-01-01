import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell17_16Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `17_16`. -/
def valT_17_16 (b k' : ℕ) : ℕ :=
  if natLeBool (b + 1) 12 then
    if natLeBool 6 b then
      if natLeBool 9 b then
        if natLeBool 10 b then
          if natLeBool 11 b then
            if natLeBool (k' + 1) 18 then
              if natLeBool 9 k' then
                if natLeBool 13 k' then
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 14 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                else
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
                      0x3375bc07beb3110d99dc0b1ce7e4f6a2105640f73e75b92bfbb1504315ff4
                    else
                      0x139130d1776ec1c2afee2ffe8539e3cf53206d19b6cebd87355cc304389a3
                  else
                    if natLeBool 1 k' then
                      0xd70970952964d7ffadd8c62ac579023fb8e9a98e2afd3ad02066c8ef92f
                    else
                      0x8128b8a93b83a0aba2fafe7571a1ee52b2bbd84eff9335a23bc28d6f08
            else 0
          else
            if natLeBool (k' + 1) 18 then
              if natLeBool 9 k' then
                if natLeBool 13 k' then
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0xd18ed6a5577f38b4b3f0d045241c3ad9ed7dd9b63b5e0f2846f0ac0fe920d
                      else
                        0x957c804dcf21c08f6f678d9c31ca0623dc1c7eaf7c02b3081de897c2ad81b
                    else
                      0x69a415a6feff7fbb516fb0c7d59b54ccdf23cad7b61dac1a0c39a2a3e9b39
                  else
                    if natLeBool 14 k' then
                      0x49de61a2259afed11c4c9873ed0f78c76bade99603125635712b5c2e95981
                    else
                      0x33077d7e73d7146384eda902f0ac763509260f809647f37b46ba2e705604f
                else
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      0x22c248b3341e30ba9c2814dc451393412b81f4126401e491c0322be4000a7
                    else
                      0x17497623199b2e4433173d978f439ac62057bb764a1c2f4c8b38218bf4889
                  else
                    if natLeBool 10 k' then
                      0xf4b3cb0403b62fa2e91bcfcf78c66e9bf58341dacf1508edeecc5ebb6ff1
                    else
                      0x9cd57ea37df7ccf937eae4d5eb251cc77f97df965b19c70a979fdb4fea4d
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x61783c652f155d12e4b8f2d27e8271f9c87bfbdc124af0bad8b0cabc32d4
                      else
                        0x3a302bfcb9cd887ed39abf1074cf8572ccb5ed92670c6e2156614087291f
                    else
                      0x20e0de2b02170ee82e99d29128ff6f1662603880f0ac548063ea0d2ce97c
                  else
                    if natLeBool 5 k' then
                      0x1124ed8ea62cdff723ad78977eb8f62535a373a5aab33cc9e5888815c21d
                    else
                      0x7dba990cd040e3411fac8393308c569a7e9004402d5f71c8fd3608fa21c
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x2d53c51adf273a36770b6cf365e76515f058e97495a66e9e2d77b7fefcf
                    else
                      0x9468505d9d7a3ad5b8499a0a4832d0a214a673cb56f4c2552c63292343
                  else
                    if natLeBool 1 k' then
                      0x515234e7421d43fe7e8863de60f01b60bccd6a57d6b76a6ae64e1e3bc
                    else
                      0x2b1cdf9f3fdacf154740d3157a388a8f2806ea59816f8d7c34c7699
            else 0
        else
          if natLeBool (k' + 1) 18 then
            if natLeBool 9 k' then
              if natLeBool 13 k' then
                if natLeBool 15 k' then
                  if natLeBool 16 k' then
                    if natLeBool 17 k' then
                      0x816c473b83a6b74a2973af2f0d54a0853abac568f534ff34438d0c3347d
                    else
                      0x5b57930d79352212fec1fe17770ee7aedcc2c722c025d06593c303148f7
                  else
                    0x3fd5b9bb1c07e43532f77658cded035e8e0bad39f820a04f88a9f1c69ad
                else
                  if natLeBool 14 k' then
                    0x2c1ca1fe80392d70b0fbc52e5ae0b1a3042f03743b18fb440b450e581e1
                  else
                    0x1e16a7d2db74d7272f264c3c604cc5b46e80220e869c3951f108e01928b
              else
                if natLeBool 11 k' then
                  if natLeBool 12 k' then
                    0x143698d34c79c09eec8d538a6c990bfb2be3e31544c76a4c7c96fb224da
                  else
                    0xd561d5710fb16804129b4d4bcc2ceef8b76c167d61600378ea269dcdef
                else
                  if natLeBool 10 k' then
                    0x89c252eefd7b629768da6a3743b2d8ab27437ccaa2e55dfb95da1c7b08
                  else
                    0x5697ad316aceca1a4b76e2e433d707ef610c543d8fb4fa321ff2b4fe41
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x34a0ca73f8a7454fa34cd63f7e98a10761725acabd2593e654072cfb40
                    else
                      0x1e9d0a18f453f2ff7589c315852718fe38787d5be92f87eb0a0e41f91b
                  else
                    0x10c687f5fac3d5595bbf546053fa72761962386843ad7eaa80ecbe56d7
                else
                  if natLeBool 5 k' then
                    0x86dff7d008d33d0aee07667b16bc51f8ce36682c366357247a224acd1
                  else
                    0x3b0731ebc19f39441f2b38cd1813e4cf50084b387b980dcd5bbf502d7
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x14066d4c8775c47ccac23699579bb47379abf17777587c6c89819f021
                  else
                    0x3c4ee599947bf37d08162596ea9cd9f755665f386f5239fce578baab
                else
                  if natLeBool 1 k' then
                    0x1c18b51ae2b94f3af1b55587b8fb1a3745ce63e2c33143389bfb13f
                  else
                    0x112c5b5fbbeeaa34b719963e4f512d9440429beed30add0fef43a
          else 0
      else
        if natLeBool 7 b then
          if natLeBool 8 b then
            if natLeBool (k' + 1) 18 then
              if natLeBool 9 k' then
                if natLeBool 13 k' then
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0x38e5e61b196cc7f6380b84fa9478b554e176a535178528e2acfda5e81
                      else
                        0x27f6a788be8c338727c0320b6e97f3dc2379add21d1a1d61938be7ae0
                    else
                      0x1bc9f64ff8278e43edcf8439a19c134c4bff46231a8cafbbbfa69f030
                  else
                    if natLeBool 14 k' then
                      0x131a47028f460376fc142ced0ec170a922bb704f38b20e21a04c8c934
                    else
                      0xcf55d65aab742dacb2ce782749a1a690c3d833b279b11e2896137d37
                else
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      0x8a7ba2bcd3408ef8abe22b508059f0056870c31e7d97e5b5c32a83bd
                    else
                      0x5acf6fd5a32aead1d1cadc1854b16950f599ffd125f7006823593606
                  else
                    if natLeBool 10 k' then
                      0x3a3e98f161c008ede826e1578264064f7125afe61d884c97f15c8ac5
                    else
                      0x245aa3506c7036e0351000f484d96170992557ff60ea7f7f5b9ee9a1
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x15ecedb51387e99237ab51286720267b2a549edaaec6b54fc26e3d54
                      else
                        0xca53fbfe77ff172e1872df18ab947fb7a957dcb2547e2644a2cb5e3
                    else
                      0x6dccae226d649d3a6e3074f6ca9ec39bd8d26a411e5b9b0e0c2d648
                  else
                    if natLeBool 5 k' then
                      0x368b510841e03dee3dfd8d4622aa99714de6941e4beb0dbe6142092
                    else
                      0x17879f27f4aef02ac492f00d31f9bf8d84cfc71840c0b12b97164ce
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x7d3443382d55a8a73a8114763437975125e6b915749588f933b3b3
                    else
                      0x16da6572e46afaea8e58a15b6ba9fd5ad9b001815777288ebb3bec
                  else
                    if natLeBool 1 k' then
                      0xa9d6cff31f29eda31d62aac7ff56da4b6412d41fdc70de0f3698
                    else
                      0x67abb53312d1ad84d3b719d5af53bc57a4286b81cc89b16053
            else 0
          else
            if natLeBool (k' + 1) 18 then
              if natLeBool 9 k' then
                if natLeBool 13 k' then
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0x1620064e2b7a6cf610185c7a101c2cfa5033afc8aa7b0904ab59e1b
                      else
                        0xf828b1a3b80078c450e775ad24eb7bc593ac108cde59243065a712
                    else
                      0xac34e4029ba3357ec6b3de95575e1d549cfbde417d618900e3cb02
                  else
                    if natLeBool 14 k' then
                      0x761f2643bed43f5b3632454b5406c0802bb908fdcbad789d2461ef
                    else
                      0x4ff19c5aeedc25a09c6851acab414ee8f7cdfe50bbaf12ba1b2b41
                else
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      0x35437474fde9781c68803e441f8f2458f15b13e31c4d63fd2105b9
                    else
                      0x22d57ae01820d817ac209026233ee2bb48beb6bccab5ca327cb576
                  else
                    if natLeBool 10 k' then
                      0x1646cb27bff2fbe294e61be7cd131c41c60652b129ae5fd7a2112d
                    else
                      0xddbec084ebe39a4b986b05820aa2676e2e943ff3fcb8212c64a07
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x853f56f3d7378a061795402aab390ab6f3cd40466870ada51801f
                      else
                        0x4c86510bc9b5857c5e1e6317b8c436343bc54fccde14a6bc97b71
                    else
                      0x2951050e6ae84e4ae6ae8018128b140eceb905eff2625a5e9f76a
                  else
                    if natLeBool 5 k' then
                      0x1463e646ba890025a533d974ca75e8f0872c308f1a9607f3010c1
                    else
                      0x8b7036c77646d55c54daf541015bf4da46b8a71debfd3c4fc0af
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x2daba767dca979c1e644d4472ed0af531bd6f0545b82cc4ef80d
                    else
                      0x816016e1d113fe3dd402a2875ec0f1ce28c8115b6ea9a04dfe6
                  else
                    if natLeBool 1 k' then
                      0x3c3b47f6bc35e86827197047caf4149be96f9aaee535f1f4bb
                    else
                      0x260fa6da8aa2555b5986c87b21f93eb805afc7b83040d18c
            else 0
        else
          if natLeBool (k' + 1) 18 then
            if natLeBool 9 k' then
              if natLeBool 13 k' then
                if natLeBool 15 k' then
                  if natLeBool 16 k' then
                    if natLeBool 17 k' then
                      0x80d67c4acdd88b52b91abab6af03cf6db1566ba315961628dbda
                    else
                      0x5a33551a8890434ca03a27fc6072d29e2f65d9f69a992347f219
                  else
                    0x3e82639e96b741b561ad764be6a2ad393a57ceb21706244d4f2b
                else
                  if natLeBool 14 k' then
                    0x2ad117d4675f3ad66c4a2bfc76348632d66c9b87c1701beea07b
                  else
                    0x1cef75d1da29049bfed999380b4ec53ea78af5330da332f0496b
              else
                if natLeBool 11 k' then
                  if natLeBool 12 k' then
                    0x133fb05abce511edf7b8371efd02b24c01285d75b7e3757f7ee6
                  else
                    0xc91717443768f94962c93d7d86f133b02170dd41b7e9250bfd5
                else
                  if natLeBool 10 k' then
                    0x806112b0ef6a8b699cfa3252ba8b5f5491af3150cfa39d09878
                  else
                    0x4fb9d0e35ddb5574105fc0928aca87219b18f0e76f26bca2d2f
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x2fd108405bad2b7414dc23b4fbe9c5500e0effcd4d376e6cdce
                    else
                      0x1b67f4cde14797dee4f4a170e8e9d037a2dcfc066c386ad0184
                  else
                    0xec3eaa91219e631ec773aade7c28cab1158f9a76463f2e5a40
                else
                  if natLeBool 5 k' then
                    0x745394fdde7f78bcd6ef2ccc01dc4bbecb4e3b0ee5f437efbb
                  else
                    0x3199d8914fd5bc8f46c857ff48562d53d3f0b7388ff62465bf
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x103590f4faa134669245027e536937c37998c60c35fa0a2259
                  else
                    0x2ddff8a0b24d4ad84453df897f44e28b568ba2f640c3a3da9
                else
                  if natLeBool 1 k' then
                    0x1560566131e604f3acbedfc0f313506b85f106f14639a912
                  else
                    0xd8005f507c3c636fa57c4e58b03c3b34628409dffae6b
          else 0
    else
      if natLeBool 3 b then
        if natLeBool 4 b then
          if natLeBool 5 b then
            if natLeBool (k' + 1) 18 then
              if natLeBool 9 k' then
                if natLeBool 13 k' then
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0x2dc36736d5762c81f4160d7f055bdef6826e4925169b02f269
                      else
                        0x200901adf5ba82e0b563bd665c32627974502bd3098d763ebf
                    else
                      0x16329c7a0ff880970e4db9a2598124365926a30daf0ef7ac9b
                  else
                    if natLeBool 14 k' then
                      0xf33e8b8ddbb7eea1c016f26fae55fb95592a52e78abd749f8
                    else
                      0xa45cfe4dc81acb4c5b99bee7c40d80cc35dce3c2b324e8a1b
                else
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      0x6d53a3249882160834f3e770b8755597de572577cce1673c8
                    else
                      0x475fdabd36228fcb729c8b929ac2aa43c14d13e23c7cf2f9e
                  else
                    if natLeBool 10 k' then
                      0x2d8fb4ce7576aa9fa10ccf87007a3013019dd95d18a278f5f
                    else
                      0x1c4a933876ec9dcf6ac18b0737e145cbfda53ca86617e77a9
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x10f75cb25cbc5eeb767b9c0165ea613870c1d6aa1cc12b748
                      else
                        0x9b92744f9079232a0a249e283ac94809945d365764988b53
                    else
                      0x53cef218153babb76491c2c1af926127a11f2feb4595a568
                  else
                    if natLeBool 5 k' then
                      0x29438abc2979e66cf07600fd11f3a71eca529635e2e47264
                    else
                      0x1197f9972eedaf8ef82cd71715b2675fbd9627513a26aaf7
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x5bfd9e89170e5729457a6be54fe4769f8b8014fc678aa77
                    else
                      0x10460c8a47c007e2a09a14c7c433811dce623913239740f
                  else
                    if natLeBool 1 k' then
                      0x7954ed56f1e73e0cebf3bb2e747d4e8e353903374bc8c
                    else
                      0x4ca03267772d002e8f7474a7e2c54e60da2afa3d2a8
            else 0
          else
            if natLeBool (k' + 1) 18 then
              if natLeBool 9 k' then
                if natLeBool 13 k' then
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0x103ba05b2366ee4eccd801528172d30634f4fa252c996c25
                      else
                        0xb5d0d3088b285308eb71a1f6009c1d60dbc95f91aa10b40
                    else
                      0x7dfc10601690766f22e829ecf684a287cc1371acc7205ab
                  else
                    if natLeBool 14 k' then
                      0x564918d9999f2bc2d63e22466ec0be73e30dd358b6a270f
                    else
                      0x3a4e17dfc7f3c6949f65df6779f3b7205632fdf60d1b7dc
                else
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      0x26c849b787088a6ed6b516e3f43553afcf4f001da19b023
                    else
                      0x1951d6161e04a41da9e8d5c6dd42a5b3bf6b6d9e901e752
                  else
                    if natLeBool 10 k' then
                      0x1029b5d052984a479cdc0c85f1686ffe9b589db3f20d24f
                    else
                      0xa095d06c297eb23b029b9793416b01070300c894d7346a
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x604e14ce094d9a6adcf63266d7ad3bf5ea603a24bc5901
                      else
                        0x37317cf7129f810a0ff4aeedcac8c8adaeb678cc7e152b
                    else
                      0x1dbbf674cc68fe241a9dbe1b143757fddf60a1f54cbb09
                  else
                    if natLeBool 5 k' then
                      0xea3fa992fb03d0ee07567f1b813741268895393915473
                    else
                      0x63e1e766426d9d9a8811cc904fd167c3e639e166b2577
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x20a4c1a7ae334b238c1f3fed6bbb2f96975ae0c3f2292
                    else
                      0x5c69fd145e7cbd169b55b486c092eb41aa68c85f2730
                  else
                    if natLeBool 1 k' then
                      0x2b10fea1968b91501c95dca455d3f5f449e2df752a5
                    else
                      0x1b2eb2046e25ca5eef31c6527555d3fd701fb8e10
            else 0
        else
          if natLeBool (k' + 1) 18 then
            if natLeBool 9 k' then
              if natLeBool 13 k' then
                if natLeBool 15 k' then
                  if natLeBool 16 k' then
                    if natLeBool 17 k' then
                      0x5c2ac61a1524d4529e3cda8dc05e711a2b2a672a6540b
                    else
                      0x4087b4d78eeca061cfd57de9c86113f53a864e6da26ca
                  else
                    0x2cb8dfa68ec5f3238ffb2e8e4e3bc6feef21e844749b7
                else
                  if natLeBool 14 k' then
                    0x1ea29d0fd41a6fa021cf0fbca8d3c482542d3dd3f28fe
                  else
                    0x14b46c7c4101ded2beece2b95f7cf8e9bed76ac617de4
              else
                if natLeBool 11 k' then
                  if natLeBool 12 k' then
                    0xdc6596cbe0dc5873bddd12673b1a1ccac9c82d4a3c6a
                  else
                    0x8feb928dfd191394d45c9ae242f5866a551400495922
                else
                  if natLeBool 10 k' then
                    0x5be4b83a1447b6955c2542f200300d8e64c593f8160c
                  else
                    0x3913b6cb2dc178285db639b91cf29776f48a84c2002a
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x223d5e0f35938c9d9352d1acec9c851dbb8266547b2b
                    else
                      0x13a134fe2a20e6b6f1e41aa0811291614488aaf802f4
                  else
                    0xa94547e2266d2a0cff92228160c0d9ff2809e4f709d
                else
                  if natLeBool 5 k' then
                    0x5363b15a74c924c6e46eb903d30d184be41d0579649
                  else
                    0x23956de5e570ba89b8e0e5d222e1b094ee226639f85
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0xba4e49746406c0501344adb17bab1aae85ea6802d7
                  else
                    0x210cf48cdb1543b564115dc046eee37f6267f6fdb7
                else
                  if natLeBool 1 k' then
                    0xf6d7cdb44b7d67d44806496f85fc94ea9235b044
                  else
                    0x9a5da4172cecd7e9c021e69d5e83b6a1f90518
          else 0
      else
        if natLeBool 1 b then
          if natLeBool 2 b then
            if natLeBool (k' + 1) 18 then
              if natLeBool 9 k' then
                if natLeBool 13 k' then
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0x20e245903defbaa725fa4ec75cbe99edeedb7a32013
                      else
                        0x1707a3de1b2715fdc1bf4a40a20a79fb2470dea9a23
                    else
                      0xff720999c880a095f808f31786c3bd7e4a82413946
                  else
                    if natLeBool 14 k' then
                      0xaf0964291f9c309f0cc4290634667018df139a546f
                    else
                      0x7656266dfc3c0a38ff5a9cf9f399786b342ce31264
                else
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      0x4ec174e54f468161bd3da5be353677e0091c5d60d0
                    else
                      0x33725691a9ffabec26c4e1267bb79053938249b564
                  else
                    if natLeBool 10 k' then
                      0x20dc9c953b32ed4d37b9a9282ff7feb8034c6c1c1a
                    else
                      0x146b82098c84adfbbabcc7e21ff0c3ad01fc87411f
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0xc4169d3d4d969448fd4525f198db24313f8a8f4d6
                      else
                        0x707aaf9df315928cf6613e3231199cdbeaa7b4fec
                    else
                      0x3ca8d33ff3e28c4460f7e1f6e04fdadcbe2a296c1
                  else
                    if natLeBool 5 k' then
                      0x1de8333230560764a5e190fd3d0f8740bbcd23d3f
                    else
                      0xcc68c14b1f59fa75e485ba1e692262bd4857a929
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x43002c7f4218b39874904bb5b6911b8b9eef818a
                    else
                      0xbec6314458b4457538c45f6fe37ae57026d6ab5
                  else
                    if natLeBool 1 k' then
                      0x593b58b67fff89cc7b9c79a528c011a3bb4463
                    else
                      0x373db7be6f17a99026bfea40f073bc02649b
            else 0
          else
            if natLeBool (k' + 1) 18 then
              if natLeBool 9 k' then
                if natLeBool 13 k' then
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0xbe41df25aa0205fb7485d04213b8bc02b8afb135
                      else
                        0x84dbe8e0a3a3e966768b28344da6f4c71e4c068e
                    else
                      0x5bd61bb351a5cef1e287049c87969ff3d442d801
                  else
                    if natLeBool 14 k' then
                      0x3ebe904d774f3ae11e0d242bfb6858ed382a113e
                    else
                      0x2a4b67abc7aa18658c67cc2d6e710836b0443bb9
                else
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      0x1c10764def9c6947b7f1e4014535ef17ca034dd3
                    else
                      0x12470dca489ad16a87226a832bb7febff3bef6cf
                  else
                    if natLeBool 10 k' then
                      0xba39591ec944e1553ab4c2357a359a5f6a95f3f
                    else
                      0x735a4d4e8e62922ff7fa31773f4fcbbc0a0f0e7
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x45015d84fb00dc0354dc914499ea0ff6f7bc00a
                      else
                        0x2772404ef7822bbed5e202c78ddbd2e013e8ae8
                    else
                      0x1531bd74ab73e998b62d846133f7c738e9ecb90
                  else
                    if natLeBool 5 k' then
                      0xa67ea1466b6d14a2fa57e6dd288b5772dee806
                    else
                      0x46c1662dcd498f2a884d629095abf7ac68a8b3
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x16feb656d6e41a8a67729fe96fc5601438fdf1
                    else
                      0x3f70852a5c03bed414127b6665b629a820c43
                  else
                    if natLeBool 1 k' then
                      0xcdb50d24875a26a1903c9c14e044e8f03fe
                    else
                      0x0
            else 0
        else
          if natLeBool (k' + 1) 18 then
            if natLeBool 9 k' then
              if natLeBool 13 k' then
                if natLeBool 15 k' then
                  if natLeBool 16 k' then
                    if natLeBool 17 k' then
                      0x400e3648a1893a3adee298f9df9e7b5f5bbe83
                    else
                      0x2c85e981a5e803a333b152c34fb7f971ada190
                  else
                    0x1e9e3c4ef72815513b3d9794d973f4b3753917
                else
                  if natLeBool 14 k' then
                    0x14ccb082e29fabd2507a152c505f6652c20312
                  else
                    0xdee39924c2fc3e2d93c2e64b323dbeb6c6239
              else
                if natLeBool 11 k' then
                  if natLeBool 12 k' then
                    0x92d1324edf0f9d525fa3931431bd2c15f8800
                  else
                    0x5ed031d3af421c4f831bd32c4e8d8b9442d78
                else
                  if natLeBool 10 k' then
                    0x3bc7dc3ffaffaf85cb5850870be442f6069ef
                  else
                    0x2497efde21acf9003638ed03156fd60174517
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x159327a1eb7cb0f133ece673080690819c584
                    else
                      0xc1bb74347b8c6827555c81e1636f4e072a08
                  else
                    0x6596a8a0df8276f59a7446eb28b3a1e7cf5e
                else
                  if natLeBool 5 k' then
                    0x30315752fc0b06c0979ef3a4b71d3f989c03
                  else
                    0x136897826a02fbb7a9bbeb5effa2de554b63
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x5b4d1ec9b1eaf8ed4ced32ca39fa09ee3b0
                  else
                    0xc2d85db768710bc2db91b7327f6ab8dfb6
                else
                  if natLeBool 1 k' then
                    0x1d6871e89dc5e7a42b785e27a7368c2c7
                  else
                    0x0
          else 0
  else 0

theorem seed_ok_17_16 :
    ((List.range (17 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (17 - k')) (valT_17_16 11 k')) = true := by
  decide +kernel

theorem blk0_ok_17_16 :
    checkBlockStep fullLow 17 16 0 (valT_17_16 0) (valT_17_16 1) = true := by
  decide +kernel

theorem blk1_ok_17_16 :
    checkBlockStep fullLow 17 16 1 (valT_17_16 1) (valT_17_16 2) = true := by
  decide +kernel

theorem blk2_ok_17_16 :
    checkBlockStep fullLow 17 16 2 (valT_17_16 2) (valT_17_16 3) = true := by
  decide +kernel

theorem blk3_ok_17_16 :
    checkBlockStep fullLow 17 16 3 (valT_17_16 3) (valT_17_16 4) = true := by
  decide +kernel

theorem blk4_ok_17_16 :
    checkBlockStep fullLow 17 16 4 (valT_17_16 4) (valT_17_16 5) = true := by
  decide +kernel

theorem blk5_ok_17_16 :
    checkBlockStep fullLow 17 16 5 (valT_17_16 5) (valT_17_16 6) = true := by
  decide +kernel

theorem blk6_ok_17_16 :
    checkBlockStep fullLow 17 16 6 (valT_17_16 6) (valT_17_16 7) = true := by
  decide +kernel

theorem blk7_ok_17_16 :
    checkBlockStep fullLow 17 16 7 (valT_17_16 7) (valT_17_16 8) = true := by
  decide +kernel

theorem blk8_ok_17_16 :
    checkBlockStep fullLow 17 16 8 (valT_17_16 8) (valT_17_16 9) = true := by
  decide +kernel

theorem blk9_ok_17_16 :
    checkBlockStep fullLow 17 16 9 (valT_17_16 9) (valT_17_16 10) = true := by
  decide +kernel

theorem blk10_ok_17_16 :
    checkBlockStep fullLow 17 16 10 (valT_17_16 10) (valT_17_16 11) = true := by
  decide +kernel

theorem blk_all_ok_17_16 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 17 16 b (valT_17_16 b) (valT_17_16 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_17_16
  · exact blk1_ok_17_16
  · exact blk2_ok_17_16
  · exact blk3_ok_17_16
  · exact blk4_ok_17_16
  · exact blk5_ok_17_16
  · exact blk6_ok_17_16
  · exact blk7_ok_17_16
  · exact blk8_ok_17_16
  · exact blk9_ok_17_16
  · exact blk10_ok_17_16

theorem root_ok_17_16 :
    ((List.range (17 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_17_16 0 k') (Cell17_16.scalar0_17_16 k') else true) = true := by
  decide +kernel

theorem rad_ok_17_16 :
    checkCellRadii fullLow 17 16 valT_17_16 Cell17_16.rad17_16 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(17, 16)`. -/
theorem cellScalar_ok_17_16 :
    checkCellScalar fullLow 17 16 valT_17_16 Cell17_16.scalar0_17_16 Cell17_16.rad17_16 = true :=
  cellScalar_of_parts seed_ok_17_16 blk_all_ok_17_16 root_ok_17_16 rad_ok_17_16

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell17_16.rad17_16` for Product cell `(17, 16)`. -/
theorem fullRadius_17_16 {b : ℕ} (hb : b < 11)
    (s : Fin 17 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_17_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell17_16.rad17_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 17 ≤ 28)
    cellScalar_ok_17_16 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(17, 16)` (`k = 0`, `i = 16`). -/
theorem scalarRootBound_17_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 17 => nuLawProd (0 : Fin 3) 17 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 17)
      Cell17_16.L17_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 17 ≤ 28) Cell17_16.V17_16 fullLow_template_le
    (cellScalar_ok_17_16 :
      checkCellScalar fullLow 17 (Event.width (0 : Fin 3))
        valT_17_16 Cell17_16.scalar0_17_16 Cell17_16.rad17_16 = true)

end

#print axioms seed_ok_17_16
#print axioms blk0_ok_17_16
#print axioms blk1_ok_17_16
#print axioms blk2_ok_17_16
#print axioms blk3_ok_17_16
#print axioms blk4_ok_17_16
#print axioms blk5_ok_17_16
#print axioms blk6_ok_17_16
#print axioms blk7_ok_17_16
#print axioms blk8_ok_17_16
#print axioms blk9_ok_17_16
#print axioms blk10_ok_17_16
#print axioms blk_all_ok_17_16
#print axioms root_ok_17_16
#print axioms rad_ok_17_16
#print axioms cellScalar_ok_17_16
#print axioms fullRadius_17_16
#print axioms scalarRootBound_17_16
end Uniform2754.ChainDetailed.Product
