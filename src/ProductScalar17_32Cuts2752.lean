import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell17_32Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `17_32`. -/
def valT_17_32 (b k' : ℕ) : ℕ :=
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
                        0xb5d092c03e25b965a36a4fae3f34464deb09c0afc9d24a5
                    else
                      0x7dfbb59c358d721ba59a78df45b1dcf0a4cc57d541229ad
                  else
                    if natLeBool 14 k' then
                      0x5648b9a3c1974229bcbb9d45ede6bf969c800f9e6560fe4
                    else
                      0x3a4dc00f4e4205ebae475406b0f9013aa6448aa03323f75
                else
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      0x26c7febd5e83dfe442704903bad8bb3f923cc47fb4370e5
                    else
                      0x195199897253a25109d2d9f6779337964c3a901d46ff715
                  else
                    if natLeBool 10 k' then
                      0x1029871c386345ca580ef6c721eb415e0829ca278d8c6d7
                    else
                      0xa093a7e07fc9569c151953ef8ee088b696e380bbaede78
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x604c8d51b4737f05ec4f4dde2daf542f1b05fabed5e811
                      else
                        0x3730745e9b5b6b2c8c5e5450788bbe7992da926899aabe
                    else
                      0x1dbb4d80a25cf01846a411443df3f6145d4ab900b2c89b
                  else
                    if natLeBool 5 k' then
                      0xea3968bfcf33298c3312a7f18567325ed1d6571966213
                    else
                      0x63de967e7527aed8b184fb2ee278b1c1f1b893092e09b
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x20a3510b37880ef918ad43e44965513153ab5f53e8f1a
                    else
                      0x5c63cc1963628bf08626be8368d7a4acf28f4c14b658
                  else
                    if natLeBool 1 k' then
                      0x2b0db40ae016ad0159292517f247e7a0b62d0b990cd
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
                      0x5c268743e96f2da57574d19512f8e924fcf499ef78e14
                    else
                      0x40833ef717f72210ec017040d1575677c8f564c2d0cea
                  else
                    0x2cb4b63571b0645d7596c103f486ee9f9f9f4ad50a6e3
                else
                  if natLeBool 14 k' then
                    0x1e9eff31820b8a518d49b5d2edafa396ed14145b20f0f
                  else
                    0x14b16f6f332f4bf5d76bcd7a1e9c37b62025614fff780
              else
                if natLeBool 11 k' then
                  if natLeBool 12 k' then
                    0xdc3fa2754791f87ac677a0808e1e5e9f75e4639d4d1f
                  else
                    0x8fce7d1454f94f37d329eb66dd4e6b606ee65818f2c7
                else
                  if natLeBool 10 k' then
                    0x5bcf2ae7ea17adec90d921d3da13ce36d8f70e9fd265
                  else
                    0x390447fd651156e378230fb60744bca2a43bd6d95d84
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x2232b8fa3531dcc29549f8375e0ce7baafc73cef39a0
                    else
                      0x139a2dbd62b48b59f5f2da3b5aca68f683b19c12f474
                  else
                    0xa8fefc771a676dcbd19a1148511f4df5f9a517f4604
                else
                  if natLeBool 5 k' then
                    0x533ae66e939dd3447aabf17312f21352d45bd6ecb3a
                  else
                    0x238040ab464c910620359d79ce1194ae975b9ff79d1
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0xb9be81ef55c2937a2422bd12f98cf1259249e2a280
                  else
                    0x20e75f2925002f0109ec69db6a080364a34140a701
                else
                  if natLeBool 1 k' then
                    0xf579a43ee705aba2173b1d380a366c5660290135
                  else
                    0x9a52d28bb8f3339039fa06bc6783a17da29f20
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
                        0x20c7d21e264ade6d8e5cc44906efe4258648f52893e
                      else
                        0x16f3bc33afc8f2638d93cc7eb47cb2f1325d1b5f4cd
                    else
                      0xfe854f70797a4882435ba035d6ddc5b265c2170986
                  else
                    if natLeBool 14 k' then
                      0xae5bbf6812ccd6892dc9026ba4232ff09cd6e9b242
                    else
                      0x75d89e01fe5ad4262bfaddb9d65055748d11ac5ed8
                else
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      0x4e682aceb452fd8407bceff6df4d9f0a036a2b5e07
                    else
                      0x3333fe9fa70026f07e1b6fe2be7e8cddcf1235d3c0
                  else
                    if natLeBool 10 k' then
                      0x20b2035d6c2f7ade11d38c8d55ee5e2b3a103de098
                    else
                      0x144f24af53f076aa57513e9f0e155664b52524e323
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0xc2f1dfc86be00440f8e7ad093199fd1b561cdeb3f
                      else
                        0x6fc559916b547b34e4670677dcb6976807bf553a1
                    else
                      0x3c3e684b17892cf7ebbf3b6f8852562b8db0968e4
                  else
                    if natLeBool 5 k' then
                      0x1dae5eab5975ac25b6b22b3836909743429517ef7
                    else
                      0xcaaab6b162060a62823047aae721c9f3b100866c
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x425355e9e9c62d246a04622efcafb5c1b2ec754b
                    else
                      0xbc44dc4f98c8e5b16040b2874ce6d43faab4a85
                  else
                    if natLeBool 1 k' then
                      0x57df33bf954902c37d63c99f5ad1cea812379c
                    else
                      0x36f8da7a2d5bb33fb0b1531178ce7d1fdc5d
            else 0
          else
            if natLeBool (k' + 1) 18 then
              if natLeBool 9 k' then
                if natLeBool 13 k' then
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      if natLeBool 17 k' then
                        0xbc4b79b3e7f7ffeef8961638717ea7e27814b371
                      else
                        0x83a367b10610c9e9a4d6e6e24f2fd1a927a9e930
                    else
                      0x5b19b1a97538482089332bf067f64a1bb962e1ef
                  else
                    if natLeBool 14 k' then
                      0x3e519f91a418d3def659c18d885d3484bc5ae0e9
                    else
                      0x2a1017bbab2b0072ab37e724a9ef1fd4a95f9044
                else
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      0x1bf3225f7c126797cbf4d147b34bccff4531df45
                    else
                      0x123b0956a385889a6bc67dc546369175ee78eca4
                  else
                    if natLeBool 10 k' then
                      0xba0e777cbde8d5566099dabb6c028155e34b4c0
                    else
                      0x737732f3ef6355bc07614995c7fd9ee337f1b4b
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x4538fa5759a2b3e10c09172f73433947e7cb06f
                      else
                        0x27ac3bc228146f74bbecbc9d29dac9e3f159bb7
                    else
                      0x1562857e89b82092fee429a881b4d0cef8e4317
                  else
                    if natLeBool 5 k' then
                      0xa8b785e97a04da3d6e90462495f34ed04459dd
                    else
                      0x48294e05699768b875480eced3d5ede3b90205
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x17ba797fd0634c0be02101c6a3d0b95a3550cd
                    else
                      0x43ac7a1365e675d75f6aa736c8de2e70d9429
                  else
                    if natLeBool 1 k' then
                      0x1406adaa75fd10d3541198186bb3e49e2e9a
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
                      0x429622a3f026d8d495c76f4ac5b24752532c7c
                    else
                      0x2e5c5d712f3a2c64d69f3bd4cc408c70a19bd6
                  else
                    0x1ff0f0bad7d0ef296482a650cd780b111be102
                else
                  if natLeBool 14 k' then
                    0x15be2f1bd20863cb6ac6b22ab9986893060b22
                  else
                    0xe987c8d76df94a1625ba28a2fe94dc1d51d35
              else
                if natLeBool 11 k' then
                  if natLeBool 12 k' then
                    0x9a38c992d2ef52359ac243481bb817326cfac
                  else
                    0x63e2da035544c88a8bf454ef75522751ca5eb
                else
                  if natLeBool 10 k' then
                    0x3f310a4884210cf13ba75dfed54333d2fd736
                  else
                    0x26d5ac0c4750fce3dca890d11159b453b2a4f
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x17015be40ff0086a1660346744afa92c499fd
                    else
                      0xcfccdac3d9a8001b0f9c0203783195693f93
                  else
                    0x6dcd9c98737b984ea0df128f0762b9512a64
                else
                  if natLeBool 5 k' then
                    0x34a5710c1c83480c1789456ddf1e291173f6
                  else
                    0x158dc78c031fc27de1cb70d702c613c28bfc
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x689748f23fe8c1d48b7fafea05ddd206a07
                  else
                    0xf3ec65f7f4e4f507960be93810bf1320f7
                else
                  if natLeBool 1 k' then
                    0x2dce97844ee0c9e2991b8c2c38b47612b
                  else
                    0x0
          else 0
  else 0

theorem seed_ok_17_32 :
    ((List.range (17 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (17 - k')) (valT_17_32 11 k')) = true := by
  decide +kernel

theorem blk0_ok_17_32 :
    checkBlockStep fullLow 17 32 0 (valT_17_32 0) (valT_17_32 1) = true := by
  decide +kernel

theorem blk1_ok_17_32 :
    checkBlockStep fullLow 17 32 1 (valT_17_32 1) (valT_17_32 2) = true := by
  decide +kernel

theorem blk2_ok_17_32 :
    checkBlockStep fullLow 17 32 2 (valT_17_32 2) (valT_17_32 3) = true := by
  decide +kernel

theorem blk3_ok_17_32 :
    checkBlockStep fullLow 17 32 3 (valT_17_32 3) (valT_17_32 4) = true := by
  decide +kernel

theorem blk4_ok_17_32 :
    checkBlockStep fullLow 17 32 4 (valT_17_32 4) (valT_17_32 5) = true := by
  decide +kernel

theorem blk5_ok_17_32 :
    checkBlockStep fullLow 17 32 5 (valT_17_32 5) (valT_17_32 6) = true := by
  decide +kernel

theorem blk6_ok_17_32 :
    checkBlockStep fullLow 17 32 6 (valT_17_32 6) (valT_17_32 7) = true := by
  decide +kernel

theorem blk7_ok_17_32 :
    checkBlockStep fullLow 17 32 7 (valT_17_32 7) (valT_17_32 8) = true := by
  decide +kernel

theorem blk8_ok_17_32 :
    checkBlockStep fullLow 17 32 8 (valT_17_32 8) (valT_17_32 9) = true := by
  decide +kernel

theorem blk9_ok_17_32 :
    checkBlockStep fullLow 17 32 9 (valT_17_32 9) (valT_17_32 10) = true := by
  decide +kernel

theorem blk10_ok_17_32 :
    checkBlockStep fullLow 17 32 10 (valT_17_32 10) (valT_17_32 11) = true := by
  decide +kernel

theorem blk_all_ok_17_32 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 17 32 b (valT_17_32 b) (valT_17_32 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_17_32
  · exact blk1_ok_17_32
  · exact blk2_ok_17_32
  · exact blk3_ok_17_32
  · exact blk4_ok_17_32
  · exact blk5_ok_17_32
  · exact blk6_ok_17_32
  · exact blk7_ok_17_32
  · exact blk8_ok_17_32
  · exact blk9_ok_17_32
  · exact blk10_ok_17_32

theorem root_ok_17_32 :
    ((List.range (17 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_17_32 0 k') (Cell17_32.scalar0_17_32 k') else true) = true := by
  decide +kernel

theorem rad_ok_17_32 :
    checkCellRadii fullLow 17 32 valT_17_32 Cell17_32.rad17_32 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(17, 32)`. -/
theorem cellScalar_ok_17_32 :
    checkCellScalar fullLow 17 32 valT_17_32 Cell17_32.scalar0_17_32 Cell17_32.rad17_32 = true :=
  cellScalar_of_parts seed_ok_17_32 blk_all_ok_17_32 root_ok_17_32 rad_ok_17_32

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell17_32.rad17_32` for Product cell `(17, 32)`. -/
theorem fullRadius_17_32 {b : ℕ} (hb : b < 11)
    (s : Fin 17 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 32 b s (111 / 100)
      (fun i => (valT_17_32 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell17_32.rad17_32 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 17 ≤ 28)
    cellScalar_ok_17_32 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(17, 32)` (`k = 1`, `i = 16`). -/
theorem scalarRootBound_17_32 :
    CellCommon.ScalarRootBound (1 : Fin 3)
      (fun j : Fin 17 => nuLawProd (1 : Fin 3) 17 (j.val + 1))
      (fun _ => Reentry.ZProd (1 : Fin 3) 17)
      Cell17_32.L17_32 :=
  scalarRootBound_of_cellScalar (k := (1 : Fin 3)) (Or.inr rfl)
    (by norm_num : 17 ≤ 28) Cell17_32.V17_32 fullLow_template_le
    (cellScalar_ok_17_32 :
      checkCellScalar fullLow 17 (Event.width (1 : Fin 3))
        valT_17_32 Cell17_32.scalar0_17_32 Cell17_32.rad17_32 = true)

end

#print axioms seed_ok_17_32
#print axioms blk0_ok_17_32
#print axioms blk1_ok_17_32
#print axioms blk2_ok_17_32
#print axioms blk3_ok_17_32
#print axioms blk4_ok_17_32
#print axioms blk5_ok_17_32
#print axioms blk6_ok_17_32
#print axioms blk7_ok_17_32
#print axioms blk8_ok_17_32
#print axioms blk9_ok_17_32
#print axioms blk10_ok_17_32
#print axioms blk_all_ok_17_32
#print axioms root_ok_17_32
#print axioms rad_ok_17_32
#print axioms cellScalar_ok_17_32
#print axioms fullRadius_17_32
#print axioms scalarRootBound_17_32
end Uniform2754.ChainDetailed.Product
