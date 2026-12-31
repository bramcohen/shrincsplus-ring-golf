import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell11_16Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `11_16`. -/
def valT_11_16 (b k' : ℕ) : ℕ :=
  if natLeBool (b + 1) 12 then
    if natLeBool 6 b then
      if natLeBool 9 b then
        if natLeBool 10 b then
          if natLeBool 11 b then
            if natLeBool (k' + 1) 12 then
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
                    0x333cc5ed51bdc0742bea27168cb0aae0466e76e46164bf0f1d1cd6b7c88ac
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x13568d282c3d87c9e6e7b80f6037b40eedee06ee7c0be2905480dd09e4eba
                    else
                      0xc48921990d128841522700871d98c5393a6054d71fcb324c08c76563b4e
                  else
                    0x2f70efcf2b3123b856b6e4312a57ba77dc5a4c9977f56201cc3558d067
            else 0
          else
            if natLeBool (k' + 1) 12 then
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x162f58a73b5d115e75231e0bd1d378f3efb81e56c6eb1f0caa533a02c0ed8
                    else
                      0xe8797b8df4a3183eb84e2d9b16ac82500811cfb59dba0c3fa1154742433b
                  else
                    0x9480c486fc79837d21c44443c885dead1b35901ba561feb619fe23fec8e3
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x5beb5103001f9448e62e949347d0349d3e6bbfa3e5baedb3156d39a95124
                    else
                      0x3698c1d33c45e3f8832aa8b9d5dfd9d31eae701182e98fe86f00d7d381d3
                  else
                    0x1ea53feb7fac26692f04948d78fda5ab6c6fc4362c3dcf3030db9cd1ad81
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0xfd59cbc73251d1bbed40ed4d8b177d65471dcfe228774744c5b153f47ec
                    else
                      0x7285536ccbb63d41b29cfbd0b84c888f078b7ba4f796fcd372151c8242a
                  else
                    0x2846a0dad6233fa4ad9602fbde9932805e458c71e9f008047f70cbff8a4
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x7c28cca00352b2b6e86a391e3b4efbe64d8e34b5eef431d3e2dc2288b7
                    else
                      0x3651d2a491ae4546bf4a2ad291c14c1eec50c1c9dfaaa53a48c3b8186
                  else
                    0x128f88a2305a1791eb38e925244f00d3f9485d2fc7a995eaa77dd1b
            else 0
        else
          if natLeBool (k' + 1) 12 then
            if natLeBool 6 k' then
              if natLeBool 9 k' then
                if natLeBool 10 k' then
                  if natLeBool 11 k' then
                    0xb0f8cb7ffee234e542a6f5a0b3a9d3dabfea720464888b4917128b5b74
                  else
                    0x718ed47ca1da7a0417efb6c0018550dc9803de0aa67bfd70ec89272359
                else
                  0x46e228cb55f3b160ecb40af696f56a4b79962875f69501f44ec053c244
              else
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    0x2abb27aa2a987570a7399251c040ce2fe0acf9be794beab8e53c8f1d5b
                  else
                    0x189d8102e22cb2fb8a8e0f2cc2534b1d08e2b6c285f4308dce60d4f0c1
                else
                  0xd539aaf8c1b2738bcec7e699cfe02f6d2ff0d1f45bd501ba589700da8
            else
              if natLeBool 3 k' then
                if natLeBool 4 k' then
                  if natLeBool 5 k' then
                    0x697766ba9924b7e645b72fc494a5fc97068f9a6c79c4307cbd9859d43
                  else
                    0x2d216a473476825b68ef93e2d37ae4adbfe4c4a0c7e4cc2a6a43f9c01
                else
                  0xec1bbf6b0086ce33d2109bb7158ad9576107c946acba7204bf61f82e
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x293d3e0abf211420db215a8e39c3706d63daebaf3a7ae88b72020ce8
                  else
                    0x1093fb946dd1a99e4d625cf3b42cab383301141eb52156efa78bd34
                else
                  0x5ca9a851194c7cbf0785ba244a9d90226e98cdeccab9d2f62900
          else 0
      else
        if natLeBool 7 b then
          if natLeBool 8 b then
            if natLeBool (k' + 1) 12 then
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x3e961ef86a8b77052a3f9755d580def55bf988b1e72b59a0d806011b
                    else
                      0x27e26644537f60937de41804560a4c941e227d3753df4e019992fc0a
                  else
                    0x18b728f991b9582fc24af81d888b3dd19a9bc7c8fe61a7187acc5682
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0xec8c627d425798cb975354949de39165742c974836e9a3a1c68760c
                    else
                      0x872153f7846a555727ad0849681b6d6be76cec80e494b3b91b11e50
                  else
                    0x487e1e834a151f19eacf46de09e18812d338c27e49c4528872cd6a9
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0x237d74dd6f6b0a0091c868201cdb0fc40587681f970073493c44f65
                    else
                      0xf015329cf5ab2e011d8b75304b5ac29533fbfc62c75befbc6a0786
                  else
                    0x4d57edf69b4af5279990c0e79b63e61f89437e9dd985a2bff0630b
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0xd4141bb6d20213be47101b88276baa64493ac8ea427d6e21fbcb8
                    else
                      0x5523a1a51b15e9af95bfc212a9601c4860f58a11ba2ec3dee34a
                  else
                    0x1d70d2790cc2c64021a6800b7b40c424ddd9ffde69b7171c97
            else 0
          else
            if natLeBool (k' + 1) 12 then
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x143a09ca02e37957a1e336f30f821d2b7fb0a2db07bfbeb3cc46e1
                    else
                      0xcdc0d91fa09a9aa55a2d0dceae892cef338c7c136620a7758cea9
                  else
                    0x7f2a2388316dc0ecaa45ddfcb5f692a2325f2d290b462090d61af
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x4bd640cb1c3ee15e662e487daa3b7c1f69dda03decfbd7d4ef839
                    else
                      0x2b2ac6a20532790a5f1bf5b4d70b0779edc0455802672b7f67b4c
                  else
                    0x170dfacfe0a418033009cf1fccd288edff901aee1479a1ba76f98
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0xb38532047f1ee13cb7318a6b062ac93e820635acae8a4642939d
                    else
                      0x4b3c6c8dd7e82fe594ca50f8a7083ba12f3883675bc74b6b2b99
                  else
                    0x17ddaad4439e5bce519547bc7350051a204c211ee68b850c6d0c
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x3f3e6341940e297337d39d0efa7b2e8dd86c3f099951d8a76b1
                    else
                      0x197a22fa2c1732007427f9a167dcf4b413f4292855664e7836
                  else
                    0x92775f1c002ac0c3cca8df823fbe7762ae3d26bbc809787
            else 0
        else
          if natLeBool (k' + 1) 12 then
            if natLeBool 6 k' then
              if natLeBool 9 k' then
                if natLeBool 10 k' then
                  if natLeBool 11 k' then
                    0x62b1b5c0bcf50e369ebeef14abdbad4d112e8a16b2e056e5bfb
                  else
                    0x3ea113e5275f466270e1c7e158cd9cc1f403c47d0f8036615b5
                else
                  0x26a15f4c3e02098758a5d011e16dfa669e4ada8b790c28e8537
              else
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    0x16fd29f543f8b1258e406d2790d774cd6bd520f191c8fd350c3
                  else
                    0xd0e46861bf7deb8c80c3fb1c6297928d3ac07b5659bcec7a4a
                else
                  0x6f4af77ddab858f3db3737dcc37820b52bd65756c832ea1e69
            else
              if natLeBool 3 k' then
                if natLeBool 4 k' then
                  if natLeBool 5 k' then
                    0x36056dc4e2c204e15caa33ffa6d94256d614058ae4b0b3b802
                  else
                    0x1693b126ca23588a2b9766fca4290b3753b28e3ff2a5f4aeeb
                else
                  0x724746301987d22ae06aae7873ad155aee17f737ae7849613
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x12e90e888bc3385fb85d294ac823c769b41db65a35767bafc
                  else
                    0x79f10c62a8283657fc16131ff3cef6dc2b943b97a19728b
                else
                  0x2bcc3834799fa7ef735f34178582bad70845756ac812e
          else 0
    else
      if natLeBool 3 b then
        if natLeBool 4 b then
          if natLeBool 5 b then
            if natLeBool (k' + 1) 12 then
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x1d8abf1f40a93337fc55c619315716afffd06c7bfa24b76cf
                    else
                      0x12be7f889abcf92f219c70b40d8da771cc3f6273321fada3d
                  else
                    0xb8f5ed6590c322dcc990b3bba49bf1f8c4c1c1d4a30f3cd0
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x6e0e51dc9e68b483f4d29dd5b9b1cc5cc23b54d55f11da24
                    else
                      0x3e7eac4efa0c0a75804fd99bcc3831bfc082fb05e5c70aa1
                  else
                    0x214abc2eb2e27530c94fd1c1e822186f50130898bf0a9b93
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0x102879dc6b43a998d740aaf33ede4f843d47eb6451bc36c0
                    else
                      0x6c097837cb3b4e80dd74b71c0a6abde3713c95337501322
                  else
                    0x222d37009ac784f78c01c3a27194f6b23de75341a9e9249
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x5a7d8bed1f4819d77e8bfd6af26c321ef5badf03691e6e
                    else
                      0x247858a61c5e0014826dca3adebd669996628bc68e9e9
                  else
                    0xd1971ccad741de33420f88b06163d1ce39845c4788
            else 0
          else
            if natLeBool (k' + 1) 12 then
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x8d5d0c29d8fc1cfe8516a0440f98ce5ce417a8db8474ec
                    else
                      0x59b1e8a54a75db9d00cab7a3d34af1084f73beb3aae62c
                  else
                    0x375172cc80d486072b29b5bfc2c5f99ca9b02782545bfc
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x20ea85717dd33cb1aff4438e793cf8ee29b08578f3ee20
                    else
                      0x12b10ce0c0952c408fac7e79208e233fcf9f8fe92a073b
                  else
                    0x9f51f922c528f6f8e18b4d6b3b79e4479b310b132059c
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0x4d53da98f6b8c163ba97a83c265010d48c9d6552f9be6
                    else
                      0x2050ce346a26c4d84cd22f13b1a0907c829880e006ab7
                  else
                    0xa3933c0b7a18cf9da1f00aab4dc6935cb4fbe760f53e
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x1b128028f716b5b91636a9dbfd2f42e4b7e8bbc01ea2
                    else
                      0xae8a4bbac290926a6968c262b3dedb93bd64137b15
                  else
                    0x3eaf076200b2bf4e6e967c167a1418b0d7ad2e47
            else 0
        else
          if natLeBool (k' + 1) 12 then
            if natLeBool 6 k' then
              if natLeBool 9 k' then
                if natLeBool 10 k' then
                  if natLeBool 11 k' then
                    0x2a49ce7147dfe1e2a25d9acc2ffccdc4df27aec6c1c5
                  else
                    0x1ad6466170419a5c0abadd774d813fd72cdce87d11a2
                else
                  0x108e072c9c7d85cd4f876c39b96f5ff261099a53f6a2
              else
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    0x9da57acc6c6b67d75dbd9159018584f000e14abdb56
                  else
                    0x598b3673b52ac0ad7569a567401cb7106be891515af
                else
                  0x2fb7926327132b9b55b96b00db1e861c52c67cc9bb6
            else
              if natLeBool 3 k' then
                if natLeBool 4 k' then
                  if natLeBool 5 k' then
                    0x172b3aeb57114c021a76cf0ef62a6e8dcc93176dbae
                  else
                    0x9b006215ec655d90b3abe6777c3a31c60328b013e1
                else
                  0x3114a3acdf99c84d16212a586432048daadeff77db
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x82333ba2be3e3a39300310dc7c2bdf68915904381
                  else
                    0x3451c31f2c4628f0773e03ce0441ec649c59cbc0
                else
                  0x12c05153166f22503186a7e32b23becf48ef56
          else 0
      else
        if natLeBool 1 b then
          if natLeBool 2 b then
            if natLeBool (k' + 1) 12 then
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0xcb1e5876a26d2501d9abdc19181d8b773c373649f
                    else
                      0x80f086f609692da54b96ddb99da7306ad4eaa2a1a
                  else
                    0x4f8fec0dd3af69a39b7a0452c0709f7d907505b5c
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x2f5e4c49535a2723df7115be17eff013b930b226e
                    else
                      0x1aea3fe4592aefcc9218b903fc4eb8d4ef3a99c39
                  else
                    0xe593ba0dc711e102fe20d0e972e709fd43eb9cfd
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0x6f85ef97d68f7151afd2e26183125cf14e005a6c
                    else
                      0x2ea8dbb5b7f08efd9f00a97825427079c376e59e
                  else
                    0xec9a099a77f1a6933fa4c004b12103f2eb68f63
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x2749833d85986bf7822d433088acead24a854bf
                    else
                      0xfbfa1ef50e41e4ff270b26a3f165450095017
                  else
                    0x5a0acb084e7e146cc3119827117f7d83bf0
            else 0
          else
            if natLeBool (k' + 1) 12 then
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x3ddce3d2e1c311758b024489d862cc5f9e90cdd
                    else
                      0x272bc78da839fec08f1f6859a9a68b7ad8d9567
                  else
                    0x181c55a091c0b4e2adf88aa94a1f938d27e06c6
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0xe51fc7777f131fa2a919b450a944200448f016
                    else
                      0x81e4fcc9b3b2f42063f09caeb784c8e9a93615
                  else
                    0x451a9bdeda37adb0e7c5ac3a5f23d7b79761a8
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0x2182cfe9e9b23407c0391d62983be41828de06
                    else
                      0xe016d493c9261f17ef4a73bba26c535ba9337
                  else
                    0x46fe2b8041e48a52cc67cc013c6ca7c849ace
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0xbaa2305810249ffe97dd27260bf14ad428dc
                    else
                      0x21826a9e122b5c425038f422932a8e98583
                  else
                    0x0
            else 0
        else
          if natLeBool (k' + 1) 12 then
            if natLeBool 6 k' then
              if natLeBool 9 k' then
                if natLeBool 10 k' then
                  if natLeBool 11 k' then
                    0x11f9e121981bf505af2dc88942f9933458d88
                  else
                    0xb4c2f7247aae92e58fe45ecf5cfa72918f6a
                else
                  0x6e42e546ef95a2caf501a0b64a4e1106de56
              else
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    0x40c1a4a61f9d8b1ea74a75b09302b41206be
                  else
                    0x242f4a263bce84400e1ec94510ca4e0a21ad
                else
                  0x12e10aaaad908a0e0aaadf8b7a1577f84b80
            else
              if natLeBool 3 k' then
                if natLeBool 4 k' then
                  if natLeBool 5 k' then
                    0x8e6d2dada6f5a656ea89d3531bf0ad668f5
                  else
                    0x38e7125953469743bf9dbd3ab7317483b9b
                else
                  0x1086a28ce8abbf4f54e8bcd4c751143d7ea
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x2248f88ee31702f5b91b8e60c43797bc7a
                  else
                    0x4ca5fb4956a05266fba18983f6687018
                else
                  0x0
          else 0
  else 0

theorem seed_ok_11_16 :
    ((List.range (11 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (11 - k')) (valT_11_16 11 k')) = true := by
  decide +kernel

theorem blk0_ok_11_16 :
    checkBlockStep fullLow 11 16 0 (valT_11_16 0) (valT_11_16 1) = true := by
  decide +kernel

theorem blk1_ok_11_16 :
    checkBlockStep fullLow 11 16 1 (valT_11_16 1) (valT_11_16 2) = true := by
  decide +kernel

theorem blk2_ok_11_16 :
    checkBlockStep fullLow 11 16 2 (valT_11_16 2) (valT_11_16 3) = true := by
  decide +kernel

theorem blk3_ok_11_16 :
    checkBlockStep fullLow 11 16 3 (valT_11_16 3) (valT_11_16 4) = true := by
  decide +kernel

theorem blk4_ok_11_16 :
    checkBlockStep fullLow 11 16 4 (valT_11_16 4) (valT_11_16 5) = true := by
  decide +kernel

theorem blk5_ok_11_16 :
    checkBlockStep fullLow 11 16 5 (valT_11_16 5) (valT_11_16 6) = true := by
  decide +kernel

theorem blk6_ok_11_16 :
    checkBlockStep fullLow 11 16 6 (valT_11_16 6) (valT_11_16 7) = true := by
  decide +kernel

theorem blk7_ok_11_16 :
    checkBlockStep fullLow 11 16 7 (valT_11_16 7) (valT_11_16 8) = true := by
  decide +kernel

theorem blk8_ok_11_16 :
    checkBlockStep fullLow 11 16 8 (valT_11_16 8) (valT_11_16 9) = true := by
  decide +kernel

theorem blk9_ok_11_16 :
    checkBlockStep fullLow 11 16 9 (valT_11_16 9) (valT_11_16 10) = true := by
  decide +kernel

theorem blk10_ok_11_16 :
    checkBlockStep fullLow 11 16 10 (valT_11_16 10) (valT_11_16 11) = true := by
  decide +kernel

theorem blk_all_ok_11_16 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 11 16 b (valT_11_16 b) (valT_11_16 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_11_16
  · exact blk1_ok_11_16
  · exact blk2_ok_11_16
  · exact blk3_ok_11_16
  · exact blk4_ok_11_16
  · exact blk5_ok_11_16
  · exact blk6_ok_11_16
  · exact blk7_ok_11_16
  · exact blk8_ok_11_16
  · exact blk9_ok_11_16
  · exact blk10_ok_11_16

theorem root_ok_11_16 :
    ((List.range (11 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_11_16 0 k') (Cell11_16.scalar0_11_16 k') else true) = true := by
  decide +kernel

theorem rad_ok_11_16 :
    checkCellRadii fullLow 11 16 valT_11_16 Cell11_16.rad11_16 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(11, 16)`. -/
theorem cellScalar_ok_11_16 :
    checkCellScalar fullLow 11 16 valT_11_16 Cell11_16.scalar0_11_16 Cell11_16.rad11_16 = true :=
  cellScalar_of_parts seed_ok_11_16 blk_all_ok_11_16 root_ok_11_16 rad_ok_11_16

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell11_16.rad11_16` for Product cell `(11, 16)`. -/
theorem fullRadius_11_16 {b : ℕ} (hb : b < 11)
    (s : Fin 11 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_11_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell11_16.rad11_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 11 ≤ 28)
    cellScalar_ok_11_16 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(11, 16)` (`k = 0`, `i = 10`). -/
theorem scalarRootBound_11_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 11 => nuLawProd (0 : Fin 3) 11 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 11)
      Cell11_16.L11_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 11 ≤ 28) Cell11_16.V11_16 fullLow_template_le
    (cellScalar_ok_11_16 :
      checkCellScalar fullLow 11 (Event.width (0 : Fin 3))
        valT_11_16 Cell11_16.scalar0_11_16 Cell11_16.rad11_16 = true)

end

#print axioms seed_ok_11_16
#print axioms blk0_ok_11_16
#print axioms blk1_ok_11_16
#print axioms blk2_ok_11_16
#print axioms blk3_ok_11_16
#print axioms blk4_ok_11_16
#print axioms blk5_ok_11_16
#print axioms blk6_ok_11_16
#print axioms blk7_ok_11_16
#print axioms blk8_ok_11_16
#print axioms blk9_ok_11_16
#print axioms blk10_ok_11_16
#print axioms blk_all_ok_11_16
#print axioms root_ok_11_16
#print axioms rad_ok_11_16
#print axioms cellScalar_ok_11_16
#print axioms fullRadius_11_16
#print axioms scalarRootBound_11_16
end Uniform2754.ChainDetailed.Product
