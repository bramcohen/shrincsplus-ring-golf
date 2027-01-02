import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell11_32Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `11_32`. -/
def valT_11_32 (b k' : ℕ) : ℕ :=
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
                      0x59b1c32f9e1f0e72733ba78911ad9022743f258ec17e52
                  else
                    0x37514298f226074cbd826878dbb2d7a7441f193e920a85
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x20ea5831d7d817da8c7b5be676008f1b07ca47d5a8a792
                    else
                      0x12b0e8716acbccf708010fcac9030c5f998b37c2667fe1
                  else
                    0x9f5055bfb7988b4abab40eb966e45eeec400d20e48e55
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0x4d52cc8f5e36c589ded41080ff90b55fb0389d7710ec9
                    else
                      0x2050369829e4142238a16d76b28cd925b602b5e07e637
                  else
                    0xa38eeef56ff9c41edcbae858b8e84535c983205e3914
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x1b115b159fec56b5d9521257d258eb208206771dc0a2
                    else
                      0xae8759ef3456c034dee54f9cf7f89534e0f3166f64
                  else
                    0x3eaf076200b2bf4e6e967c167a1418b0d7ad2e47
            else 0
        else
          if natLeBool (k' + 1) 12 then
            if natLeBool 6 k' then
              if natLeBool 9 k' then
                if natLeBool 10 k' then
                  if natLeBool 11 k' then
                    0x2a4881706af048819776d53a286f2ffd83914ca594b7
                  else
                    0x1ad4ba936de729b8a466e3ffd4d576f304910fe4a782
                else
                  0x108c979ffd3e0a3da581e21d7477c7da15fd58a8a4ed
              else
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    0x9d92bab6354c34bc221f073fe3e2fc9c496b9166654
                  else
                    0x597d480027fe94ca04e5c27de558e071726b2a41bf6
                else
                  0x2fae143ae840f091ad29c1f1a45b524ee7655394463
            else
              if natLeBool 3 k' then
                if natLeBool 4 k' then
                  if natLeBool 5 k' then
                    0x17255d3ed1526d2d61681c7d47cfeeeea9180da50aa
                  else
                    0x9acd710e66c831567e4331939d069df28d9c08e3d9
                else
                  0x30fe527a83888d33e01f89bbfd328b7186965f56fc
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x81d765f0a9b498cd03a72b8ad1abaec61f04ccaad
                  else
                    0x34406f19ec4ba54a71d35263d31bcfb93bd407cc
                else
                  0x12bfca878c3e7f0d829440f99ed56bb69de260
          else 0
      else
        if natLeBool 1 b then
          if natLeBool 2 b then
            if natLeBool (k' + 1) 12 then
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0xcab3a0fd874d50cb724d205618cc322484f12aaac
                    else
                      0x80a483828f49867c0a55b5bae27d555aa7f018220
                  else
                    0x4f5b89e9f1aa8fd26e9b0aa920b784ca32d911a89
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x2f3b8d4b775168a6d0539b6afb275a2dd1a4e6690
                    else
                      0x1ad4401c018add8471cc3756c1a0516d47ee40408
                  else
                    0xe4c1e65c53de33444f043c56442f1243aab916bf
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0x6f12f8f7fa0d2484f467e80d80ca3364e881e867
                    else
                      0x2e716df989c0ca509f079545d07151c3e004aebc
                  else
                    0xeb47d753699aa9eb43a2171ede4ec940e0baea8
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x26ffb89988ffab9396b6374dc31235ee5910dec
                    else
                      0xfac0a8b27cc5ad0e766150711f268771f4562
                  else
                    0x59de22cd06e0d9c79578782c9d3f1a7be64
            else 0
          else
            if natLeBool (k' + 1) 12 then
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x3d7cbfaeece4e96a505f683c124d7b9cfd35c00
                    else
                      0x26fd4ec24b370b6611e8aa429ccf8eca00d0406
                  else
                    0x1809811ed05668aa0348f8c6c73685589c5b41b
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0xe4d5c15952c1965a84e0267f480f7422a5edce
                    else
                      0x82006e4b82330a4d3258f1724ba5a1371828f5
                  else
                    0x45564bc25ce43169f714da27b75ad54ccbcda2
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0x21bc4fc06652cbd3f73d228a3737e84422567f
                    else
                      0xe2ae8b766b1a3024e4c5233de8b494afad2f1
                  else
                    0x4873030469ae90303f2efcc047daac05a91f4
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0xc3b4d251c15c5e6ec4c236b75f84a77b9c3e
                    else
                      0x32539589e70372adc0e4f248cad05b353e1
                  else
                    0x0
            else 0
        else
          if natLeBool (k' + 1) 12 then
            if natLeBool 6 k' then
              if natLeBool 9 k' then
                if natLeBool 10 k' then
                  if natLeBool 11 k' then
                    0x12a6429d0e22dac3ebef29c0f9c65ba78e75c
                  else
                    0xbc0c48cebfc6f4c4fa91276e31d93b6f187f
                else
                  0x731410fbd8f7fa08eea363c68be1179cf6d7
              else
                if natLeBool 7 k' then
                  if natLeBool 8 k' then
                    0x43d9e5e06ad5941d7e2743381c12b3dfc1be
                  else
                    0x2619afdbe75ea45f13a8639e6047e86fc3e2
                else
                  0x1401a0a8354dcf8f5768709861569c4c494d
            else
              if natLeBool 3 k' then
                if natLeBool 4 k' then
                  if natLeBool 5 k' then
                    0x984aa27557ab3d40da096668ec55344d24d
                  else
                    0x3db4727248255f02a612068b4978fa8d1b2
                else
                  0x1269171f715a038fa198fdf2cdb6d8dd5e3
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x29609df96ed6834ff026a1b3bdb542a226
                  else
                    0x731d7a38f0f3c9e4558e6112f92a3a4b
                else
                  0x0
          else 0
  else 0

theorem seed_ok_11_32 :
    ((List.range (11 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (11 - k')) (valT_11_32 11 k')) = true := by
  decide +kernel

theorem blk0_ok_11_32 :
    checkBlockStep fullLow 11 32 0 (valT_11_32 0) (valT_11_32 1) = true := by
  decide +kernel

theorem blk1_ok_11_32 :
    checkBlockStep fullLow 11 32 1 (valT_11_32 1) (valT_11_32 2) = true := by
  decide +kernel

theorem blk2_ok_11_32 :
    checkBlockStep fullLow 11 32 2 (valT_11_32 2) (valT_11_32 3) = true := by
  decide +kernel

theorem blk3_ok_11_32 :
    checkBlockStep fullLow 11 32 3 (valT_11_32 3) (valT_11_32 4) = true := by
  decide +kernel

theorem blk4_ok_11_32 :
    checkBlockStep fullLow 11 32 4 (valT_11_32 4) (valT_11_32 5) = true := by
  decide +kernel

theorem blk5_ok_11_32 :
    checkBlockStep fullLow 11 32 5 (valT_11_32 5) (valT_11_32 6) = true := by
  decide +kernel

theorem blk6_ok_11_32 :
    checkBlockStep fullLow 11 32 6 (valT_11_32 6) (valT_11_32 7) = true := by
  decide +kernel

theorem blk7_ok_11_32 :
    checkBlockStep fullLow 11 32 7 (valT_11_32 7) (valT_11_32 8) = true := by
  decide +kernel

theorem blk8_ok_11_32 :
    checkBlockStep fullLow 11 32 8 (valT_11_32 8) (valT_11_32 9) = true := by
  decide +kernel

theorem blk9_ok_11_32 :
    checkBlockStep fullLow 11 32 9 (valT_11_32 9) (valT_11_32 10) = true := by
  decide +kernel

theorem blk10_ok_11_32 :
    checkBlockStep fullLow 11 32 10 (valT_11_32 10) (valT_11_32 11) = true := by
  decide +kernel

theorem blk_all_ok_11_32 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 11 32 b (valT_11_32 b) (valT_11_32 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_11_32
  · exact blk1_ok_11_32
  · exact blk2_ok_11_32
  · exact blk3_ok_11_32
  · exact blk4_ok_11_32
  · exact blk5_ok_11_32
  · exact blk6_ok_11_32
  · exact blk7_ok_11_32
  · exact blk8_ok_11_32
  · exact blk9_ok_11_32
  · exact blk10_ok_11_32

theorem root_ok_11_32 :
    ((List.range (11 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_11_32 0 k') (Cell11_32.scalar0_11_32 k') else true) = true := by
  decide +kernel

theorem rad_ok_11_32 :
    checkCellRadii fullLow 11 32 valT_11_32 Cell11_32.rad11_32 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(11, 32)`. -/
theorem cellScalar_ok_11_32 :
    checkCellScalar fullLow 11 32 valT_11_32 Cell11_32.scalar0_11_32 Cell11_32.rad11_32 = true :=
  cellScalar_of_parts seed_ok_11_32 blk_all_ok_11_32 root_ok_11_32 rad_ok_11_32

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell11_32.rad11_32` for Product cell `(11, 32)`. -/
theorem fullRadius_11_32 {b : ℕ} (hb : b < 11)
    (s : Fin 11 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 32 b s (111 / 100)
      (fun i => (valT_11_32 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell11_32.rad11_32 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 11 ≤ 28)
    cellScalar_ok_11_32 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(11, 32)` (`k = 1`, `i = 10`). -/
theorem scalarRootBound_11_32 :
    CellCommon.ScalarRootBound (1 : Fin 3)
      (fun j : Fin 11 => nuLawProd (1 : Fin 3) 11 (j.val + 1))
      (fun _ => Reentry.ZProd (1 : Fin 3) 11)
      Cell11_32.L11_32 :=
  scalarRootBound_of_cellScalar (k := (1 : Fin 3)) (Or.inr rfl)
    (by norm_num : 11 ≤ 28) Cell11_32.V11_32 fullLow_template_le
    (cellScalar_ok_11_32 :
      checkCellScalar fullLow 11 (Event.width (1 : Fin 3))
        valT_11_32 Cell11_32.scalar0_11_32 Cell11_32.rad11_32 = true)

end

#print axioms seed_ok_11_32
#print axioms blk0_ok_11_32
#print axioms blk1_ok_11_32
#print axioms blk2_ok_11_32
#print axioms blk3_ok_11_32
#print axioms blk4_ok_11_32
#print axioms blk5_ok_11_32
#print axioms blk6_ok_11_32
#print axioms blk7_ok_11_32
#print axioms blk8_ok_11_32
#print axioms blk9_ok_11_32
#print axioms blk10_ok_11_32
#print axioms blk_all_ok_11_32
#print axioms root_ok_11_32
#print axioms rad_ok_11_32
#print axioms cellScalar_ok_11_32
#print axioms fullRadius_11_32
#print axioms scalarRootBound_11_32
end Uniform2754.ChainDetailed.Product
