import Uniform2752FinalPProductFullLowDefs
import Uniform2752FinalPProductCell26_16Defs

-- W20 scalar measurement v1 ScalarPiece26_16
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `26_16`. -/
def valT_26_16 (b k' : ℕ) : ℕ :=
  if natLeBool (b + 1) 12 then
    if natLeBool 6 b then
      if natLeBool 9 b then
        if natLeBool 10 b then
          if natLeBool 11 b then
            if natLeBool (k' + 1) 27 then
              if natLeBool 13 k' then
                if natLeBool 20 k' then
                  if natLeBool 23 k' then
                    if natLeBool 25 k' then
                      if natLeBool 26 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      if natLeBool 24 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 21 k' then
                      if natLeBool 22 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                else
                  if natLeBool 16 k' then
                    if natLeBool 18 k' then
                      if natLeBool 19 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      if natLeBool 17 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 14 k' then
                      if natLeBool 15 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
              else
                if natLeBool 6 k' then
                  if natLeBool 9 k' then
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
                      0x33cb23b3e6297c213907c9fd0001f893778074a4d00f036ded1e33f568304
                  else
                    if natLeBool 1 k' then
                      if natLeBool 2 k' then
                        0x13e948315ccc2bb56fe436a0224b940f787456e4850a9ea63a44c21d91ed6
                      else
                        0xf66e42e6b76362975999907646ac91c1aae6f4b6f4cc18f9524242a585a
                    else
                      0xeeb4b6d8ad88b720955d07bea97f22a16377f6ce59cd7cf024772274fa
            else 0
          else
            if natLeBool (k' + 1) 27 then
              if natLeBool 13 k' then
                if natLeBool 20 k' then
                  if natLeBool 23 k' then
                    if natLeBool 25 k' then
                      if natLeBool 26 k' then
                        0xd5139a70757bcfd842250064ee7698d28779e1f9adad8ae1bbadc751ce319a
                      else
                        0xa0761fb9c269af9f15ffb22195fa0f6e6c321379ed610f906680c2f32b20d4
                    else
                      if natLeBool 24 k' then
                        0x78573932b24b5735aa89e861515e374e5ab1df4debeb4ff59d18f9efc8a951
                      else
                        0x59da4bd24efc750e037595c4eec37e7198ed634b808b5e4c345afae0a76465
                  else
                    if natLeBool 21 k' then
                      if natLeBool 22 k' then
                        0x42c51091d1621ddd62a0de957fdbe4f6356150cd0d123ee5ffc16bca9cab6a
                      else
                        0x315cad2dd71241dd2ee626fd4df0e3c4c428d51f4b6d4504654f390de98fa8
                    else
                      0x244a1b26eff7ce5c9ba60a05ba1f4ffec4727e9a7696b372e48074b348ce30
                else
                  if natLeBool 16 k' then
                    if natLeBool 18 k' then
                      if natLeBool 19 k' then
                        0x1a845ebfc36941ffdfe3e0962b5a47a2ee38960ee9b90dcc7e7f9bf1788086
                      else
                        0x133f5c3a7c946bc163d7544781a66ca3e870b987af493b56d643db663cf0cf
                    else
                      if natLeBool 17 k' then
                        0xdde5710b0233f94655ced6e0bb9489117fa7e5f51fe9a06244fc1fc94f4b3
                      else
                        0x9e958395400deed12d908872c0e897d7ceefc1108c6f7818ca98558657066
                  else
                    if natLeBool 14 k' then
                      if natLeBool 15 k' then
                        0x704e0225e6818067189bbf271dd72d4661f4a459e9bf0ad4d662544ce281e
                      else
                        0x4eb68b68e792b3624e8f156b43786ebdfcd69be5d1727e32358e742d28d43
                    else
                      0x368552593a64387183c850b305780c3bf9e4ea472da46e60dbe50886619c9
              else
                if natLeBool 6 k' then
                  if natLeBool 9 k' then
                    if natLeBool 11 k' then
                      if natLeBool 12 k' then
                        0x254016b4cb94b9c6de95480757aeeafb8635908aac94ea82c5256933e8ca4
                      else
                        0x190b3c2d6bc78c3780c5a53a71b1d368613d26ff36b446cb9bfad588fdd69
                    else
                      if natLeBool 10 k' then
                        0x1083f1aab1685ddfe343327d75b31b509143e574f6398216b1c184fd13052
                      else
                        0xaa2fe721631a433fc64b2cf92b36b64986885a14cbfe18e05551b51bc5a1
                  else
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x6a64df4add3797b0ad4772b27d137bcaab2950238fda504d608c363d3cd0
                      else
                        0x3ffbb32cc73d7923674a54ed9631f2d63fdeead5d6f3f97ffa5c9b45f3d7
                    else
                      0x247efd3b61d589fc3848ddea4c726e3e9da43bf8e3e8b0983893316d6467
                else
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      if natLeBool 5 k' then
                        0x1346e586ed43e3a440810964a8d04cb3f73e6c648e655a36a37439ce6935
                      else
                        0x90173fa9a3196050bf81382bcd261d44664e941e993839e0d73ac6a28f5
                    else
                      0x35abf267874500bc7a62230a97708238c1668d3a16a5e57e3256139e09a
                  else
                    if natLeBool 1 k' then
                      if natLeBool 2 k' then
                        0xbd29f5a22763e1df5dd994d1320c751ded4b5c0904a44aca223f9449c2
                      else
                        0x83c169a1776d3cd076b965ed7d827abe6719041aae1f3b87ab61474c6
                    else
                      0x52c34a5dcbaff68b00c7407e00b18a3fb73c4ede718a310b7ec8d55
            else 0
        else
          if natLeBool (k' + 1) 27 then
            if natLeBool 13 k' then
              if natLeBool 20 k' then
                if natLeBool 23 k' then
                  if natLeBool 25 k' then
                    if natLeBool 26 k' then
                      0xa8ce0e2cacf0bf9881fe88a2b1981dc7a7dea41ad2b059cfd97f2e2fb454
                    else
                      0x7df23cef1616c25178b8d240298894f86f48f5d04ad49a314251f2d28d01
                  else
                    if natLeBool 24 k' then
                      0x5d9d47344e53c67b9579f45048b99ecc20d856007848deac8cff7d43259a
                    else
                      0x454bff555c94876470aa5d7a92fe5187289eaf648ec596410bcb77103ee4
                else
                  if natLeBool 21 k' then
                    if natLeBool 22 k' then
                      0x3311023fb91cf93eeee9599464d99e6d06f4a4718c924b958d92a165ac2c
                    else
                      0x25728d039313d578a176e39e43addc7bc9e10ea202031c6089a563fca7ee
                  else
                    0x1b4ffa3b15c204e418b82f7ef44283259c95db5055a41dfa94b2d9ed4e1c
              else
                if natLeBool 16 k' then
                  if natLeBool 18 k' then
                    if natLeBool 19 k' then
                      0x13cd36c6e29d4ccc7ac790aa1b7a20e8d7f2f63e186c579c4c05cf6f8313
                    else
                      0xe42db90793a68ddcd06b9291051ccf7d3933e2749514b5d7397d6be117f
                  else
                    if natLeBool 17 k' then
                      0xa31e3ee84dcd538875d5559c43010d10d0c5feac57819a30766695eedc3
                    else
                      0x73a323c3a2a73a192bad5f1f6307f0e1d2d1b9ecc87c5f45ad1795e05d7
                else
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      0x513419d4f6f1ae5e6963640f4f2eaad00d8fc300c0b4d571f7c65860048
                    else
                      0x3868773f2ea57036c5fdd467da3503011e9b5ca53dbd155b1498697ad00
                  else
                    0x26b22dbb0b15c7a2ad1a44d708483eec8d03eca60cce70ce250cb86fb90
            else
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      0x1a28e366beab6523e117fc9b8f830ea132de76f928454c02851bfbe6241
                    else
                      0x11617cf61de8aa2672d74ca692330155d33a8e1fdd2c5b829ea164d9c91
                  else
                    if natLeBool 10 k' then
                      0xb4f3d3f2533026544dbe582ca92c3035632d2af3c19ddbdc57b963419c
                    else
                      0x72c4328b2420221ce309a723c0d8b240c3017e772ac2807c22d99f743a
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x467af9414448efed14a8517268063903b21404c008f4829a3a28554af8
                    else
                      0x2982105596b1594d5413415e9f8a27e068636e593ba83ce0f1a6e9c474
                  else
                    0x17180f1a65201e2da06bcb8a28f21ee20e3d925f71c6b6614d200cc8a0
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0xbd5bf16dc92596a3a61ca8ec39838ad5c82fc492c163b717d1148d632
                    else
                      0x552df4e85bf5c3df7aa008c2f76571f0e2f8b691062af5f366e56b3d2
                  else
                    0x1e2f3820251007eb3afc73d0b7f819f257e321e7912178a70ffcd6611
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x62ee71d82d0ada5b0721dce7866f00bde047c1ef0bf63a05d7f209a9
                    else
                      0x382c40859bac1944740c230b2e2e841e84c4a32f91361ef137bf919
                  else
                    0x2b4e4019648f1078c727b667fd6fce6d9d1750952ec75f96f10e1
          else 0
      else
        if natLeBool 7 b then
          if natLeBool 8 b then
            if natLeBool (k' + 1) 27 then
              if natLeBool 13 k' then
                if natLeBool 20 k' then
                  if natLeBool 23 k' then
                    if natLeBool 25 k' then
                      if natLeBool 26 k' then
                        0x611058eb08ae6ba20d01ae605dbdf334127897f684c6ee3ad36a10210c
                      else
                        0x483052cdaabac523756e1a41876223680557e1a629eaa4fe7fc96e2558
                    else
                      if natLeBool 24 k' then
                        0x357b28d3352f259b37d2f8946d2ce72d9f0eb2850722f2b47a7dad2ecc
                      else
                        0x2774812879ba962abffc99da02ae321732c7fad4762b71e282dc2d4873
                  else
                    if natLeBool 21 k' then
                      if natLeBool 22 k' then
                        0x1cf96679e1eb3138e65920cde1474b0ce4906f9862bce99246f0b35ac6
                      else
                        0x152bb5c589d39f94c05cb447ed04c21731217f71877a53d448da5fe9fc
                    else
                      0xf623258152111982648aae2268531bc4e1bb00ecec1f986037ce70264
                else
                  if natLeBool 16 k' then
                    if natLeBool 18 k' then
                      if natLeBool 19 k' then
                        0xb1c371ec2bbf3438463ad415974ad13e1f20f8f49fc88079395c8bbd1
                      else
                        0x7f8369de56fd89160d152ea384802257fab8701109d9381a2bbd287aa
                    else
                      if natLeBool 17 k' then
                        0x5ac6861b4f3b5c6b3ef32e41719fdfa888439cd69d43b8cf488cb4eda
                      else
                        0x401265e10a82f61a14e6ef59cd58d352673668dba7dfbcd05ee8abb5f
                  else
                    if natLeBool 14 k' then
                      if natLeBool 15 k' then
                        0x2cc988a576baa305058ad8c9080b718ea9bb01aed7832b467de7d6038
                      else
                        0x1ef62c679d9ffa0e8c06b83fafccd15f6e98cf60c74c7e882838e1bde
                    else
                      0x1521a0fa76ff5452df2230154f0a80f24aac02c9f8f110a7934c991a0
              else
                if natLeBool 6 k' then
                  if natLeBool 9 k' then
                    if natLeBool 11 k' then
                      if natLeBool 12 k' then
                        0xe35346d2f1f04d04d49f89831b0695b1301d0395d70a727a3df46066
                      else
                        0x96281a376cd823781e00a6c1eecd51c3338ec3fa13659843ba85342b
                    else
                      if natLeBool 10 k' then
                        0x6116a8a648d41534afb80d946cd23ff4ec1725e2938a0c3844db3dfc
                      else
                        0x3d26b223321e8e268ad0fcc1dc9719d3733b3432617b40ece9e2fc7d
                  else
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x254401fee8f6c2ad58b676dc5e041e3c08483b766783e9f3128cfa90
                      else
                        0x15c1826c104e7a06d1846101cb47b92afe00abbf8938f7a4b3d33259
                    else
                      0xbfb56b0b12e0bd82045493f4bde0b801acdb4ad0f6027b5a04fd6e9
                else
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      if natLeBool 5 k' then
                        0x610a22e27b3aa31b4c42922da5ee604b692c712584101779022b89f
                      else
                        0x2af663f369207690a8eb30628921c961bde419f4e87d666750f08a0
                    else
                      0xee2973415f2a8ac6762bb892356c2becc76e9807baeb60309a0577
                  else
                    if natLeBool 1 k' then
                      if natLeBool 2 k' then
                        0x2f17a06e44a29548cbf693bfaa3451deb71075bcf04b5895e85f41
                      else
                        0x1a7b2ac27e9b16c04a1097c3a2a4e6e9cb30c1af94a51a5f3837c
                    else
                      0x14c9113042fe56107e2270aed63035e09cb5297f926b1e028fc
            else 0
          else
            if natLeBool (k' + 1) 27 then
              if natLeBool 13 k' then
                if natLeBool 20 k' then
                  if natLeBool 23 k' then
                    if natLeBool 25 k' then
                      if natLeBool 26 k' then
                        0x304e5b874a705e16fd391d06920e21652f0417cff28daea2eaca240e
                      else
                        0x23df4a957836b3ed7851ca111507be2c0dd37b5b62465552a83351a0
                    else
                      if natLeBool 24 k' then
                        0x1a88daa6f231ef986a72df9609c2486be0625f42c17be41e059ff3f1
                      else
                        0x138b49bf2a4711db4f2d555635605d40e109cc3bf14c05e3ecb025bf
                  else
                    if natLeBool 21 k' then
                      if natLeBool 22 k' then
                        0xe5416a8a2841ddd0e71e68b0f1c8aa820db19286771df705195c0ac
                      else
                        0xa738c986aae4549cd37bb9aad947723d0541beb9d032f9d93f761c7
                    else
                      0x794adf2fcf506b6241c5f930b8fbd5a7debf591ea241d2383962db6
                else
                  if natLeBool 16 k' then
                    if natLeBool 18 k' then
                      if natLeBool 19 k' then
                        0x576f69dec680e3169b9a3a41cdd994f8bff22a3e9d7f59627e99da9
                      else
                        0x3e98c27e4afb86cbdd5387f1058c5de7237389877bc332232f39400
                    else
                      if natLeBool 17 k' then
                        0x2c7896e04ba3e7349dda94ca38eeb2194d689e3962019ff48b17758
                      else
                        0x1f525a93f7da0d8773d3ad14f49a20cd78ad49b4a968de3661e8ace
                  else
                    if natLeBool 14 k' then
                      if natLeBool 15 k' then
                        0x15d85123407c76bff4cfac775a02649c262e90b81ac4f42f51b9354
                      else
                        0xf10c6b8f6775a5ec512a16cb765e6aeeced8483293b051d81ccf21
                    else
                      0xa41970b4e00067cd4dde6dd83583fb4f3ec2d106c6457657c2a364
              else
                if natLeBool 6 k' then
                  if natLeBool 9 k' then
                    if natLeBool 11 k' then
                      if natLeBool 12 k' then
                        0x6e08e8dba028e59ccd383647c3de7a64584c6f4cad67d98446edd0
                      else
                        0x4878615b12fa9b888b4fcea62b10bd3c454bedecf06eeeb9167d84
                    else
                      if natLeBool 10 k' then
                        0x2eb5a8a8e127c4c3547153bb214a37f1f2978f5a1c8a5b4c0e1942
                      else
                        0x1d5150917843f7175ff61551f087d943350f831ee521d049517a0a
                  else
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x11cbf532b8576af0d2e8ea85018b200d8fb78197261ed9b0707907
                      else
                        0xa57efc7e28e19207266cac1a8892237944c5abb4b8d8afbf8006d
                    else
                      0x5aa982ebac551578464c69db7840caae600f4aeda4db97b5f2d6c
                else
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      if natLeBool 5 k' then
                        0x2d95ff6c0625164e8b321ac738f4f4497a7f45b2d22cdb484cebf
                      else
                        0x13ff57aacb15fb873dd25161b26c6fc522c244c3c55df78bd16d1
                    else
                      0x6d40fcc769f0bd596bed86c7e2a14dff6504366743e4ca0367e3
                  else
                    if natLeBool 1 k' then
                      if natLeBool 2 k' then
                        0x15078eac339cb7e258b0f40d9cf0601ec2e01d36bf6c36309fe4
                      else
                        0xbc834b3239d17593599b2888b49096720a55e5f1a39009366a
                    else
                      0x997368c8dfb2b2690f13a0c15354034b15843a2d72d11fbe
            else 0
        else
          if natLeBool (k' + 1) 27 then
            if natLeBool 13 k' then
              if natLeBool 20 k' then
                if natLeBool 23 k' then
                  if natLeBool 25 k' then
                    if natLeBool 26 k' then
                      0x164e3208dd8c20e86d2e54c69446936a7df2b45d293ade0fd73e68
                    else
                      0x108cab964d19ea29c4080dc23b61caf6c11e33b1d9836e1ab9be3a
                  else
                    if natLeBool 24 k' then
                      0xc3b014e38a6c14b394a6da86a847df7a088b0b96ac401cb4ab07b
                    else
                      0x8fffc0554c12e77c0a9e4552b1b8ebcb6a77bf4c41f576eb2f306
                else
                  if natLeBool 21 k' then
                    if natLeBool 22 k' then
                      0x6977f383b27aee31a1ba24b6de2a28ab393cfa302ca9057866c54
                    else
                      0x4cda613fd265294ff191e87978011357e994bbe9732d4d325b816
                  else
                    0x37afce1f5f333d2aaf6b729ab3df4d63aa94b2396706f1cbe730e
              else
                if natLeBool 16 k' then
                  if natLeBool 18 k' then
                    if natLeBool 19 k' then
                      0x28197341f190e342ea8afeee3503e4a8a1a078f05b2ff3794a094
                    else
                      0x1cad13aba09d9e2e8ef86f58566e68cc828a0eeb6d6b4d2541a14
                  else
                    if natLeBool 17 k' then
                      0x14595a78dfdfdb5b8fb2a8baa3b28460f9595eb52f20cdd8d8fc8
                    else
                      0xe50a177953a501d8d5b0fa2c81ef4a5d1fc81f208ac95052390c
                else
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      0x9f8aadb45434b33e746d1752a9660b2069a35cca45dc482c648e
                    else
                      0x6de2c56928ce113f14afc3d34bd4954bf77cc0f932565fbbc52a
                  else
                    0x4ab4b047502bb5d56bced82a12eeb337767b657fe9060f7b4fa2
            else
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      0x3205a3e2a0a1fc08fae37f6d39bbff98726c13a1bdfb05695255
                    else
                      0x20e56e8450470d52d6e2eca4426f1ce4bd0526ec41768e6441a0
                  else
                    if natLeBool 10 k' then
                      0x152b763258a623ef5806eaed848d19e6c0673265195a1ac69082
                    else
                      0xd44011f5351104d1216263bf526c475e014075f46cc437de339
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0x809edc43134a7f35ebf3b45ed65b9a029b3aa6b3d75435292c5
                    else
                      0x4a9e5a253ee9770ea9d862ead5a84ed921329c4dcf245b7a159
                  else
                    0x28cc7002530f3046f0942da47a770c8e707563e1773bd44ce57
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0x1478beac8df2fb6cba322526f880525ba70cb88b67eca6269c4
                    else
                      0x8f5eb5b238704efe5677892622b94c004f499c80c790a120cd
                  else
                    0x30d82182e372cf2b978be187b73746b547eb1d0597c9563e81
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x9628f8d9c905f37896d2187f4c537782949f496994c992a63
                    else
                      0x542c9ce94e5dba474f7859e8e7956c0a451a25a95fdb99ae
                  else
                    0x448c994bcfe6241ec9590202e15e4b807e157108d73d5a
          else 0
    else
      if natLeBool 3 b then
        if natLeBool 4 b then
          if natLeBool 5 b then
            if natLeBool (k' + 1) 27 then
              if natLeBool 13 k' then
                if natLeBool 20 k' then
                  if natLeBool 23 k' then
                    if natLeBool 25 k' then
                      if natLeBool 26 k' then
                        0x9fd3e3284f18473856abde189774f8107f314c717d199488aed
                      else
                        0x76914c94cf1b43aa6c536d661b998523127fef26540106f06aa
                    else
                      if natLeBool 24 k' then
                        0x579cbf4609c7a15d0663fa5fae9aed157d3381bc55080e162e4
                      else
                        0x4076269b813129509047befd5c84eb6b6837699f26439042dcf
                  else
                    if natLeBool 21 k' then
                      if natLeBool 22 k' then
                        0x2f34e9c4f40e3400c7634595e18782de245946812051da0aab1
                      else
                        0x2264d417544964cc4589ab8c466f30016cff7032adc15164785
                    else
                      0x18eaf8ae5902b91d58ad440c0e17a5bcbb851f821690f36ebe9
                else
                  if natLeBool 16 k' then
                    if natLeBool 18 k' then
                      if natLeBool 19 k' then
                        0x11f0c7e92cace43de8d1d2e41f195bc9636bb6185cd530aeefc
                      else
                        0xcd3f254359e75c0f22551de77493b80bb4c8e644807a06d678
                    else
                      if natLeBool 17 k' then
                        0x91a038b0ac3b350005cdf43f2bb81f02e17d7b48032fb0037d
                      else
                        0x666dd4e942354613e315b222ff82f9201ee68d6ec2046907b8
                  else
                    if natLeBool 14 k' then
                      if natLeBool 15 k' then
                        0x4756b31c9bc30f049966413d8757b6183ec07ce9f706223226
                      else
                        0x3120ccbd5a1823e4cae686e5b01d881c9850f9e2b61a46fdde
                    else
                      0x216519f42e0f4859b6c8a34860d354261dec7ff8d7896134d9
              else
                if natLeBool 6 k' then
                  if natLeBool 9 k' then
                    if natLeBool 11 k' then
                      if natLeBool 12 k' then
                        0x165b8aad7bf66b9e0d8decbc83245c187521be323930914e04
                      else
                        0xeb374d3699b105657ccf35df882f046b4fb79f4af78695238
                    else
                      if natLeBool 10 k' then
                        0x9758e547733b591af7444b49347f2e382626b6e27bef3e773
                      else
                        0x5ed345ef3a04ee2dc3198b011bbaf94e45428496e00b4b73e
                  else
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x39745a99694f13b5f935d360138e4d049aa445c7b8b6988b2
                      else
                        0x2153c489471974aad99f035026b1067fd9a284bb36e1891c5
                    else
                      0x123831f4d855d22ac601e7b14b075fb9fa79d13c2e9302d09
                else
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      if natLeBool 5 k' then
                        0x9240e3cf1a889c7f1905081ed518fc8bedae29470162eb8a
                      else
                        0x40022b7df74b4f92ec20e3d90e391962c28d0e4342b3021b
                    else
                      0x15ce0855b9a398944f03069073f9d64b3d8fe29cbd5f4243
                  else
                    if natLeBool 1 k' then
                      if natLeBool 2 k' then
                        0x4308b85c4c4c7916edb275eaeb5785c9359ef93ce4b2c2e
                      else
                        0x2594316f1b4bf4cf091ff1a174549e4ed42aa003a92548
                    else
                      0x1e9a4020ea8d53a8f1795beb8b7007230afc3d8cb7c8
            else 0
          else
            if natLeBool (k' + 1) 27 then
              if natLeBool 13 k' then
                if natLeBool 20 k' then
                  if natLeBool 23 k' then
                    if natLeBool 25 k' then
                      if natLeBool 26 k' then
                        0x475b38f29245ba679c26e027d4db08bf9ce90597aa8d112e3
                      else
                        0x34ef83c63e991435d9c19f744ad57e3639c8f4002abcb764d
                    else
                      if natLeBool 24 k' then
                        0x271d8f2d613f918a174285861dc48c98eadd060dcf59a84a7
                      else
                        0x1cc797f6a45aa9967d1b326fc787a11da7637bbd1bb44e85f
                  else
                    if natLeBool 21 k' then
                      if natLeBool 22 k' then
                        0x15137c04a42a017ba96994fefd07dd64f4e4b55bb0f8e890e
                      else
                        0xf5b0f99094e9f8ff66f381e2a15753964d44939470d4b4c2
                    else
                      0xb2002d748b089eb2d3015b37412c55ae45e8a46004f1d77b
                else
                  if natLeBool 16 k' then
                    if natLeBool 18 k' then
                      if natLeBool 19 k' then
                        0x8028b461ba2296984608dd90eafcde1696e3b5febed786c1
                      else
                        0x5ba322f8ceed61bf46deae48871fa8e4dedd6b3ea09262e3
                    else
                      if natLeBool 17 k' then
                        0x4104c013ca531a010a2a16085a90208e615c7cc042135784
                      else
                        0x2dbb859204dc8a1068d347db503f1ae9a162036904226fd1
                  else
                    if natLeBool 14 k' then
                      if natLeBool 15 k' then
                        0x1fd9fea12fb840769bc877b643aa01bf80140e0e2ab80b4d
                      else
                        0x15ef626e28177b5346bcf3c610af55321e796addef3eeac3
                    else
                      0xee91b1e3b285df948b5ccdd09d00f94074f97c3f3234e55
              else
                if natLeBool 6 k' then
                  if natLeBool 9 k' then
                    if natLeBool 11 k' then
                      if natLeBool 12 k' then
                        0x9fb8b9633147ca362ba3c49c2822f1bdd12df8bcf99f2d7
                      else
                        0x690650c75bede3b32ea089b0505bbad626de1444566e1cc
                    else
                      if natLeBool 10 k' then
                        0x4393fa1975932d0eb0544bf2017775b64eb413b9cc800ab
                      else
                        0x2a57579547fba83a0859e1369003c41aa42505b36662619
                  else
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x19a7aee1a478559ba468d12baf99c13708bafb6161e2c26
                      else
                        0xee1c4d5bec141dfaaf44cac9c2f11bdaf80089404573e3
                    else
                      0x822d108a520f5fba805c8eddc6c7486eb4d686173ab870
                else
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      if natLeBool 5 k' then
                        0x4150286287ed4ff945118634d8882cdbf3a4d7944928c7
                      else
                        0x1c9625aa4837fcacda19dbec5fca961798fba17e6b7a6a
                    else
                      0x9bd41309e4d4f08e6da2751ac625457b06084ccf3d065
                  else
                    if natLeBool 1 k' then
                      if natLeBool 2 k' then
                        0x1df2e342228cffd1c6dbb872727fd93c1711682b77579
                      else
                        0x10ccee2b813a42362e384e0cb428f5bb3c6b2d42fd38
                    else
                      0xdaa33a93b266d67d280f8466c65afdb9620d92970
            else 0
        else
          if natLeBool (k' + 1) 27 then
            if natLeBool 13 k' then
              if natLeBool 20 k' then
                if natLeBool 23 k' then
                  if natLeBool 25 k' then
                    if natLeBool 26 k' then
                      0x1fded81e980ffdeb92138c96dfba46fa5915ba14ab11c78
                    else
                      0x17a5853ce052ab7b241b0406c9c9feb4580f0ba5599892d
                  else
                    if natLeBool 24 k' then
                      0x1179c5a530c3f2db65b62048a92d8b0f2e433967fde9866
                    else
                      0xcdc2262374d2605837b99a78ffa47c0372d9b27adb1a70
                else
                  if natLeBool 21 k' then
                    if natLeBool 22 k' then
                      0x96b4b72cf0ff30f643426112b72992f8d2258871c34c25
                    else
                      0x6dd1c79071dd08c1f2f85d3f849aef9c99ea913cf6d76e
                  else
                    0x4f937bc3253be3adbc184915ce4a31c1736a05cc6ccfe3
              else
                if natLeBool 16 k' then
                  if natLeBool 18 k' then
                    if natLeBool 19 k' then
                      0x394dc91e9c8b3e84fb6ebf91773d9638261e95056cadcd
                    else
                      0x28fb253520e33c02e9c1eb04fe0f21d5d7e678a853d58c
                  else
                    if natLeBool 17 k' then
                      0x1d150b4f033fc31f5bab5dbc4b8ff1c54fb184ac126988
                    else
                      0x1475a99b97f6dab1280a2c9fcafb6c10a0dcebd8cba698
                else
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      0xe40a0be0c639cf31fff6f5119373dde3a44018e28b667
                    else
                      0x9d137c9315510017335f131542298586caa9d156143de
                  else
                    0x6acc3ca3ad72a2380e3b4c830636fab8802a5e1b5009c
            else
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      0x4784a71fb06a35706ba1b432f194216733736336afb6a
                    else
                      0x2f09fc13f57687ed0480519cb3d0de6119af4d84e615f
                  else
                    if natLeBool 10 k' then
                      0x1e46a611ccfab1a6dab20be02099ffaf7c53147b0ef05
                    else
                      0x12f9c48926f9aa3becc751b5508881dfa2a9ec3213b2b
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0xb807a9f12e8617634845d0ba62715871838c50e2abd4
                    else
                      0x6acc8f51de80824bb7fc516494e82c512b3d631cfa18
                  else
                    0x3a6b636d58bcc9d71d7d64cdedee2b2c6210dd7e8e34
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0x1d54f55dc79fd6ba95408b7beabf566da5d21a40e8b0
                    else
                      0xcd9f8a2da186444e32b1012f99814d0170051a6bbfb
                  else
                    0x462d765f5c324f53d6c6744b1b9dd8d351868f89021
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0xd89c874cb6589c27cb65317e2fa9f14d040929bb6e
                    else
                      0x7aeaeb6e9ee73e1b9b3d4aee9188a159ea6c2d473
                  else
                    0x62087db88c10919118f4ac719920624c97f3438
          else 0
      else
        if natLeBool 1 b then
          if natLeBool 2 b then
            if natLeBool (k' + 1) 27 then
              if natLeBool 13 k' then
                if natLeBool 20 k' then
                  if natLeBool 23 k' then
                    if natLeBool 25 k' then
                      if natLeBool 26 k' then
                        0xe5809f478d777b46e19ef56a48ef885480f631324c81
                      else
                        0xaa53a694470ecb621a73dc36aaf9ade43fd3f3cbe841
                    else
                      if natLeBool 24 k' then
                        0x7de98eaa13b3f04332de2b1c550cdad5dccd3423ea8a
                      else
                        0x5cae944e0493ab58d121166da4c46dee9d10122203c3
                  else
                    if natLeBool 21 k' then
                      if natLeBool 22 k' then
                        0x43e76a6535eedb2a61b6b89a89622826fe03697a68b6
                      else
                        0x317f247f179220391caaa29faca3a5f8bdec51973831
                    else
                      0x23e082064cb8d62ab8fdc94235dff22134a9edf71b18
                else
                  if natLeBool 16 k' then
                    if natLeBool 18 k' then
                      if natLeBool 19 k' then
                        0x19d80ecf62ece1c7e8895df6d413b74fa01ced6c3a65
                      else
                        0x127d1d620ed697ae1d4d002700bf31d9184339003b5d
                    else
                      if natLeBool 17 k' then
                        0xd200fb0c5850a025b020dcec0a00aeaa5bed9025b24
                      else
                        0x93cbabbc27695dac18a7ce59e13685b7d2c4624ee7e
                  else
                    if natLeBool 14 k' then
                      if natLeBool 15 k' then
                        0x66ff626e6f9ba4526da3fdcc12e8aa38aafed7206d4
                      else
                        0x46f9e4168e58248d13c765a298407d3c4a7768d2f33
                    else
                      0x30478a9d04ede83aab2c8844d9f2394199d35355a68
              else
                if natLeBool 6 k' then
                  if natLeBool 9 k' then
                    if natLeBool 11 k' then
                      if natLeBool 12 k' then
                        0x2058c2ab4388f48e1fb325c8bbb55bbd1559c5acf21
                      else
                        0x15495a978c7e9b2de852330646957ac9326af2e15c7
                    else
                      if natLeBool 10 k' then
                        0xdb579cf9d1d0ad930957cb59e8db3066d44909fa90
                      else
                        0x8990bbec2452625c54a25cd2be497463aec38765e3
                  else
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x53726299ac4f264a15e058d54d63bb4b25b297259c
                      else
                        0x30785854a9b9bec12824efee95f2ef8e56b05b3af8
                    else
                      0x1a8ab78be718d14f2dde63780baa6c956157e95c55
                else
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      if natLeBool 5 k' then
                        0xd584202975c773f2f21b84e3a5db841d11612b9ca
                      else
                        0x5dba7f53f00eb0e6236d477f382bec10259f846f6
                    else
                      0x2015eff090d8223734ed28d2381f606f8fdfb71fc
                  else
                    if natLeBool 1 k' then
                      if natLeBool 2 k' then
                        0x639fc61b223957fee31885ad84a47c4500a8e8dc
                      else
                        0x394ad5fb3da99836d71d7867879e4fdf272bf9a
                    else
                      0x2cb08266affcfd6958e54ba530aee0b9e2ac0
            else 0
          else
            if natLeBool (k' + 1) 27 then
              if natLeBool 13 k' then
                if natLeBool 20 k' then
                  if natLeBool 23 k' then
                    if natLeBool 25 k' then
                      if natLeBool 26 k' then
                        0x690ba61a4d6fe5a32e3b73acd35668c76551c4130c
                      else
                        0x4dbba6fde6f09d30714bb29b223374b9be2b83e05d
                    else
                      if natLeBool 24 k' then
                        0x394b9a8c809d1e824ca458a784f0889b61fc4f9a5a
                      else
                        0x2a0ce3009d7c73088a32218eee6a31dfff04fda446
                  else
                    if natLeBool 21 k' then
                      if natLeBool 22 k' then
                        0x1eb7b3dd17e60106c0b32f9699534d1d6ed03ea700
                      else
                        0x165307ba697060b5f3b425a175487f34499bb7b9a8
                    else
                      0x10221b47ed68abba7a539cd8ad4cd720517d85d1bf
                else
                  if natLeBool 16 k' then
                    if natLeBool 18 k' then
                      if natLeBool 19 k' then
                        0xb962e00078383cb9d9bd52e968b1b0b50aa0a409b
                      else
                        0x8439051fb3f6db41ec6e2264b13842d4c8d1b329f
                    else
                      if natLeBool 17 k' then
                        0x5d93e9292a0a08798f3ecb82db607ec703a6440e5
                      else
                        0x41a734acb614f9c44e6d1b1b0b05720ee0f0aead8
                  else
                    if natLeBool 14 k' then
                      if natLeBool 15 k' then
                        0x2d9bd2950a85b4302e49ceb0af7a25dd7fec939a1
                      else
                        0x1f53f0b413e04844104d91d4b5e71b96b4b989fbb
                    else
                      0x153d4e86310f0c499e3beaf3dcb65b5145ab7dc90
              else
                if natLeBool 6 k' then
                  if natLeBool 9 k' then
                    if natLeBool 11 k' then
                      if natLeBool 12 k' then
                        0xe2e8386161c347190c1e884df777d4a21ce61f89
                      else
                        0x94caa409bc4cefc84c167ec1a95684380babacc2
                    else
                      if natLeBool 10 k' then
                        0x5f77504bb80fb23cef6c133c015326ddaa546f8e
                      else
                        0x3ba26688efe43d5b5bc80eef8fb273b8b57a6c61
                  else
                    if natLeBool 7 k' then
                      if natLeBool 8 k' then
                        0x2404298b04868ea3833b27ce0538c8e3ffea29a4
                      else
                        0x14d14856395addcf2cc51c4412d45096007a6042
                    else
                      0xb5583161f50fd825e6e79987a706cdd672686cf
                else
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      if natLeBool 5 k' then
                        0x5a854cf1f32916153f6259c42a756648be297fc
                      else
                        0x2755872808291574f20371979d9d6067d971727
                    else
                      0xd3906abba87e51808073f835b7b27f1a0c236b
                  else
                    if natLeBool 1 k' then
                      if natLeBool 2 k' then
                        0x26d8842650a797003b30b8604a4aa963a654e6
                      else
                        0x9281e8e95cd4454e1f03ffbe03184758ab05
                    else
                      0x0
            else 0
        else
          if natLeBool (k' + 1) 27 then
            if natLeBool 13 k' then
              if natLeBool 20 k' then
                if natLeBool 23 k' then
                  if natLeBool 25 k' then
                    if natLeBool 26 k' then
                      0x2b38fbfb058f0c2441956f2d38ecf88f29d22487
                    else
                      0x1fdfd42229d6a18a29a3682509b6a255f3b57af6
                  else
                    if natLeBool 24 k' then
                      0x1768a0413531c641236d733d241a12beb06b3729
                    else
                      0x111d463db7b4bba740aa58f416ca2fd85150d086
                else
                  if natLeBool 21 k' then
                    if natLeBool 22 k' then
                      0xc737fed9d39cee88452db920d2379df7fe8f777
                    else
                      0x90287fc43ce081c0640987b1383f49fb3d05e45
                  else
                    0x67b2a17efc1b9bec5321fa5ac1f8aaaa605487b
              else
                if natLeBool 16 k' then
                  if natLeBool 18 k' then
                    if natLeBool 19 k' then
                      0x4a1ab41f5b08f569261bf4eb18ac649daa82673
                    else
                      0x3491e59a24b035571305b70fc78dd44ebcbde47
                  else
                    if natLeBool 17 k' then
                      0x24fd1496637b721423a2dbcb82dda3e1cf7d375
                    else
                      0x19c92248e715aa9c47aa8d9246df3dc6470bcbe
                else
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      0x11c9a329954dd3bf00d0b12f3dd7e8d1ae3ed0c
                    else
                      0xc1f84a5b21fe3bd0e302a4c2761c3f7d244e4e
                  else
                    0x825cb4e5a0979f6a465ad9965ad5bb7417839d
            else
              if natLeBool 6 k' then
                if natLeBool 9 k' then
                  if natLeBool 11 k' then
                    if natLeBool 12 k' then
                      0x562fa8002534f3ce16ea27da1b032ee5e91e78
                    else
                      0x37e0b37c22c868feac99b116d211c00e69cbee
                  else
                    if natLeBool 10 k' then
                      0x2361946ad5227964f4ba5d8670dd8e84b63eb7
                    else
                      0x15c20a3a860f3e1b4bad77dc12ac62ef374adc
                else
                  if natLeBool 7 k' then
                    if natLeBool 8 k' then
                      0xce4b9dfb46e4d8558a5875bf6558dcb7789ab
                    else
                      0x7470c4e6617b734e2ab66323bb9bc16b68c2d
                  else
                    0x3d76829bf91359eb9ae5b6a4663d65cf76d76
              else
                if natLeBool 3 k' then
                  if natLeBool 4 k' then
                    if natLeBool 5 k' then
                      0x1d64388acbcab07a21b13cc94257121a5f0fa
                    else
                      0xbf6342a41bdde06bd9e5213c187c30d26eda
                  else
                    0x393039be73558eb109073ceab379f95b09d8
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x7ea63288eb00e1622d6495244c599be1b84
                    else
                      0x14f1dc1ffdd68b54c2f76d19698a0c2d12
                  else
                    0x0
          else 0
  else 0

theorem seed_ok_26_16 :
    ((List.range (26 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (26 - k')) (valT_26_16 11 k')) = true := by
  decide +kernel

theorem blk0_ok_26_16 :
    checkBlockStep fullLow 26 16 0 (valT_26_16 0) (valT_26_16 1) = true := by
  decide +kernel
theorem blk1_ok_26_16 :
    checkBlockStep fullLow 26 16 1 (valT_26_16 1) (valT_26_16 2) = true := by
  decide +kernel
theorem blk2_ok_26_16 :
    checkBlockStep fullLow 26 16 2 (valT_26_16 2) (valT_26_16 3) = true := by
  decide +kernel
theorem blk3_ok_26_16 :
    checkBlockStep fullLow 26 16 3 (valT_26_16 3) (valT_26_16 4) = true := by
  decide +kernel
theorem blk4_ok_26_16 :
    checkBlockStep fullLow 26 16 4 (valT_26_16 4) (valT_26_16 5) = true := by
  decide +kernel
theorem blk5_ok_26_16 :
    checkBlockStep fullLow 26 16 5 (valT_26_16 5) (valT_26_16 6) = true := by
  decide +kernel
theorem blk6_ok_26_16 :
    checkBlockStep fullLow 26 16 6 (valT_26_16 6) (valT_26_16 7) = true := by
  decide +kernel
theorem blk7_ok_26_16 :
    checkBlockStep fullLow 26 16 7 (valT_26_16 7) (valT_26_16 8) = true := by
  decide +kernel
theorem blk8_ok_26_16 :
    checkBlockStep fullLow 26 16 8 (valT_26_16 8) (valT_26_16 9) = true := by
  decide +kernel
theorem blk9_ok_26_16 :
    checkBlockStep fullLow 26 16 9 (valT_26_16 9) (valT_26_16 10) = true := by
  decide +kernel
theorem blk10_ok_26_16 :
    checkBlockStep fullLow 26 16 10 (valT_26_16 10) (valT_26_16 11) = true := by
  decide +kernel

theorem blk_all_ok_26_16 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 26 16 b (valT_26_16 b) (valT_26_16 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_26_16
  · exact blk1_ok_26_16
  · exact blk2_ok_26_16
  · exact blk3_ok_26_16
  · exact blk4_ok_26_16
  · exact blk5_ok_26_16
  · exact blk6_ok_26_16
  · exact blk7_ok_26_16
  · exact blk8_ok_26_16
  · exact blk9_ok_26_16
  · exact blk10_ok_26_16

theorem root_ok_26_16 :
    ((List.range (26 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_26_16 0 k') (Cell26_16.scalar0_26_16 k') else true) = true := by
  decide +kernel

theorem rad_ok_26_16 :
    checkCellRadii fullLow 26 16 valT_26_16 Cell26_16.rad26_16 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(26, 16)`. -/
theorem cellScalar_ok_26_16 :
    checkCellScalar fullLow 26 16 valT_26_16 Cell26_16.scalar0_26_16 Cell26_16.rad26_16 = true :=
  cellScalar_of_parts seed_ok_26_16 blk_all_ok_26_16 root_ok_26_16 rad_ok_26_16

#print axioms seed_ok_26_16
#print axioms blk0_ok_26_16
#print axioms blk1_ok_26_16
#print axioms blk2_ok_26_16
#print axioms blk3_ok_26_16
#print axioms blk4_ok_26_16
#print axioms blk5_ok_26_16
#print axioms blk6_ok_26_16
#print axioms blk7_ok_26_16
#print axioms blk8_ok_26_16
#print axioms blk9_ok_26_16
#print axioms blk10_ok_26_16
#print axioms blk_all_ok_26_16
#print axioms root_ok_26_16
#print axioms rad_ok_26_16
#print axioms cellScalar_ok_26_16

end Uniform2754.ChainDetailed.Product
