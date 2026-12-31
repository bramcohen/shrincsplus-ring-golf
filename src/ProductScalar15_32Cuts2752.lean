import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell15_32Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `15_32`. -/
def valT_15_32 (b k' : ℕ) : ℕ :=
  if natLeBool (b + 1) 12 then
    if natLeBool 6 b then
      if natLeBool 9 b then
        if natLeBool 10 b then
          if natLeBool 11 b then
            if natLeBool (k' + 1) 16 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 13 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 9 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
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
                      0x3362c00404d9c50ee8f1dd432e8f312f640b91953267d4232ab706f7e11f5
                    else
                      0x137da3116bad0bf191d283c4e5fa2cb04bda2462fed4a81aa281bd12f2725
                  else
                    if natLeBool 1 k' then
                      0xd0b737e837e4f01296c1adaa303c5254a9f1f900cf4e4f63ba686834f81
                    else
                      0x63c665f0599fd381f1ee8a0e271e8d91f7f04bd41d3118ac1fe0a29123
            else 0
          else
            if natLeBool (k' + 1) 16 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      0x6836c96eaae62df54cd2c81bf80dab8dfecae1eade943f6b105cbbaf578c3
                    else
                      0x48d517450239adf7a37d3c1b6c7f67963998d02b7106b03876f7c5c29dbbb
                  else
                    if natLeBool 13 k' then
                      0x32487e46a9b2e23a77193b4b9840b6892cdf9c9901891bf86a3c25184880d
                    else
                      0x223a272441f6c37fb82a756afa2bc2a639a50b7ba0545106e25827da4bccd
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x16e994acab07ae856570a212de6a42c2c4d27d87ac38c5f598dcdb9bce630
                    else
                      0xf08a9950894545c1cd31d176744faa53a4088d58ee1fa4166750af556031
                  else
                    if natLeBool 9 k' then
                      0x99febbed2bed64652372754d200fbd6a6b0f5c4b56368487f538fef0952a
                    else
                      0x5f933df2f866dceb9a1cd06303342cb0304b4c3fe94d73516fae311cd15d
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x38f5c06d16620086fdd4f69d15f5d5fab9a2496da0774750941ae891a1a8
                    else
                      0x201cf06c11714f529b35fc55d0cc6bf32b827f5465dfebf7653964fe6516
                  else
                    if natLeBool 5 k' then
                      0x10b1ab70beb85fe11382f3d104fbb1da4ae71ad9d425d141e53c54d23be3
                    else
                      0x79dccbb60d7539cadff9840d6fca1e36106ce373439fa051d567cf85eed
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x2b93b97c1fae4d9f1c4ae84ab73d38720cd6bd194d2ac48cd0df0e4fd2f
                    else
                      0x8bed0ef33271dcc33dd0f115e5fc851b944fbe91cd4b277d599f219fc2
                  else
                    if natLeBool 1 k' then
                      0x4790d968bf397a988fa305dec64a0f03658b959c7b6460c2603388e38
                    else
                      0x225d1f2b00faf6b8deaba8aac2c504d01229f944c4b7dbacc7d882d
            else 0
        else
          if natLeBool (k' + 1) 16 then
            if natLeBool 8 k' then
              if natLeBool 12 k' then
                if natLeBool 14 k' then
                  if natLeBool 15 k' then
                    0x3c5a6a3e2e42606848886ed787f1a87bd3fd0e509833535f5aed28f1fa1
                  else
                    0x29a6ba1a33740f34727c7c1746d9665991d37836ca56c01de4c3429e39b
                else
                  if natLeBool 13 k' then
                    0x1c5e92a325eda855a97db35c44a4bba13753038b5c9c67f9b74d2400e3b
                  else
                    0x13073c3dec8b40d305d97d8194282a17e3ddac7eff997a24bb1cb3bf1e1
              else
                if natLeBool 10 k' then
                  if natLeBool 11 k' then
                    0xc884ce918152984367e90aeb323c4c30eff500e0894fccaef19bae2705
                  else
                    0x813297ca12e16cc3acbf0f65ffc29d7dd46775f173822701fb0722992c
                else
                  if natLeBool 9 k' then
                    0x5106dac7aab3e5f18cb6f5de1ce2748f75ea071868e918ecd1b10c91ad
                  else
                    0x311d8c6ff4605df2b19a4a201ef74b79589928fceebd5f87e9c05d284d
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0x1c7aea0bb551c95b2915d28ac4cd458d619cc9e597bf9686c83e7e1b91
                  else
                    0xf8bb7b05c5ff1404d951a37daa623d0e6c5a114dd93f2104b9055fba9
                else
                  if natLeBool 5 k' then
                    0x7c5af26b295aec88db6d53a12f6dbbdcc02b525c3c8ff74f662f7d0f5
                  else
                    0x360901e76b47c59dc902c4e695457f9638f1b54538db661bf2c686290
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x121ec4eaf6e84881f853240973cda52008a891a709ed958c10edac7d8
                  else
                    0x3553ee3339daf21dd5552c6086cfd28f9cfca23850aafb6589d720d0
                else
                  if natLeBool 1 k' then
                    0x17bff6d52d15eb0efaac47c31160bf283bb786f1d9a15290a13cf64
                  else
                    0xcb4b512da7c4de833a03fe0e6a32abbec220632dca9ecbd6f2c2
          else 0
      else
        if natLeBool 7 b then
          if natLeBool 8 b then
            if natLeBool (k' + 1) 16 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      0x18c3f360d3163e9712e3e4f24ac81869c60d587124ab6c5f0d1029a5c
                    else
                      0x10fff8dda8aad8bcd15217c5e4e5eceeae8448c3aac45547095a17d20
                  else
                    if natLeBool 13 k' then
                      0xb83a63be32db9e4b0028568fa08f7c57c85e7c9ba580b4893700fc2b
                    else
                      0x7ad7eb5b25c6ab6f51755b201532bdb0d30bb50ae9da4c9a719e2ceb
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x506846890d523ba8f573e8869b3c60c3485fbecc28b8e34e84ffaf3b
                    else
                      0x3377cd0d4eb5f77a6a0a04d127297f1a1bd908f18ef5234fbc3e6742
                  else
                    if natLeBool 9 k' then
                      0x200d3ed71bc59fb142ef023a67deee9d8add2cef90eda050ca7ede5c
                    else
                      0x1347ee7dc2a8b717d69948629a25eaba39319b198d943320c11d9acb
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0xb16426ec201a4558d3c5d6496933da82748190c33e08ac4440313b4
                    else
                      0x5feb62a37851038583c4ed18ec22114daf03c83617854826beaf137
                  else
                    if natLeBool 5 k' then
                      0x2f6e7a73a20b5fd2d7eb115bd020b685e9efbecf8afa7b655b78070
                    else
                      0x14553e746c21d1dba1e78ba8e0235e1a88b1dcd4796d46f4ab4dc0d
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x6b20906031754db11fe416b88a7f99b5cf3f8afad51fc6fa6ae5c1
                    else
                      0x132d062d3fd55530f0596f9581e170f38cfea441fecf1407232cbd
                  else
                    if natLeBool 1 k' then
                      0x88605461efdc6d4192cbfa0c13dd8a41c70474e52e5878d6b612
                    else
                      0x488c7de859017110fbedb4c38b962b721f941d20fa9828476d
            else 0
          else
            if natLeBool (k' + 1) 16 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      0x913ffb0e0deb924ad74093112ec21311c241151d68884457afada2
                    else
                      0x63810ab6bcb1ed16dd35cdcc7b9147984bf1c71dfc9cbf06746a0c
                  else
                    if natLeBool 13 k' then
                      0x434022d92bb92de124d8a019e0ca8c8fe60f8230ec9102fd952c2c
                    else
                      0x2cbd30e7946e1334584492fe8e1577e606f7158f786e09298fa45a
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x1d35e78e7a04c03160aaaa914bec7c794972b4087ec80c55ff31fd
                    else
                      0x12a561cc945088653d41066b9bb2be4bb5a7409cc33664d74f68a2
                  else
                    if natLeBool 9 k' then
                      0xb938c3bc0eb025d06513528f9edccfc5a4e140bdfc62c77fdb86c
                    else
                      0x6f092c032c35f3f4c8bece4bf0251d7144532d5638690495ec66e
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x3f971732eb41bc79a8e2a1219fea7b27fc56002a21218bf2112c7
                    else
                      0x22375519a51f7f4af303a366c9c1b235d6f75e40c81ec0ba21cc3
                  else
                    if natLeBool 5 k' then
                      0x10cff2f66f94116bc6dd7b5ef4a49c5e6aea4f183aae5be524689
                    else
                      0x72442157cbba003aea893486930b5e95cbdc189903979ae8735f
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x250e4c8a937781fa829c8247bf1ea04afc8cf00763a38b897777
                    else
                      0x66d8bbf4f056610c796553306e47bf47761c0a8499505f822e9
                  else
                    if natLeBool 1 k' then
                      0x2de382638544b4a5e96dce5809c7855770b59e8a9b24e08d54
                    else
                      0x194401c8b94c71d6fa936cdc67b20fdcc6cf6f3ed3e2e4a5
            else 0
        else
          if natLeBool (k' + 1) 16 then
            if natLeBool 8 k' then
              if natLeBool 12 k' then
                if natLeBool 14 k' then
                  if natLeBool 15 k' then
                    0x31fee4314637ae157f18490b02fd1bd74b9fc82d4d13d12d43e5
                  else
                    0x22336d70922478ba184b68d3dc5624eae02a14aa2eec10b08680
                else
                  if natLeBool 13 k' then
                    0x171490815b27916a1b1bd52eda45dcccb5f85f7e2d998fca8475
                  else
                    0xf548c59aa26fe9a32a2dc3769cf4ec774bcd396fdef54da7138
              else
                if natLeBool 10 k' then
                  if natLeBool 11 k' then
                    0x9fe23cdcaa6ca4e7d80869b610413899da4d0b7586773093dda
                  else
                    0x65e1861c80870f0af936392ee2cdb115ff6917972cea969f18d
                else
                  if natLeBool 9 k' then
                    0x3f22e28d35b47f4eeb1769844df87b7d8a34824480046df76c9
                  else
                    0x25c664be6e58f711e66d98d7c850fbd97675c3541c804c06b46
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0x1596d079bb6b409e48aa3813b4d73c06a5604c7bcff76608546
                  else
                    0xb975243ca5d00d410ce099dfa04026847d8a5c3eb670287667
                else
                  if natLeBool 5 k' then
                    0x5aea1056605d46f7556c5862c9bff29cb369fa27dca4df8307
                  else
                    0x26868fe018964dcd8a0d57d811113aab27ad0140254ac87d2f
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0xc771cabf2ef9305226074a552791f5bd86f8aa0a012809630
                  else
                    0x22929af57c8eb2de8f3c0b9ab897fe4159b24f0613a8dc646
                else
                  if natLeBool 1 k' then
                    0xf7032f00e53fae234f5e5710c53b129a66d5e63f96583b9
                  else
                    0x87ecccb8be1df080bf632ba3a498d4ad3cbb0adf56ab3
          else 0
    else
      if natLeBool 3 b then
        if natLeBool 4 b then
          if natLeBool 5 b then
            if natLeBool (k' + 1) 16 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      0x10d43259c0eda522706ef2537051b44fe7de024fa4c5cf72ad
                    else
                      0xb82c7df7a04b2bd62e24f57c7f1fd8104a15ef766dabfc934
                  else
                    if natLeBool 13 k' then
                      0x7c46305ecbc847f9679603b327d2dead1a48271fde6adfecf
                    else
                      0x5288f7a58a7365fdc462a53b69b258db10a3314bdf0f9240e
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x35caf4eb890061a7a5050dfda4bb2957c4019cd7b3ffa3600
                    else
                      0x22462a410ff5cd0837c48120a632d3dd839cb5a85bc23886a
                  else
                    if natLeBool 9 k' then
                      0x153cd7d5f19b69902254fc19604b62b5e2a766c56c981a4ee
                    else
                      0xcb497b3f0867b7f5f79628b4fee26c1c24f1b88909adb5ba
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x742c02775b1f0728d23bed24529c771a78002b215372d2ad
                    else
                      0x3e5dfaf0d076bc1a74bf6904f8ba4f6150039e58e33bf55f
                  else
                    if natLeBool 5 k' then
                      0x1e92401c6d0054afebf5d6af08a1247aee8f7ac7e650036b
                    else
                      0xcf447a254280d08b6e113b2a1b601c8465aec70f8e17ea5
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x4310227ce20c6692240b436dd856dd68bd71e7838458936
                    else
                      0xba0556fbd1e391600054305e7849f2d60ed28f41f49ef0
                  else
                    if natLeBool 1 k' then
                      0x531175946a3a20bdbe379f6808984b03ab12f0885a80f
                    else
                      0x2db60e3ccdc257a3ba58dd4defb97d3a28c363a548a
            else 0
          else
            if natLeBool (k' + 1) 16 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      0x5a8af07cbbdfea179f349799db949feadfd1b8643dad4f6
                    else
                      0x3dee5fcceadeba30b48efeb3ad849ea113b3a510cea8a5e
                  else
                    if natLeBool 13 k' then
                      0x29ca137cce65508e7c42ac2a6dfbc56e454226dd49d2653
                    else
                      0x1bc10c0e9642d9b0e41795f941ffa69193b8603c4925fda
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x1216cf97f006c4a97b9ca1bbfc74177930da1d60e8aee6e
                    else
                      0xb868d991471dd0e8811372f831d257323d0e1c520e8125
                  else
                    if natLeBool 9 k' then
                      0x7244f36013ccf8e42252d118b6863679b7416e64a3b4d7
                    else
                      0x445cd2fcfe2e76d76159c3a9bc04e5fa5cda1c20cee7b4
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x27114efa89e4458c2ebe2c5166d61cc46e1a95169971cd
                    else
                      0x14f9526c90a215359f64e39c8fbfbe9940006a3a91532c
                  else
                    if natLeBool 5 k' then
                      0xa4802c4ff7e23baf6ac44b8c039832e67ea85fa3175fb
                    else
                      0x45b5154abdb2f517981e88ea126b6408955dccb958bac
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x168e2fce3f545063ef4af0f36c90ac87d68fa121b5b95
                    else
                      0x3e91e2ab90b5f11069175cc7e6812fb8e556deb1af32
                  else
                    if natLeBool 1 k' then
                      0x1bf0ba882396613381b86099dc170704ebd39c9c0af
                    else
                      0xf5f40df9cefa18fafe49b68e7998e2a4ba6e071f
            else 0
        else
          if natLeBool (k' + 1) 16 then
            if natLeBool 8 k' then
              if natLeBool 12 k' then
                if natLeBool 14 k' then
                  if natLeBool 15 k' then
                    0x1e73e32929609416ead7172d8d17e1c77b5ba26328244
                  else
                    0x14d4d2d9f55b2cc42f04d09186deb8c1102234a5e7668
                else
                  if natLeBool 13 k' then
                    0xe0ebfeacaa76fe0cc6088ce371f7afc30a0b2b85c5ec
                  else
                    0x9564d7458a227bc08853f971968ee568483ba1578882
              else
                if natLeBool 10 k' then
                  if natLeBool 11 k' then
                    0x61610a8a76cc507b71888c353ad68fc596e19a927c66
                  else
                    0x3e0d65348ac67ebeb43eabd71bc33b7771ef708578d4
                else
                  if natLeBool 9 k' then
                    0x26748719a9bc6ddcc145cbcea10caa5a75a1bcb56816
                  else
                    0x1702578f70cda63287ea45132854e46679fe3919c2e9
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0xd26b35fcfebb0cf510091367f990e896b731a650994
                  else
                    0x70fc86484ffc40b3f632631b76265787120d83c2bae
                else
                  if natLeBool 5 k' then
                    0x3765f1a3065d3fbab653258295184af714abf1eaa2d
                  else
                    0x177b9de012bcc1f217422040422fb26900ef0272029
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x79a4479ce0a9b002bb077bee87b62d0918ab7f7746
                  else
                    0x151d13c86b9fca102ca3454aa1fee4313dd4d75247
                else
                  if natLeBool 1 k' then
                    0x96d18959db187bb0f98ade56cb85872e965fc3a4
                  else
                    0x52ba515f89712e0d35280a25b6f2f13718c4ac
          else 0
      else
        if natLeBool 1 b then
          if natLeBool 2 b then
            if natLeBool (k' + 1) 16 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      0xa442387278a68334803bffda4a6b548a555ada3a30
                    else
                      0x70609910deb5d8f66d6e23b602837cef28c0bf67ac
                  else
                    if natLeBool 13 k' then
                      0x4bd8aabbcc1900665a1f8eb4d189a206cc2fa545b9
                    else
                      0x32628c2f6656967fb2c99274084457d19e557c8aee
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x20d8f667055dfb1840ad7e8ed1ccb98543e7761c27
                    else
                      0x14ef4ead98a2a5b4fcc0c2f6d23e73cae8f2b4a503
                  else
                    if natLeBool 9 k' then
                      0xcf9e454f1b7e3db250b465e93791ff1a2f9209d63
                    else
                      0x7c40343529faa7755ec0bf1963b8b32e9c1d05e67
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x470888d163f777e893527d7fac67054252d40f57a
                    else
                      0x2626f311b8f7ef66b6f5ceca41785f65b4a3b8935
                  else
                    if natLeBool 5 k' then
                      0x12b65dcd7e9216a8435e93fbb74508f64519e17e5
                    else
                      0x7ef799facf184c6be5e497fc8263a88d703db385
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x2921f7263541d151680bb9236c6fdd07f1d20073
                    else
                      0x725e4acdd62253021eb24e48341093d1077da31
                  else
                    if natLeBool 1 k' then
                      0x330bad7d084f2a9c65ddb464ed4c770d8c65af
                    else
                      0x1be94d26788089e4513f0d32495ce24057f9
            else 0
          else
            if natLeBool (k' + 1) 16 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      0x37ea0e4feb43a737e145eb9c0e198c7b055aff33
                    else
                      0x263341121c087e5f2b7880fb4b4bd02a85f8d479
                  else
                    if natLeBool 13 k' then
                      0x19bf80777ca8fe42358d4bdb27bdc81b3878dd94
                    else
                      0x11154ebb07222a1236049cc1b54bcff964458019
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0xb1fd9a5ba3d6243ada703c3849349463331fefe
                    else
                      0x7153545b894da659ebddbffe57234a527c7177d
                  else
                    if natLeBool 9 k' then
                      0x462f6f2b195340639128f313a3fdb51e5a05c85
                    else
                      0x29fa8143b01708d83b0a24039dd1902f6494782
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x17fe4a9c34cd82b68def83774120804bf110141
                    else
                      0xce40ef05d09b093f64e0490c3292584812bccf
                  else
                    if natLeBool 5 k' then
                      0x654887a7c6d829611557aff474a8878d98ac6d
                    else
                      0x2b13709b03564856437c592933d89d4df0fe05
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0xe0a8accec599736c558d301069abab3a617bd
                    else
                      0x2762f75d8536df115a97a25407204ce721c87
                  else
                    if natLeBool 1 k' then
                      0xb28b2699d985cbe5755ba5fc3c253ce3336
                    else
                      0x0
            else 0
        else
          if natLeBool (k' + 1) 16 then
            if natLeBool 8 k' then
              if natLeBool 12 k' then
                if natLeBool 14 k' then
                  if natLeBool 15 k' then
                    0x12d88548c44edd11c2e52cc7ab532e54789afa
                  else
                    0xcd135f3443b08a15c33c3ecb2620655de6cd3
                else
                  if natLeBool 13 k' then
                    0x89888ea34720f2439b95a5960673158628f06
                  else
                    0x5abbe5d9837bdd6664d24e54f51b7b1a63de1
              else
                if natLeBool 10 k' then
                  if natLeBool 11 k' then
                    0x3ab3c3a21f624efd42fda056b41e113e24257
                  else
                    0x2517cff35c892eda32f182d78a7ba8bac6c6a
                else
                  if natLeBool 9 k' then
                    0x16c4141a145928d613e9586c0545a4799fd06
                  else
                    0xd777a75131f5e2bad6a5fbc6bff46061517e
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0x797074e1fd5e81d5e09451d244b3a932a85c
                  else
                    0x400b60c69a6f2091891222680bc0e2dd2f3b
                else
                  if natLeBool 5 k' then
                    0x1ea2055901a46d78ffca2a6c3feac9e36cf8
                  else
                    0xc80339c88845237a52f17b3bc6294dbd8f0
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x3c59cddab1368b5d6c1d4e0a59f0a9f3db3
                  else
                    0x8b20cda0e2888d7fb159c51ba516d3935c
                else
                  if natLeBool 1 k' then
                    0x19865003697a55ad0089a2b722d692817
                  else
                    0x0
          else 0
  else 0

theorem seed_ok_15_32 :
    ((List.range (15 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (15 - k')) (valT_15_32 11 k')) = true := by
  decide +kernel

theorem blk0_ok_15_32 :
    checkBlockStep fullLow 15 32 0 (valT_15_32 0) (valT_15_32 1) = true := by
  decide +kernel

theorem blk1_ok_15_32 :
    checkBlockStep fullLow 15 32 1 (valT_15_32 1) (valT_15_32 2) = true := by
  decide +kernel

theorem blk2_ok_15_32 :
    checkBlockStep fullLow 15 32 2 (valT_15_32 2) (valT_15_32 3) = true := by
  decide +kernel

theorem blk3_ok_15_32 :
    checkBlockStep fullLow 15 32 3 (valT_15_32 3) (valT_15_32 4) = true := by
  decide +kernel

theorem blk4_ok_15_32 :
    checkBlockStep fullLow 15 32 4 (valT_15_32 4) (valT_15_32 5) = true := by
  decide +kernel

theorem blk5_ok_15_32 :
    checkBlockStep fullLow 15 32 5 (valT_15_32 5) (valT_15_32 6) = true := by
  decide +kernel

theorem blk6_ok_15_32 :
    checkBlockStep fullLow 15 32 6 (valT_15_32 6) (valT_15_32 7) = true := by
  decide +kernel

theorem blk7_ok_15_32 :
    checkBlockStep fullLow 15 32 7 (valT_15_32 7) (valT_15_32 8) = true := by
  decide +kernel

theorem blk8_ok_15_32 :
    checkBlockStep fullLow 15 32 8 (valT_15_32 8) (valT_15_32 9) = true := by
  decide +kernel

theorem blk9_ok_15_32 :
    checkBlockStep fullLow 15 32 9 (valT_15_32 9) (valT_15_32 10) = true := by
  decide +kernel

theorem blk10_ok_15_32 :
    checkBlockStep fullLow 15 32 10 (valT_15_32 10) (valT_15_32 11) = true := by
  decide +kernel

theorem blk_all_ok_15_32 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 15 32 b (valT_15_32 b) (valT_15_32 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_15_32
  · exact blk1_ok_15_32
  · exact blk2_ok_15_32
  · exact blk3_ok_15_32
  · exact blk4_ok_15_32
  · exact blk5_ok_15_32
  · exact blk6_ok_15_32
  · exact blk7_ok_15_32
  · exact blk8_ok_15_32
  · exact blk9_ok_15_32
  · exact blk10_ok_15_32

theorem root_ok_15_32 :
    ((List.range (15 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_15_32 0 k') (Cell15_32.scalar0_15_32 k') else true) = true := by
  decide +kernel

theorem rad_ok_15_32 :
    checkCellRadii fullLow 15 32 valT_15_32 Cell15_32.rad15_32 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(15, 32)`. -/
theorem cellScalar_ok_15_32 :
    checkCellScalar fullLow 15 32 valT_15_32 Cell15_32.scalar0_15_32 Cell15_32.rad15_32 = true :=
  cellScalar_of_parts seed_ok_15_32 blk_all_ok_15_32 root_ok_15_32 rad_ok_15_32

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell15_32.rad15_32` for Product cell `(15, 32)`. -/
theorem fullRadius_15_32 {b : ℕ} (hb : b < 11)
    (s : Fin 15 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 32 b s (111 / 100)
      (fun i => (valT_15_32 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell15_32.rad15_32 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 15 ≤ 28)
    cellScalar_ok_15_32 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(15, 32)` (`k = 1`, `i = 14`). -/
theorem scalarRootBound_15_32 :
    CellCommon.ScalarRootBound (1 : Fin 3)
      (fun j : Fin 15 => nuLawProd (1 : Fin 3) 15 (j.val + 1))
      (fun _ => Reentry.ZProd (1 : Fin 3) 15)
      Cell15_32.L15_32 :=
  scalarRootBound_of_cellScalar (k := (1 : Fin 3)) (Or.inr rfl)
    (by norm_num : 15 ≤ 28) Cell15_32.V15_32 fullLow_template_le
    (cellScalar_ok_15_32 :
      checkCellScalar fullLow 15 (Event.width (1 : Fin 3))
        valT_15_32 Cell15_32.scalar0_15_32 Cell15_32.rad15_32 = true)

end

#print axioms seed_ok_15_32
#print axioms blk0_ok_15_32
#print axioms blk1_ok_15_32
#print axioms blk2_ok_15_32
#print axioms blk3_ok_15_32
#print axioms blk4_ok_15_32
#print axioms blk5_ok_15_32
#print axioms blk6_ok_15_32
#print axioms blk7_ok_15_32
#print axioms blk8_ok_15_32
#print axioms blk9_ok_15_32
#print axioms blk10_ok_15_32
#print axioms blk_all_ok_15_32
#print axioms root_ok_15_32
#print axioms rad_ok_15_32
#print axioms cellScalar_ok_15_32
#print axioms fullRadius_15_32
#print axioms scalarRootBound_15_32
end Uniform2754.ChainDetailed.Product
