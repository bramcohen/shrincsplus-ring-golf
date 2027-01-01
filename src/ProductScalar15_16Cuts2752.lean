import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell15_16Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `15_16`. -/
def valT_15_16 (b k' : ℕ) : ℕ :=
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
                      0x3dee76a3d185b89f97b7b4695e72e31535e6a26bdc897a8
                  else
                    if natLeBool 13 k' then
                      0x29ca330c0789a27e39f75c7dd68bda87c4cf18b843908a1
                    else
                      0x1bc12c5980286182df7627d2277011c4dfa88ebff0a10c7
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x1216ec874397cf14e38fc5e4a17fdb4602c455ddb96cd87
                    else
                      0xb86a57913ce959e34de7b1ffacf1c5193de948c153758a
                  else
                    if natLeBool 9 k' then
                      0x72461b7271fdf1ff8afdec6c56742e6f28d5c2fc547836
                    else
                      0x445dac1ac0db7ed3fbb18a673d263277ab80841d3f1a0d
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x2711e593f6615eb63834dfc749d7f4ac5c780a2d1fba6b
                    else
                      0x14f9b483a2f4f3163fef789ffe18e5b9b8f0574bc622b9
                  else
                    if natLeBool 5 k' then
                      0xa483dbd88f7e3a12aa9142a9c338bc04ea917d9ba7d26
                    else
                      0x45b70f4a3f31ee61d9e7d68b70a3261c70857504a68ac
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x168f0cd580302162a263be0c38a62bc73d776a9757308
                    else
                      0x3e958db76828fd9be6f69d8c709ff3578fa2de90db7b
                  else
                    if natLeBool 1 k' then
                      0x1bf2422fdc72d2b7f75be01cd48ff9e214c0f2d1577
                    else
                      0xf5f40df9cefa18fafe49b68e7998e2a4ba6e071f
            else 0
        else
          if natLeBool (k' + 1) 16 then
            if natLeBool 8 k' then
              if natLeBool 12 k' then
                if natLeBool 14 k' then
                  if natLeBool 15 k' then
                    0x1e752515c7211fc4bb518f0235012d891008c3c6db2bd
                  else
                    0x14d62ee96d07496c079694c70aeeafb5613c0b915186f
                else
                  if natLeBool 13 k' then
                    0xe100534e143eb582ebe1deb3ce514fda8ad616fb5334
                  else
                    0x95764f4c457d6de93b1ef3f58a7cdfc35c85be25b37e
              else
                if natLeBool 10 k' then
                  if natLeBool 11 k' then
                    0x616f2fc2c8e5ba61b406193f16974b785584b09c6ce9
                  else
                    0x3e184f4e5cdef7674d70f5fb3cf46a8182838bb32477
                else
                  if natLeBool 9 k' then
                    0x267c9624ceef604ce62b26785ffad9cc71d56578168c
                  else
                    0x170808cac8a7f45aa86af58f02aa6737f7a9a865329b
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0xd2a87a97b1f6766a764add52affa545ff2c09aa964a
                  else
                    0x7123637f9c3e08269f07394e718b92d12e213f24ade
                else
                  if natLeBool 5 k' then
                    0x377cbfe29f2762fafdd7e0e5b5a259ae0f2da8bca1b
                  else
                    0x17878e565caed7422d8b9a3a694737231e916fe5c86
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x79f59b5419757139bd392dc49b2d39f88ff0672225
                  else
                    0x15320fe69d0e64f751d23d9173f7ef0d921e2d6475
                else
                  if natLeBool 1 k' then
                    0x975de201c822680cf66ff508a55dcad9866335ec
                  else
                    0x52beef8c48975064a13f7ad29354b99f28aac9
          else 0
      else
        if natLeBool 1 b then
          if natLeBool 2 b then
            if natLeBool (k' + 1) 16 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      0xa4b7e32af60245e1c40e51435bab5033727a270921
                    else
                      0x70b7f5126e558b75f24d93a59351f75b57872666ac
                  else
                    if natLeBool 13 k' then
                      0x4c187aa341391197e081ed23c783bfd8427f2aca43
                    else
                      0x329056aaf6c8a62d997d3f9de4a00f8208a8f058a3
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x20f92c80aabe64bd20f6e694e23a96d2f85b59f4b5
                    else
                      0x1505740b43fafcf6d992763c69c9fa61d118f9f5c6
                  else
                    if natLeBool 9 k' then
                      0xd08b60f7d0950084ada57cdc531c452ac327348e7
                    else
                      0x7cd9b72d1f8fe55a5d0c26b18da42457562569213
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x4767da7005a73dbd1a084aa2185786bad4a0a9201
                    else
                      0x265eef6c3027e2d3930d3a776ee2d14f0cfd0fdb3
                  else
                    if natLeBool 5 k' then
                      0x12d4c0dc8643864959251f3cd1043b564edf7befa
                    else
                      0x7fe120453b1ec4185e1947c27246f533451da80a
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x297b9dd571f379e33b084bd03c05536957958a85
                    else
                      0x73a3b3067a989b8ecd849858261ebd7e1b9ff41
                  else
                    if natLeBool 1 k' then
                      0x339b1cfb6e7375055f8f6dca0eabfb7dcb4f52
                    else
                      0x1c03c5821f12e926bf8d0c2a8c30cfa259c1
            else 0
          else
            if natLeBool (k' + 1) 16 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      0x38693dea4e35bf00bbe7a77a063d99023399be6a
                    else
                      0x267e2a922cf08be0ec05ad7a800e55195fcc8988
                  else
                    if natLeBool 13 k' then
                      0x19e97f79df00e423d39a6abc73d7870fb9dc3331
                    else
                      0x112b2db543b5696dd9826b73311ad0d540827540
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0xb29e456fce9eef8598756483ea9274faa91be98
                    else
                      0x718ad6f1ddb23d7764a40934202e6ef209cf8ab
                  else
                    if natLeBool 9 k' then
                      0x46317fcac648e8c825d96f052ff371b98c7ffa8
                    else
                      0x29e5a2583bb8c599c7e0b9a2c16ec72dfac30f2
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x17e36c2b20a328614b038f333c76efb8902df3c
                    else
                      0xccbb0a3fb019b4648aa08c7c9a5eacb8c5291a
                  else
                    if natLeBool 5 k' then
                      0x6421d978846ca224f31f4705a5a4a54b60910f
                    else
                      0x2a55668437ac51189c828ec7d3734b2a46f6f4
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0xda65cb587d9ba2d357798bd27966e38384df6
                    else
                      0x251a57daecc83013762cab1cc8cdf4c4e2817
                  else
                    if natLeBool 1 k' then
                      0x73e6650bf3604c7e6a2813ff711ba065d11
                    else
                      0x0
            else 0
        else
          if natLeBool (k' + 1) 16 then
            if natLeBool 8 k' then
              if natLeBool 12 k' then
                if natLeBool 14 k' then
                  if natLeBool 15 k' then
                    0x1222b4005ca6c4df42fe7ac19273ae84cb8e48
                  else
                    0xc4f7a520314006e08813f0042d9ee34030285
                else
                  if natLeBool 13 k' then
                    0x83cffa033429e7c65b1657311238f5bd23b78
                  else
                    0x56bffd0796d81e327e85bcee3a9c1fee4e33a
              else
                if natLeBool 10 k' then
                  if natLeBool 11 k' then
                    0x37f877a4c11bc3885c01915c469b1868e64fb
                  else
                    0x23413b6b8ff2ef8ea3992bbe9fffbb93e022d
                else
                  if natLeBool 9 k' then
                    0x158e9b504fc6be305902aef2f1cfb79f06a8d
                  else
                    0xcb1c3ebac040dd2d04e3b3f12bf95d67aeee
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0x71d6204cc69fec009bd5a6138f72f3d41254
                  else
                    0x3b999df805f3af5114f3e2c315c646053223
                else
                  if natLeBool 5 k' then
                    0x1c386c8938b61718d82342ce1a20609a86c9
                  else
                    0xb564372b70c37b6c9d56f7e46c8a7f0e741
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x35209912ae2b018df4246852cdd5ad66481
                  else
                    0x7061910fbced26ac238ace12ecc0eba9be
                else
                  if natLeBool 1 k' then
                    0x1091b1059c284d4bf9150041aed73acee
                  else
                    0x0
          else 0
  else 0

theorem seed_ok_15_16 :
    ((List.range (15 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (15 - k')) (valT_15_16 11 k')) = true := by
  decide +kernel

theorem blk0_ok_15_16 :
    checkBlockStep fullLow 15 16 0 (valT_15_16 0) (valT_15_16 1) = true := by
  decide +kernel

theorem blk1_ok_15_16 :
    checkBlockStep fullLow 15 16 1 (valT_15_16 1) (valT_15_16 2) = true := by
  decide +kernel

theorem blk2_ok_15_16 :
    checkBlockStep fullLow 15 16 2 (valT_15_16 2) (valT_15_16 3) = true := by
  decide +kernel

theorem blk3_ok_15_16 :
    checkBlockStep fullLow 15 16 3 (valT_15_16 3) (valT_15_16 4) = true := by
  decide +kernel

theorem blk4_ok_15_16 :
    checkBlockStep fullLow 15 16 4 (valT_15_16 4) (valT_15_16 5) = true := by
  decide +kernel

theorem blk5_ok_15_16 :
    checkBlockStep fullLow 15 16 5 (valT_15_16 5) (valT_15_16 6) = true := by
  decide +kernel

theorem blk6_ok_15_16 :
    checkBlockStep fullLow 15 16 6 (valT_15_16 6) (valT_15_16 7) = true := by
  decide +kernel

theorem blk7_ok_15_16 :
    checkBlockStep fullLow 15 16 7 (valT_15_16 7) (valT_15_16 8) = true := by
  decide +kernel

theorem blk8_ok_15_16 :
    checkBlockStep fullLow 15 16 8 (valT_15_16 8) (valT_15_16 9) = true := by
  decide +kernel

theorem blk9_ok_15_16 :
    checkBlockStep fullLow 15 16 9 (valT_15_16 9) (valT_15_16 10) = true := by
  decide +kernel

theorem blk10_ok_15_16 :
    checkBlockStep fullLow 15 16 10 (valT_15_16 10) (valT_15_16 11) = true := by
  decide +kernel

theorem blk_all_ok_15_16 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 15 16 b (valT_15_16 b) (valT_15_16 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_15_16
  · exact blk1_ok_15_16
  · exact blk2_ok_15_16
  · exact blk3_ok_15_16
  · exact blk4_ok_15_16
  · exact blk5_ok_15_16
  · exact blk6_ok_15_16
  · exact blk7_ok_15_16
  · exact blk8_ok_15_16
  · exact blk9_ok_15_16
  · exact blk10_ok_15_16

theorem root_ok_15_16 :
    ((List.range (15 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_15_16 0 k') (Cell15_16.scalar0_15_16 k') else true) = true := by
  decide +kernel

theorem rad_ok_15_16 :
    checkCellRadii fullLow 15 16 valT_15_16 Cell15_16.rad15_16 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(15, 16)`. -/
theorem cellScalar_ok_15_16 :
    checkCellScalar fullLow 15 16 valT_15_16 Cell15_16.scalar0_15_16 Cell15_16.rad15_16 = true :=
  cellScalar_of_parts seed_ok_15_16 blk_all_ok_15_16 root_ok_15_16 rad_ok_15_16

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell15_16.rad15_16` for Product cell `(15, 16)`. -/
theorem fullRadius_15_16 {b : ℕ} (hb : b < 11)
    (s : Fin 15 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_15_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell15_16.rad15_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 15 ≤ 28)
    cellScalar_ok_15_16 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(15, 16)` (`k = 0`, `i = 14`). -/
theorem scalarRootBound_15_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 15 => nuLawProd (0 : Fin 3) 15 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 15)
      Cell15_16.L15_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 15 ≤ 28) Cell15_16.V15_16 fullLow_template_le
    (cellScalar_ok_15_16 :
      checkCellScalar fullLow 15 (Event.width (0 : Fin 3))
        valT_15_16 Cell15_16.scalar0_15_16 Cell15_16.rad15_16 = true)

end

#print axioms seed_ok_15_16
#print axioms blk0_ok_15_16
#print axioms blk1_ok_15_16
#print axioms blk2_ok_15_16
#print axioms blk3_ok_15_16
#print axioms blk4_ok_15_16
#print axioms blk5_ok_15_16
#print axioms blk6_ok_15_16
#print axioms blk7_ok_15_16
#print axioms blk8_ok_15_16
#print axioms blk9_ok_15_16
#print axioms blk10_ok_15_16
#print axioms blk_all_ok_15_16
#print axioms root_ok_15_16
#print axioms rad_ok_15_16
#print axioms cellScalar_ok_15_16
#print axioms fullRadius_15_16
#print axioms scalarRootBound_15_16
end Uniform2754.ChainDetailed.Product
