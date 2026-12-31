import Uniform2752FinalPProductFullLowDefs
import Uniform2752FinalPProductCell22_16Defs

-- W20 scalar measurement v1 ScalarPiece22_16
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `22_16`. -/
def valT_22_16 (b k' : ℕ) : ℕ :=
  if natLeBool (b + 1) 12 then
    if natLeBool 6 b then
      if natLeBool 9 b then
        if natLeBool 10 b then
          if natLeBool 11 b then
            if natLeBool (k' + 1) 23 then
              if natLeBool 11 k' then
                if natLeBool 17 k' then
                  if natLeBool 20 k' then
                    if natLeBool 21 k' then
                      if natLeBool 22 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 18 k' then
                      if natLeBool 19 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                else
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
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
                        0x33a52f9111ef173a264d9e705d36ea849823cc68e06144129913c1311c641
                    else
                      0x13c21bee266efb22b6ca838cc3eeb61818bdf1c1c5c00f4163eff43ba6456
                  else
                    if natLeBool 1 k' then
                      0xe7ec6c657d506ad21e0fa9e4204129ed46104d6a69fb3160b10099cc47e
                    else
                      0xc63af60ccd6fb7ef0963b8870466e34d1f1e695f8cb556b89e3f2fec96
            else 0
          else
            if natLeBool (k' + 1) 23 then
              if natLeBool 11 k' then
                if natLeBool 17 k' then
                  if natLeBool 20 k' then
                    if natLeBool 21 k' then
                      if natLeBool 22 k' then
                        0x414c03e36e7b513805beec20ed3bc54cabd83d3a99d364e5db1908ff8e4248
                      else
                        0x303fa64dc55cc45a2c039b41291c6168df2febff76fbda71521038b0f79839
                    else
                      0x237385771e5ab7800ba0c04aedefd13bf9e2f05c06ca18e1afea9d982e26ac
                  else
                    if natLeBool 18 k' then
                      if natLeBool 19 k' then
                        0x19e388d0cac4ec102b9f512c566f5a90befeeebfb9a929e37b1a789800b35a
                      else
                        0x12c7651f591800a9836c3c728ca5d8a103a66cf77423bc6055113361d645b1
                    else
                      0xd855653686d581a1097bdafbdf40ab2dd1e8c742a97b6e16974674b761246
                else
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x9a7b43c985d71539c7c707a6e079c37bafe15add8a88605e6d9532a1cc896
                      else
                        0x6d4c937f0d461e97592a3589b4f7040718b9004b824368e5b72c93daeb870
                    else
                      0x4c8712f322a1a460125aa681687762af807c5a4c79f532ed2d1e146aafa11
                  else
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0x34f20363800f1bf1fd985b4c754a663670ffc4fe8b6819f6b5216cfc85d82
                      else
                        0x2420408362112fe87b315b7bf4f4f186135f513baf129f08dcdc64ff72546
                    else
                      0x1840394de7af42466f55687e5065db645d7bac9a42d61a519de8983237c2f
              else
                if natLeBool 5 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      if natLeBool 10 k' then
                        0xff6c81590992c0e139d01c041d13dc530af13c7ec56f1e0425d863a19222
                      else
                        0xa4289edc904dce121fab763a76a725eeafb94fff0c2de050329564164353
                    else
                      0x665d659597a72c186f3ccde855b1c6c3118d921836877cf50a9328fa853e
                  else
                    if natLeBool 6 k' then
                      if natLeBool 7 k' then
                        0x3d5dea8e8548dff00b789b214066a3758f1e75b3cf4423039073da257816
                      else
                        0x22dce44d17f7155bb84a370242ad32f6ea876270c4f5bd325fa63700110c
                    else
                      0x12507314981992333e2386c48d9764718facc2679b366826f50e89856201
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0x87cdc8d1b76713d63ce8a5cfdec21018ebfa10cdf4d712cd244199a5d79
                      else
                        0x31e7f8ea1b174675fe1149950169b4acc5cb19e3f0f55141fa15d35abf4
                    else
                      0xaac2c56f70978c415609da0c2ecfb0a43a0d1bb0b455250b06b089c14f
                  else
                    if natLeBool 1 k' then
                      0x6c56159ab8f98801d3cbafad15f5bf21cd3128064903a4e7817577d8a
                    else
                      0x410c6bfdc62c52cf7054801afcf6593e9b1d8b35e51266d42150f84
            else 0
        else
          if natLeBool (k' + 1) 23 then
            if natLeBool 11 k' then
              if natLeBool 17 k' then
                if natLeBool 20 k' then
                  if natLeBool 21 k' then
                    if natLeBool 22 k' then
                      0x2e90c19e1371a0da936d12f0763169045dec57caee5bd0f4e8bb9e03d153
                    else
                      0x2219d96806fd406b86d3ecbfea2734d585cc1305dd956702e7fc754ad5fc
                  else
                    0x18d615a3407ff7a4c9d15c563d3a625151e6a52dce58c12430b3bf7c83a0
                else
                  if natLeBool 18 k' then
                    if natLeBool 19 k' then
                      0x11faadc92336fc478ec15d34efa8c1e086b926edb7bfcd91a70c6baf5541
                    else
                      0xced86e24743e6ddc3e6b81f404906642fc94ffba030067d7bb663776844
                  else
                    0x939d0966d11b4fa1cdf19f628f74c5fbfcd953986e333fc19d7a6c774c4
              else
                if natLeBool 14 k' then
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      0x6873d6653304d8d105df77f80286261db5c70d72b5ea6e767ba4364bedc
                    else
                      0x49340251921c7aa3038be0e97e54cc7cbc9ee780ad3e5a7b67eac20d137
                  else
                    0x32bd9f005f10766fb84b76ef441a164148fce3d7059b11efed30901d85a
                else
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      0x22b9dd00864a2f4e2a3f8346569aff8e8d8550d6c3eff520fdb7dbcec16
                    else
                      0x176a36fca6f7ab5f2319833d3954436a5449bfc88d0c3aa85f7d7c7267b
                  else
                    0xf8321e247945f53d6c90941d9ddf4f79783075c6cc2d306b3513bee4d8
            else
              if natLeBool 5 k' then
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0xa0f9a65c253d21b8eaf7190fe55e8dcac19a496cc90aaae76aa0e5fce2
                    else
                      0x65b8204a2de50094dbe22792597a74538278a71abba520176fdd85d8f6
                  else
                    0x3e335327f4228472ef79fecee2153ca698942673fc54c671565e46694e
                else
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x247216d81f46a7660482ee2aef5c63a8c36ce391d85ea4454d8818882f
                    else
                      0x1426a7b4787d6ab4692b4fdbffc00e6b3c723b7090c924cecd48baeb05
                  else
                    0xa3e6d1702826085db864291491fb0ecbb7a0beb7d88bf57299eb3674a
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x48e7d5300627dd4fe0834b2ff680a1b5bfd5f953017b8b29b52f291da
                    else
                      0x1961ba62300f9a4ba78f51c228db97e3e1966c76b2620600ec14b28e3
                  else
                    0x50669ec20492022142c834c4fcab612ae79c0b4be46470f1329f22d4
                else
                  if natLeBool 1 k' then
                    0x29c92de874702cc5eddd974d90074c05ca7c160f6755d0a431cdf8a
                  else
                    0x1e884b30bfac73f45c5bb8a87bfa3c0c2849e4227ba3134958666
          else 0
      else
        if natLeBool 7 b then
          if natLeBool 8 b then
            if natLeBool (k' + 1) 23 then
              if natLeBool 11 k' then
                if natLeBool 17 k' then
                  if natLeBool 20 k' then
                    if natLeBool 21 k' then
                      if natLeBool 22 k' then
                        0x17f666543f76034680695c7dc1f70f3f6439761803c4134b56f7fd1c3d
                      else
                        0x117b520c468afe59721a652c2928de36a9d52ac518dbb010ff2fa78eb5
                    else
                      0xcaeacbc91957f78d71d5c1e224a9ef5f9151526b72eeb87482f88f13f
                  else
                    if natLeBool 18 k' then
                      if natLeBool 19 k' then
                        0x924c55c709957b0ac50a0c2edd4841f67ce0e506b6847875dbd938ce7
                      else
                        0x68c0a3f6cd654e9230a95bb6cba6999d1aab9cb223b850d0136eb8cca
                    else
                      0x4a6dcd551bde2b8c41673089a0f7c2e3f5a836c6c2c561ba21109d1db
                else
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x346d2abb4ff53a1ebb7e7c5dcad692134c0bcf457a33130abb7d434af
                      else
                        0x24910d5ee730b735c5668ae751701d9f7d2a1a5ec339bc68069d0de6b
                    else
                      0x193815f2e7271167a207390bec44fe2bc7e3e710a07fa8d500ca2488b
                  else
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0x112b0d6c04cd8c4c32b50deaf22442aea729eb6ac80a8dda311b6167e
                      else
                        0xb82d434cad978db66cc04092c7d3f5504bc7a0855d84e964b7ee797f
                    else
                      0x7948891aa1f82b5c43d420bdd757cff57b21bdb3a6d12c7f16c21f18
              else
                if natLeBool 5 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      if natLeBool 10 k' then
                        0x4e271c8106bf962cc4c1de3ba6526b5ed68a74b2190f1bd74adb344e
                      else
                        0x3109227ac63d5e9c0a58194de70d449c81904e04824b27844432ef2a
                    else
                      0x1dc03b830a7e6387f93c80f616c0b0928d02a022f1706ed55b3f11c6
                  else
                    if natLeBool 6 k' then
                      if natLeBool 7 k' then
                        0x114763f2a4d32a5d688dbac732056a38b92650298213bbed8c8f4adb
                      else
                        0x974cdc2f0e39f279a4e626303d23853c30f2990c7c8fd90993bce66
                    else
                      0x4bf84418f00d3fd48adad384d8a2bbc1361386a8015554cdde97b09
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0x2142a08024a1d8d522e9ee4c7a121a38c1b34fe821310d43ff20588
                      else
                        0xb526cb9a4c9a9a3911491ecfa7492599d36bbc9a078bfa2c116457
                    else
                      0x229be86949d1c492b676abd2eefdef11ea0896d06f150051bfb096
                  else
                    if natLeBool 1 k' then
                      0x11ddb414ed261ff53d483f3f936e511771a49842b52f69b9c501e
                    else
                      0xd34dc71e10e93a14247f95a5d77a3d996a74c595f7fd7fb325
            else 0
          else
            if natLeBool (k' + 1) 23 then
              if natLeBool 11 k' then
                if natLeBool 17 k' then
                  if natLeBool 20 k' then
                    if natLeBool 21 k' then
                      if natLeBool 22 k' then
                        0xab9649d38720281ca3fe602e10afd98d3e7d80e93b06093b05c041b
                      else
                        0x7cf6e572d9158494ddef1c717263897a48ca5b6e3e02caefc4a0e66
                    else
                      0x5a7e8b8c4d1dd95b6d8d71ca3f85307ea435b83a21fb8d297af6971
                  else
                    if natLeBool 18 k' then
                      if natLeBool 19 k' then
                        0x411f49c16b8717660b8d54d477eeab430ae4349769964aee54c8f5e
                      else
                        0x2e89b2863dbec60b5e697fe2a094a9a77038d47a1c32b601375d8a0
                    else
                      0x20ffa6f14e92e112ef1a1009d0c80feea242ba4119cd85ddccabca4
                else
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x17319e947fcb1e44043297ed51ee500701580afbcddf7bce0eac30e
                      else
                        0x102409ba63fc2bf335eaadc9a2ee373d54e3a989971f980814dc06c
                    else
                      0xb1af36aede984d49d85c9c8c328e24397a377cd1b181ed82becda7
                  else
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0x78a735bff53120821ffb1814f0991b0aa39c130bc0429b6d30a801
                      else
                        0x50ad30a28144b8cd2456cea9a981b1ac0dcb9205b57bbed94ed799
                    else
                      0x34f89d231cbf73c2d7d3912ad206681d523eec326181ae618c7d80
              else
                if natLeBool 5 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      if natLeBool 10 k' then
                        0x2206614941a73293327f5742fb1339be0a475630a6f50d1274f926
                      else
                        0x154605f42b06a9b71d3e37f2f913c495d64fb0e7fe2e3d6f57c375
                    else
                      0xcdb3ce7d39bccca8a12dbe843546586753aad190da3cd79359217
                  else
                    if natLeBool 6 k' then
                      if natLeBool 7 k' then
                        0x76ee3e904a90555d5ee3dbbdf873b4a929dc2b411affca648c93e
                      else
                        0x40bd0c9f6104ea5d97d7577c585674141dc5d5c4a3a70bbdfe3d8
                    else
                      0x204939616151bac2747bad4b61a5a7294085320082df7b9224ea4
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0xe00bb393891710c8b2f659a57d491cf38e26738aa2160ba16263
                      else
                        0x4b213d52c70fb3782df8aae47f41efeddab94f2f27f555efef63
                    else
                      0xdf365fb969a607abca7f04ed9acca271bf2d133fd0420f24906
                  else
                    if natLeBool 1 k' then
                      0x732b89c1ba502889baeb74b7de67e04eb23189e12fd2b9325e
                    else
                      0x582b4b9db518379635a5d6c860039f99c70c9bfa63d11316
            else 0
        else
          if natLeBool (k' + 1) 23 then
            if natLeBool 11 k' then
              if natLeBool 17 k' then
                if natLeBool 20 k' then
                  if natLeBool 21 k' then
                    if natLeBool 22 k' then
                      0x4764633e100c1c2d2508c0ef6f48352af6385db6f92841da0f860
                    else
                      0x33f0b0af0ca35b5b40e127e86ef47f66b0fa269b26a84401fb343
                  else
                    0x2592a3e9bfbb1310e9cc0c9b6aa123b6cac5bc352944c4bc2b475
                else
                  if natLeBool 18 k' then
                    if natLeBool 19 k' then
                      0x1b022a5bd4a77d284f8e275bce8e1e9915ab9e22af1d6e02d1da2
                    else
                      0x1347573fc6e82bdf79a345649c3e99df11589315f78fc5eb83ab1
                  else
                    0xda75238803cf94c1a95a5ac9d7d46792a7f517a83d41136ef8d1
              else
                if natLeBool 14 k' then
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      0x995b575716a7b87102133212f6f69cd2badd2bb8c6f349194f9f
                    else
                      0x6a958380833590c2c8526b7c16125db47cecf7ad9a6aef439b4c
                  else
                    0x493bcc19f1611e673be48549a1f4747e99e978a386f0ae4ac87b
                else
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      0x31a85fe745272dc6e4e7b8c720fa8c52d61e54ed74b65b35954e
                    else
                      0x2127c7fc941f73c66e8a2d1a80701256aa1b22349e48a89f7700
                  else
                    0x15bc5ba140dad535b297ea9f791cdc7dbff89c20329b96541147
            else
              if natLeBool 5 k' then
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0xdf05bedac333d918fc3df3c8a65426517bbde63dff4f5bc609d
                    else
                      0x8b342709034543d5eac0f6bd23c2327fbf9bb4184a66781a1fb
                  else
                    0x53f9a9b0517d81c3217eebfe299c5b666356ed812e6118d9afe
                else
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x3075c0afe9df411df44741d7408161f63cae2c338db6b8fd2db
                    else
                      0x1a53662ba4e1857a319f5af1db6967a45be20eb0c72ea9d4983
                  else
                    0xd19e64d566045a5cfa7a1529bdcb945d72c53fbdd7fc80a19e
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x5ab601a7e445b9545a80644f02b7028ecc75ed26b782aeffda
                    else
                      0x1e59ede6e6aa44c4629216c47dc186cbb784ab26d4f8a4e608
                  else
                    0x5a0deecd901941962c6c53e3f7d1f9cb5bcd7925fff1354b7
                else
                  if natLeBool 1 k' then
                    0x2e80a0d5bee4eca123ef9173f8f9d4598523bc32c3546c37
                  else
                    0x23983c763520015ff5c24d23a4de4c611782073d3626a0
          else 0
    else
      if natLeBool 3 b then
        if natLeBool 4 b then
          if natLeBool 5 b then
            if natLeBool (k' + 1) 23 then
              if natLeBool 11 k' then
                if natLeBool 17 k' then
                  if natLeBool 20 k' then
                    if natLeBool 21 k' then
                      if natLeBool 22 k' then
                        0x1ce0c81163b99c0e2871205af66234c936cf2f580e9f9d885a2
                      else
                        0x1501c883c1f07c701259fa53def0e8b79766340145a85417569
                    else
                      0xf31b253ad26ce17cbd82cd2dd3ac84e8ba255ecafaa106366c
                  else
                    if natLeBool 18 k' then
                      if natLeBool 19 k' then
                        0xaeba8b30665b0c2df7574952bbec0b9aa04efecf4e0edd69fd
                      else
                        0x7cb47f1b7fdf1c61d7773c8fca41611f4fa4e559ac25b00600
                    else
                      0x584eac31615c666d8eae4d5e2ff74abd005d8646f9cbc04abb
                else
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x3dfbc0aff77d97f4c1e6a6cbc75f0c42e428279803e311dd01
                      else
                        0x2b12c0acd89d756d2ccac9dc66938b12c1efe6ece2238a7292
                    else
                      0x1d97764d6b0e113dfed1ed5696b65bfa3d9492d08f7fcff30c
                  else
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0x14100d0df663879282367c5e117b6917a925d500a4380f62bd
                      else
                        0xd64ca94e562948f50cf4846b15055d8b55fff75058eba155c
                    else
                      0x8c7895eb4a90b5a61165445ccdd800d8df0d444909c992c2b
              else
                if natLeBool 5 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      if natLeBool 10 k' then
                        0x5a123939527eaab76e44057de7f70ce69d7345d4fe35118fe
                      else
                        0x383675ec52c48ad00890b79eb3f11aab8db81b99fb710c6b2
                    else
                      0x21e810c58fcfe3be50c475480a9c9c2bec80a67003f263789
                  else
                    if natLeBool 6 k' then
                      if natLeBool 7 k' then
                        0x13907698b6a86964e21b559336085af42ca57ba642a3668bf
                      else
                        0xaa08986a6c57e1ad2256ff7669c97aeda918eff371d4da6d
                    else
                      0x549c0eafcd614e8fb96a999551432c749d8ab9622ce1a6e3
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0x249c715273aa64e109ce14b2a29d16b49594c5c057844fc5
                      else
                        0xc3fd293f85465edf32914c1fdb12bdec34576d3dc38cc94
                    else
                      0x2458e366256e3bc6ad2b83cd919e1c3672bd8f48a6bfbec
                  else
                    if natLeBool 1 k' then
                      0x12c51c6554409e8d97c960b7267dc90679c7b89d2959ec
                    else
                      0xe5dd8255cd080c474b4b758ebb0707b289167bae2f1
            else 0
          else
            if natLeBool (k' + 1) 23 then
              if natLeBool 11 k' then
                if natLeBool 17 k' then
                  if natLeBool 20 k' then
                    if natLeBool 21 k' then
                      if natLeBool 22 k' then
                        0xba7c68bf0682ed9c2286da7802503051a923c001aabb0e2f
                      else
                        0x87a865e297a4ba7925daf66adb011c2846dd95dff59229e7
                    else
                      0x621ee5a96c715d0e57118e06f0c58e355316dac2fb366181
                  else
                    if natLeBool 18 k' then
                      if natLeBool 19 k' then
                        0x4685f781cc1d9c828f394ffe4cecc8e8457c61cef46eea82
                      else
                        0x32555aba883141f41f47311efca872659d35bda69c4b6c49
                    else
                      0x23a4958a03da9cb372d299ba7b2775da6e319f88baec09b9
                else
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x1904a9c3e3617708f923d951121326b0e5ee0b4f27bf9cff
                      else
                        0x1162c03ef2a2e1b142fdd3689d87ccf35c4589f8458d68c9
                    else
                      0xbf1bc701b90e591398a8a208890d09eae2e71eabba16bbf
                  else
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0x819207c14d1fbc950fad5dad984954c610337b8e544dc27
                      else
                        0x568065b7cf64b3bd2dd937b8ca4cd46e2a0fc3a2311d729
                    else
                      0x38b3a6ef0216dd7e7cbcd5efa9bc216b2031443e3ffa8a7
              else
                if natLeBool 5 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      if natLeBool 10 k' then
                        0x245bb9393fef04f59e608b603eeac396290c9d112a5eafc
                      else
                        0x16b0ff9d8e72fb863f7406aaf11c8611d5daabe0d2bea41
                    else
                      0xdaff775feac2576c78a9c9320448a2019c4f4dddd35da2
                  else
                    if natLeBool 6 k' then
                      if natLeBool 7 k' then
                        0x7e5df7579f2925ca0ac65996d8536b57ed2d2a15bb231b
                      else
                        0x44a4bbf6006d2b2d0b5f0432c8a772f07e8bdec63e6564
                    else
                      0x2228b058d62914f89b8975b8bbf95021f2bacf0c65c7b7
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0xec821b6b09db2b014e753aa3ad8f7e5ceaff3d5c4c5c7
                      else
                        0x4f23ab6899457c452e95fe0bdffd3ba7fe44eada92032
                    else
                      0xeae1eac0992b5252444f4f052279e276627efc22442e
                  else
                    if natLeBool 1 k' then
                      0x795926f458f70a41f90b553d149992464c589763569
                    else
                      0x5cc8089991688b159e7b403e837ff6d84e2875be2
            else 0
        else
          if natLeBool (k' + 1) 23 then
            if natLeBool 11 k' then
              if natLeBool 17 k' then
                if natLeBool 20 k' then
                  if natLeBool 21 k' then
                    if natLeBool 22 k' then
                      0x4b4d066bc3ddbf6414ebebbed5cab14ec1c7c9fa0313fd
                    else
                      0x36c9150679b72e94423708af6e05fb3e336457d66a892a
                  else
                    0x27a1e0cc1d0758fe40beff6e3a4398d586b13273af4f55
                else
                  if natLeBool 18 k' then
                    if natLeBool 19 k' then
                      0x1c7d6ecc349d33cfe1d2f7b0b4203f7e960ad89cc22c1e
                    else
                      0x14564992e4549fefd45112c612ae21e160fb67817427af
                  else
                    0xe67656093436c4ba1fb407afdd6e51cc0c37f511c5703
              else
                if natLeBool 14 k' then
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      0xa1cb1e55f64b5421947201027a2590f84936d49e1c794
                    else
                      0x7074832d31b12dc6a9526a172ddfb4e3cdace96388041
                  else
                    0x4d460f21bafb9de750102906a59da87dca2486ab92dfa
                else
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      0x3466eb3d9dc7add8138464f10cac3f0f2a5e9035f9a81
                    else
                      0x22fdd58e36b9c05516ebea3863250a621aaec420f381c
                  else
                    0x16f1474e551cb8a9b7b427dd3523e896869763732e00a
            else
              if natLeBool 5 k' then
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0xeb70f7a9249d19d6f48acf84bd22e2a46b2c5dfe173f
                    else
                      0x92fbcd675c54940299e0811058a6c3793a2b462f549c
                  else
                    0x58b0a03daee15e1062badf6152809b2ad15307733861
                else
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x333254a6744a8b4bbdd5168438d610d67e70f6b8563b
                    else
                      0x1bd2ef43e7f55d22671341b7fef11df7c85ff1bd265e
                  else
                    0xddad770280c336ba34bb0941889d5a30385c5ee8c4c
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x60041963ff025d8e51f70e4bc3fc54594937eda53ec
                    else
                      0x202d9ffddc48f94eb4a9c65072acd4830faa51e1db0
                  else
                    0x5fd1b8237d53b8f77f51f85a121fc98d6d48ecc079
                else
                  if natLeBool 1 k' then
                    0x31d3bb89c996c5f7bf6f825789391a7335b3527bb
                  else
                    0x2581b4922123aa97fffaa91651afc6971b38cdb
          else 0
      else
        if natLeBool 1 b then
          if natLeBool 2 b then
            if natLeBool (k' + 1) 23 then
              if natLeBool 11 k' then
                if natLeBool 17 k' then
                  if natLeBool 20 k' then
                    if natLeBool 21 k' then
                      if natLeBool 22 k' then
                        0x1e9c7a88a7545dc8b4bd6ba4383a46aaca8995f62f05
                      else
                        0x16470694ce3d17dfdd97d54c2bb8c875e37dd0df5d99
                    else
                      0x101ecaa2d4ecb5ceb04c5fa432f40211bf921033d4f4
                  else
                    if natLeBool 18 k' then
                      if natLeBool 19 k' then
                        0xb97714cb4058a5a5a26ad6ae3733f60cedc1c27718c
                      else
                        0x846e702387eadbc769a9c6951b0b96a0c92ed4b6a31
                    else
                      0x5dd3525523ed11009346d6d6cb0e9a63327b84f8ab1
                else
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x41e41cc6a36d8eaa5fe63beed93fc1ade5a297a5c79
                      else
                        0x2dd05a32a4079d01e38d9034ff4c29b54ad62ca9c91
                    else
                      0x1f7e22e37c8dde5c2441b3738c4e0350ac2eb1a41ec
                  else
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0x155d6064a4dbb00f194a7242c998408226bea9406cb
                      else
                        0xe45ba59ab644fea400fd623ee4f305226f9a63ce5e
                    else
                      0x95cb1078deafc35fc069b3362aff99f5532b4ab5bc
              else
                if natLeBool 5 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      if natLeBool 10 k' then
                        0x601fb35feaa357e01b793ef04f329867b1c2d7116e
                      else
                        0x3c0ad9c8c9d7436fb2a4553c8cafe88a7512879523
                    else
                      0x244094d96c2e13f8d2528f5d1bb4e6de2085042ef2
                  else
                    if natLeBool 6 k' then
                      if natLeBool 7 k' then
                        0x14f12263c079428a677837d4e540f1adb78f654e68
                      else
                        0xb642a1adad95b9e2dee582bc51cb78cef131c5b22
                    else
                      0x5adb12b10d6981653f1d9d81c6a115bae978082b9
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0x276988e80fe3242cc0a2de48a64d9b37b297150f4
                      else
                        0xd3d6d9bbd2123c58ab6edf50246edb836b8b5b82
                    else
                      0x279bad698fab053dcc4bbb4f2facb09ccfc95265
                  else
                    if natLeBool 1 k' then
                      0x14c3d36db6fe3d73f779d28007bd109f8351a00
                    else
                      0xf5b00bb7f944a91530b1340135b1257e5343
            else 0
          else
            if natLeBool (k' + 1) 23 then
              if natLeBool 11 k' then
                if natLeBool 17 k' then
                  if natLeBool 20 k' then
                    if natLeBool 21 k' then
                      if natLeBool 22 k' then
                        0xca19d7a761f21d80926119cc1087fc197c5c14836
                      else
                        0x92a63b2de5217f84314ec1fed0db6f60b8d7d5a03
                    else
                      0x69ce47c08733bb49b2a757e4f75b7f1eda8bda0ee
                  else
                    if natLeBool 18 k' then
                      if natLeBool 19 k' then
                        0x4bdb5b0112b71a7efc6e008156e9cff25d9480d2c
                      else
                        0x360131a580aae468288e1396a4660d03ee71e98b8
                    else
                      0x26259ae82ebaca100bfc4003d610308ec31b9f9c6
                else
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x1ab566758f3f90a8a08acea00518c6cea4a0e4ef5
                      else
                        0x12837ff355c67c63493063ef5a92a8421665dff00
                    else
                      0xcafdc69d26a9e490477e990eaa2bd408129ff841
                  else
                    if natLeBool 12 k' then
                      if natLeBool 13 k' then
                        0x8946760ae0ccaaf4c9301ce75c25c0ab76527194
                      else
                        0x5b68827fc6a5973c046b891d66aaf4ff9882bff7
                    else
                      0x3bc2a66af56162f460cdd4ff4e2668cccb836a34
              else
                if natLeBool 5 k' then
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      if natLeBool 10 k' then
                        0x26374f8f844dedc714083e934405dab836416612
                      else
                        0x17c8b98d317f0b8468b08e934c9956866d0354a5
                    else
                      0xe4ddfae083563879b3cbcc7ceb7c09fe75c334e
                  else
                    if natLeBool 6 k' then
                      if natLeBool 7 k' then
                        0x83a484b122e80ac58490b9963c1e5a49004dbcf
                      else
                        0x4741830bef1d85fd99d9e43ef3c302b588a4d5a
                    else
                      0x234f56fa59525a6c962f7c99c60013661f4be70
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      if natLeBool 4 k' then
                        0xf318897fd8b7cb017a71de39eb3bd4b237caf0
                      else
                        0x50836cbb290ea22cb4a2ef1f4de9d016380bc6
                    else
                      0xe61bb4b9beb360699cdb59da48c223395ac04
                  else
                    if natLeBool 1 k' then
                      0x32d5092b18c0dc252270a776e92cd868e9b4
                    else
                      0x0
            else 0
        else
          if natLeBool (k' + 1) 23 then
            if natLeBool 11 k' then
              if natLeBool 17 k' then
                if natLeBool 20 k' then
                  if natLeBool 21 k' then
                    if natLeBool 22 k' then
                      0x4c1823fec58c2644beb9d9a45af5a8c224433ef
                    else
                      0x370151f433336f2610b71d51e6c9a0702bf22ed
                  else
                    0x2786137caaf0f95c189723fad71ef5fb3d09571
                else
                  if natLeBool 18 k' then
                    if natLeBool 19 k' then
                      0x1c36543c188d30036ca1d8f211c09a7602aa590
                    else
                      0x13fd7889c08bbb2602160322181eb92ad97971a
                  else
                    0xe0c3a958be1969029dd6ffdc89d37a49c4c9a0
              else
                if natLeBool 14 k' then
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      0x9c7c468864e44addd13f7a874d72d1125e7abb
                    else
                      0x6bccf810c54da3a20e92b2585400a6fcf4eca4
                  else
                    0x495d9dd11645395d44219f3790c67936e77f04
                else
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      0x313b756f98718546d26749e228611806de99f3
                    else
                      0x207f0daa55c314c94547e5fca33c12dce66842
                  else
                    0x15083ef242d4ed1e6218e8f5b40d159b02f648
            else
              if natLeBool 5 k' then
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0xd4ae8812a8e8f28be1a4d42ad27f2e61235f6
                    else
                      0x8286b7b887349bd4d14628adfdbd17baecea3
                  else
                    0x4d2d00b72be72c5601d59b26dcb3a82e99495
                else
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x2b73b11d163fc3c93899b01a534e814cef554
                    else
                      0x16deaba1a2c18e331c2c93da75470e54b24d3
                  else
                    0xae5e95b4a4366b971172c70dd279f16ed794
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    if natLeBool 4 k' then
                      0x46a3a02b176d07dfb1f8ca8d921a5cfd5056
                    else
                      0x14f5612e777b275244c399e08c11ccc9c39b
                  else
                    0x2dabd5b257ebc088feb0cc36e1949aa3af3
                else
                  if natLeBool 1 k' then
                    0x744594b29fba88f7ad8d18b530df54f0b
                  else
                    0x0
          else 0
  else 0

theorem seed_ok_22_16 :
    ((List.range (22 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (22 - k')) (valT_22_16 11 k')) = true := by
  decide +kernel

theorem blk0_ok_22_16 :
    checkBlockStep fullLow 22 16 0 (valT_22_16 0) (valT_22_16 1) = true := by
  decide +kernel
theorem blk1_ok_22_16 :
    checkBlockStep fullLow 22 16 1 (valT_22_16 1) (valT_22_16 2) = true := by
  decide +kernel
theorem blk2_ok_22_16 :
    checkBlockStep fullLow 22 16 2 (valT_22_16 2) (valT_22_16 3) = true := by
  decide +kernel
theorem blk3_ok_22_16 :
    checkBlockStep fullLow 22 16 3 (valT_22_16 3) (valT_22_16 4) = true := by
  decide +kernel
theorem blk4_ok_22_16 :
    checkBlockStep fullLow 22 16 4 (valT_22_16 4) (valT_22_16 5) = true := by
  decide +kernel
theorem blk5_ok_22_16 :
    checkBlockStep fullLow 22 16 5 (valT_22_16 5) (valT_22_16 6) = true := by
  decide +kernel
theorem blk6_ok_22_16 :
    checkBlockStep fullLow 22 16 6 (valT_22_16 6) (valT_22_16 7) = true := by
  decide +kernel
theorem blk7_ok_22_16 :
    checkBlockStep fullLow 22 16 7 (valT_22_16 7) (valT_22_16 8) = true := by
  decide +kernel
theorem blk8_ok_22_16 :
    checkBlockStep fullLow 22 16 8 (valT_22_16 8) (valT_22_16 9) = true := by
  decide +kernel
theorem blk9_ok_22_16 :
    checkBlockStep fullLow 22 16 9 (valT_22_16 9) (valT_22_16 10) = true := by
  decide +kernel
theorem blk10_ok_22_16 :
    checkBlockStep fullLow 22 16 10 (valT_22_16 10) (valT_22_16 11) = true := by
  decide +kernel

theorem blk_all_ok_22_16 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 22 16 b (valT_22_16 b) (valT_22_16 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_22_16
  · exact blk1_ok_22_16
  · exact blk2_ok_22_16
  · exact blk3_ok_22_16
  · exact blk4_ok_22_16
  · exact blk5_ok_22_16
  · exact blk6_ok_22_16
  · exact blk7_ok_22_16
  · exact blk8_ok_22_16
  · exact blk9_ok_22_16
  · exact blk10_ok_22_16

theorem root_ok_22_16 :
    ((List.range (22 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_22_16 0 k') (Cell22_16.scalar0_22_16 k') else true) = true := by
  decide +kernel

theorem rad_ok_22_16 :
    checkCellRadii fullLow 22 16 valT_22_16 Cell22_16.rad22_16 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(22, 16)`. -/
theorem cellScalar_ok_22_16 :
    checkCellScalar fullLow 22 16 valT_22_16 Cell22_16.scalar0_22_16 Cell22_16.rad22_16 = true :=
  cellScalar_of_parts seed_ok_22_16 blk_all_ok_22_16 root_ok_22_16 rad_ok_22_16

#print axioms seed_ok_22_16
#print axioms blk0_ok_22_16
#print axioms blk1_ok_22_16
#print axioms blk2_ok_22_16
#print axioms blk3_ok_22_16
#print axioms blk4_ok_22_16
#print axioms blk5_ok_22_16
#print axioms blk6_ok_22_16
#print axioms blk7_ok_22_16
#print axioms blk8_ok_22_16
#print axioms blk9_ok_22_16
#print axioms blk10_ok_22_16
#print axioms blk_all_ok_22_16
#print axioms root_ok_22_16
#print axioms rad_ok_22_16
#print axioms cellScalar_ok_22_16

end Uniform2754.ChainDetailed.Product
