import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K0N66

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,66,29⟩
def factors := Factors.ofNum 4265 5142 4425

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d342fc2fd453a9c000000000000000000000000000000000000d542fc2fd453a9c000000000000000000000000000000000000d742fc2fd453a9c00cf93bb3bc96894300cf42fc2fd453a9c00d193bb3bc96894300d142fc2fd453a9c00d393bb3bc96894300d342fc2fd453a9c00d593bb3bc96894300d542fc2fd453a9c00d793bb3bc96894300d742fc2fd453a9c00d993bb3bc96894300d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨48,65538,0xd574eac896fd0a900d547020739cae8b00d5f1b88a1cbbbc500d5b48fb50d84e8600d74bb2c88c27aa000d7217f0a91c705d00d7b89ab3628b45e00d77abadf3b650e000d91dda3ee74ec9300d7c64230198ddfa00d91ec203d6073dd00d31a6838e0c7170⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨40,65538,0xd77aed4db45461d00d77d7ced8cf8f0000d77f2b85f60935300d741072954dc90200d74e6aaab3dc4a500d7560b9cd33963c00d31cc8afdb73c0400d50fef49b6d8dbb00d5563e83756810500db7d7ef940ee87d00d75ea5fac4794dd00db9e655239e575400d77a65aff5e30e700dbb05e7ff73e86100d78050e29062ecf00dba18295877f22000d75ae2e1c89fee100db448ad56276a1f00d5814630799ddef00d72dcee3c32d7c900cde542fe3a7939700d776492406e963200d778d8c3df8df1500d77a875c489e36800d73c8caa0ebcfda00d749f02b6dbcb7d00d751911d8d19d1500d30eb7f8f94999500d508e6ee45c3c8500d54f36280452fcf00d9086601b8e495d00d75a9bf1f2e3db800d91f973a78ccd1e00d775f991eb5e4d900d92c8a1e81165e300d77bacb8e2f7ee400d922f030e51db6900d756686282805b900d7c3d72e46b8e0d00d57a3dd50888cb700d38dd0e9503c65d00cdc686253a8a7d8⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨46,69068,0xd707741f6d610dd00d709e37612aa3320000000000000000000d5519c1c56c60ea00d562f1a4ede0fd50000000000000000000d119a4036e7e7c200d1bf3d6b32ccefd00db997a791f9628800d766a6b546c3e3c00db7adf616d06c8300d746d4d615d745100db467ffad48eaf000d70b8ee1edd4b6b00d9f4cd2726a77e900d56e3059bc3957500d922ee76119de0b00d320ea50bdffdad00d35b86b17475b4e00cb5aefba30d74430000000000000000000d5fec235e780bc300d701c9931f5a8f60000000000000000000d542c4aefc0490c00d553ec426cf494b0000000000000000000cfd3a935ecb8f2e00d18d437854eca9600d91e925535ac87b00d75dd590edce43400d909f12417827ac00d73e40abc1a746500d7cbaabc3f2af6a00d7037050f0edf4200d761f54329f2c6200d55f0dcd7d6a9c200d59be2af3574dcf00d30743a63976e6700cfdf863b62cc14600c9ba1cce2a91eb0⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨44,76496,0xd50ea7172ceaf15000000000000000000000000000000000000d33032ae1be7843000000000000000000000000000000000000cf1b40c9449247700db1513ae0bae59600d5d4ad823638db100d9cddabe0c95c1500d57e9caed877fdd00d960aadf207bfda00d511362f778195200d7d7c24251fe79a00d33f021518cffda00d5d0fd4f160ff7b00cf933847d70cca700cff9128ae49f9d700c7b6a572eb4dae1000000000000000000000000000000000000d3f8dbd9881a157000000000000000000000000000000000000d311b0ff77d4ee2000000000000000000000000000000000000cda08aa8c3abb0d00d78670ccb376d4f00d5bed77e89434fd00d746abb2e44d71300d56a3770d695a0700d5f47061739863800d3fdd6bec95616100d5504443298824500d3200f4205aa83c00d34c5349a0b12b800cf42825e0a75fca00cd5fc9429e671e600c703029048c51c3⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨167,81978,0xd58d067ffa94a2800d3aa1bf5b81dd0800d536f194255a9e900d33f69837a23a8b00d3b89748450041700d194f5f1e69c53d00d30e833d27453c400cf8e505d4f27d8000cfdb76322f87f2100cb5a973b27f33f000c9b818226e40ab000c31338bfd936ebc⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨369,86197,0xcf0d3bb39a655d800cf1465efd96ba6e00cf191a9c372d9a900cb934ef122df40000cbcba1e700c934000cbebb9a118f39c900c50e76c3b9e98b800c74ce8ca778ac6100c7b832eefd8db0f00d5aab41d072eb4a00d1580acfc53e56900d536c8244abd57300cfe5fb86ba44c7d00d3906cd309fd29100cf1c4f589829c2900d1ae7c563d3b7a800cd000b847ab573c00cf31ecefff1f89c00c7f9dc71038728200c77760ef5602f0b00bf2eea440b763d800cf0de3fe4d6657800cf150e3a8c6ca1000cf19c2e6ea2e94a00cb94aa125802c5f00cbccfd0835ecb9f00cbed14c24e1722800c511f192905489900c74ea631e2c045100c7b9f05668c32fd00d51063b61c4351800d158c3d72a52caa00d38eeb25fad6d5f00cfe704688e0198700d3021a4dec0d84000cf1cf7a34b2abcb00d117b05ed8ae28e00cd00b915154736b00cd931b9406eb31f00c7fb99d86ebca7200c5d2ff01ca8b73c00bf32a1616bda769⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨425,89091,0xcb6c66a5795333d00cb755c3dfbd45dc0000000000000000000c9170176a01057000c939f5682ae28d70000000000000000000c1d52aff82a7a8600c3ce022f808337b00d3353837d4968ad00cdec202a6be00ee00d1b3fd3d5c9688100cd501fc5acbb86800d10fe273bacbc4400cb7b959278630ac00cf1f2503972117b00c9512bab105074b00cba5b87cbe3202600c542e89d810d79800c3c9485f1a61e7700bb8492de983babd0000000000000000000cb6df4bd0a6bda900cb76ee39d5b09fe0000000000000000000c91831e4cbd02e500c93b33c085852d80000000000000000000c1d68768640c9cb00c3cf399517da0e800d18bb433487744300cdee3440477b70d00d1187d7b9da17e300cd51887b83842d600cf5f1fd648d12af00cb7d2a35154316800cd75278c079514500c95272d7d9f97d100cb144487199f79900c543ae4b849df4b00c32640ee1162ddd00bb5f657b92bb8ff⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨476,90471,0xc7ea25a6573ac11000000000000000000000000000000000000c5883e87e9098c9000000000000000000000000000000000000bf9be1a0c99d44000cfa5df354ba24cb00cb4da1b7ade338200cf251f1360a2ea500c9c131e5cb3643600cd68668077e4b0e00c7f3727be2a3b9200cb7780f3730fd9b00c5af8857d22379d00c90d38da2eceb6000c16459a57fac49a00c11f8436d939b9800b7ab5d54fab53b3000000000000000000000000000000000000c7eca3cd7778d0c000000000000000000000000000000000000c5898e5621e0f20000000000000000000000000000000000000bf9625494f4333900cf0e396407b227100cb4f9cbc4fe721a00cd798b6b1c2b30600c9c3bad8e23bb7d00cbd1cfda3b111ee00c7f5f874618bb7700c9e835bd0a2ef4100c5b0f1a046b24d200c760b425fd5a62000c161d94a5c957bb00bf6c179c40e5db600b77e002802e14d2⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨514,91421,0xcf3a78c9b59572800c7c2580d434c06e00cdafeb98f5d9c6900c72aff0651a89e300cd04ce39419fcad00c5448b4bd44a1e100cb06fd2a14ac71e00c307bb64597d11d00c75dcd21a89524300bd5e7901f8edc7f00bf67ad0464c412300b39b82f52fbae4f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨773,92706,0xc1709a69f3c0f6900c17c16677a043f300c183a14e468516100bde3733c89cab7000bf1704b6d84f69000bf2c4484f02bb9100b758ec59e5bafd700b964c69762a17e700b9d1445d571a02400c96e150ee1387e100c51ea8313aa66c400c7ee3c404d151d500c3753be2328123300c72287a52706f9900c188c4d0e97edbd00c5190a6d7c8fa1b00bf39c06cacde9a500c15b79add92331f00bb09d5128f3df7e00b974ceafc3b3fe900b1528b1431e876200c1709a69f3c0f6900c17c16677a043f300c183a14e468516100bde3733c89cab7000bf1704b6d84f69000bf2c4484f02bb9100b758ec59e5bafd700b964c69762a17e700b9d1445d571a02400c96e150ee1387e100c51ea8313aa66c400c7ee3c404d151d500c3753be2328123300c72287a52706f9900c188c4d0e97edbd00c5190a6d7c8fa1b00bf39c06cacde9a500c15b79add92331f00bb09d5128f3df7e00b974ceafc3b3fe900b1528b1431e8762⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨411,93579,0xbdc63ccc344108400bdd3247eb1cf8ab0000000000000000000bb3c33fb8bbf7a300bb6875b12ebe2780000000000000000000b51418a2f7cc1dc00b5f66e07e67a71400c5c2027642ac2d700c15efc9b920203800c52d3a8ee2035d600bfc57e7b1fefce900c360d2093373ee600bddc2084cf30e6c00c15b02a21cd452900bb85e901cc692a100bdd43e3d03831d000b75a0bf5cf3bc7200b5fc1cff1aa18b500ad9b631460d37780000000000000000000bdc63ccc344108400bdd3247eb1cf8ab0000000000000000000bb3c33fb8bbf7a300bb6875b12ebe2780000000000000000000b51418a2f7cc1dc00b5f66e07e67a71400c5c2027642ac2d700c15efc9b920203800c52d3a8ee2035d600bfc57e7b1fefce900c360d2093373ee600bddc2084cf30e6c00c15b02a21cd452900bb85e901cc692a100bdd43e3d03831d000b75a0bf5cf3bc7200b5fc1cff1aa18b500ad9b631460d3778⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨481,93565,0xbb200dce4be119b000000000000000000000000000000000000b7b372e3f8b081d000000000000000000000000000000000000b1d52676c3027c900c3129d59bd33cfe00bdac64b5b1e9e3900c1705f373b4bfa700bd15b4018df0b9600bfb24ef81d2824e00bb26320475edcfa00bdb0a8038a3519c00b7e34f2146c6ef800bb288272d18cb3500b384482908a4d3400b3368d2799f5a7000a9d03f8803113c5000000000000000000000000000000000000bb200dce4be119b000000000000000000000000000000000000b7b372e3f8b081d000000000000000000000000000000000000b1d52676c3027c900c3129d59bd33cfe00bdac64b5b1e9e3900c1705f373b4bfa700bd15b4018df0b9600bfb24ef81d2824e00bb26320475edcfa00bdb0a8038a3519c00b7e34f2146c6ef800bb288272d18cb3500b384482908a4d3400b3368d2799f5a7000a9d03f8803113c5⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨575,93411,0xbf513dccf9d505d00bb0739a8da9fe5e00bdc4db3249ae16500b9557dae867588600bd0a7de1659f54200b767f85c784065900bb0602fac0f71a700b51c87edef41a0b00b75652ed03eced300af824b50505833c00af5e5a3bb0b35c200a5ce8405b7f79cc⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨338,99043,0xb3cedea0a9b16e700b3dd400d5e7322400b3e6b1e81881f7900b11e7c6b347445f00b14a1becb1f372200b162f7045d7c82d82a97b6a87fd3291e00ab8c163154fa76f00ad044ce1c9c463500bd2bc18399c404700b79b1a1fc04cd4c00bb7a95dca65b50800b5f4a9d3adce0df00b9a05fca0fe7a9a00b3ed212cb4d433c00b779ac5a8fdfa9900b172bcceaef409300b3baa40118be3f700ad2a66f07ee8fc700abc78622cc233b300a355b7fb0b3a8fa⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨315,100199,0xb120d63cf32e72e00b128ee89f9f40380000000000000000000ad7b41492aa096c00adaf5296863a9bd0000000000000000000a73a339ac6c628300a9196547392b30800b978254ed025c0500b3fd3c00e5743ba00b7d68494d8c662600b33382c68502b2100b701da8b8e0220c00b12e9135f4a767100b3dbb87c98c5fa900add1f6288d98b6200b12e25768fe447300a984f8be76e447400a938537a9332935009fbe6ff193ca2cf⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨374,100430,0xad73f53ecde901a000000000000000000000000000000000000ab07e8a6a64708a000000000000000000000000000000000000a50f221ef56476f00b5d8620d912cecd00b13d0a6bb39329800b5275381e2e071f00af7f559ea1b185f00b34511d4cf1941b00ad7bb96732c223700b12ebf3cc05426800ab243f275a6467800ad84cd7d67b5e6d00a5b8fcb597cb53f00a58ac86a49ca9fe009d019a90275cb79⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨444,100675,0xb32d157d9b4296100ad9021d412a33ee00b177535e02ac73300abe2272c7b01d9300af9ac3faa65fc1100a9d9766c2bfd03c00ad781b0dddae89b00a75dbd07e31286f00a9cbabba71a4bec00a1c594e7bc6fc1500a1ce7c6f861054600990d3e2a33ab248⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨303,101722,0xa70f3ab31b6114800a7179b35585a69400a71d1ba90ee7a4800a34b23203ce93e700a37c97a72380ab100a398c572cbad14e829bc405023924927009dcaf7157c0f81f009f2baff2744e49f00af82501e69a690500a9f9d3526b88b4f00addb747a820ecda00a92c3ec6f0d94f800abfe3a2095c745f00a720db3ab37ab5500a9c4fc44dec33b700a3aaa7107bf8d1e00a706617e5c89309009f56a73566dd983009f19b9da3feef4c00959d7cb4e913aef⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨282,102484,0xa3568bd142d030b00a3600398859ff6b00000000000000000009fbe4deabe65ebd009ff9d794eba579c0000000000000000000997db939dfea4f9009b4e06a7c84c5b700abe484a0ee9524100a739ecd29c835e200ab288a50d613f8f00a5732e5c80aefe000a93e9edb1bdd85f00a3669ad08b411f300a7211cf5feffcf800a110b7b1674e5b500a36c442beb1391d009bc87ef06448458009b8a2356e80e0ff0093136fc4be81316⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨339,102438,0x9fbf9691030ab610000000000000000000000000000000000009d3bd28085b122f000000000000000000000000000000000000974eea46d38c78b00a932385efccf96100a38a2e7d8e941a000a777b8f1acbb39b00a1d3f7f4e7b09ae00a596b0ec28946cd009fc8bef816f70b100a375c55194d9736009d5c8c1abfb683c009fdd9c34f34361e00990a3629f4bb7a00097fe8f868b39e0c008f452fc26a8cd81⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102486,0xa58a53d2a66ffcd009ff75db1c9e156f00a3e35327a71df87009f2a67326aa63cf00a304af48557a63a009d21786454219c9009fd86ca86a54bb90099a9e61ab7c32cf009d209475748236f00951af6e49380a8600952fb657f74e464008b43f575b5b34a0⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103070,0x99448fc6914cd2700994e5e3a2cdb114009954e99390fe5de00958811c68d52e490095c2283366179370095e2fec26a0f950008d75e153b1973c700910080b4d5143be0091522f5bd2a2c2e00a1e8081510e284a009d3643d2b79338200a127f8e652a12de009b6b16aa52b0dc0009f397f75684854d0099593f0b8ddefad009d12f855b2f96f20095f7a1df71518cc00993a11a747a0f5c009185fdd8037cb88008fb7de0a5af804f0083919cf81b83b14⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103670,0x9576268c3cb40fd00958134b9926d7ef000000000000000000091cb3e75bfceb030093085d2525ac71a0000000000000000000894df3e6ec8868b008d0e2036e2ea9f6009f1982d4cc00a05009964a6a25f8c66f009d539c8aef0609300979f5946342c44e009b669044ec8ede1009588c9eb61cb76e00993d346f9908a1f00931f207e548650f009577ebb9f8a0ded008d9b81a013efee5008915478d7bf2c5b007d0a1f55f30d9ec⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103955,0x91af00a6b1801500000000000000000000000000000000000008f0ea7b00cdb04d0000000000000000000000000000000000008550dacf6f192db009b4127b0bad1b660095966065ac62ae8009982020f5b528e60093d74ce74e8f2cc009794eb69bab500d0091b8fcf88f8f75d0095607507900e20f008f32fff484f6bb000918a635c7604cd600893c3d5fd2f5a09007fea5e1f0ccb17700000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104906,0x976799d8ddc512c0091c54b87dab17000095aa99e36de4e5d0091028b51792a20a0093b3cb2fa8c034b008dd0e7afd3ea5d40091653616e8a2b8f008b1d08155ff5b22008d5006963f74c830081877c8c0abb0240000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107416,0x898846354e9800b00899dc4f6e9eb4ae0089a9f0a4991ad540085257292ae3b3200085868fcb6451b310085b65f70a34f0c60077e3bcb134c78b0007d27c4d6068fc53007d94e6547a63ac900937ecb37a773ec1008dddbce0788e5b40091b7eb4d44b14e7008d05f914b662fab008fa7459832261a30089b23b9a61bd823008d34d1153c5f3920085d493dbbdedcb400879aaa545e3cf02007dd56acc1993e660000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110765,0x855aec4b0c2a94f00856d51f91cd856800000000000000000007fdb1efe0067250008147509ffdb0ac70000000000000000000736c5f0bf514050007930fcd5f9ac83c008f7506cf740086e0089cb75076a83aa8008d9e2c4356da2a70087e48c9921f1a6e008b7ca86928e29b000857983c43fcec8300890a23b83134c8d00817e947a10e7e7800837de9184d56d0f0079e40c5f329d6520000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113418,0x8130a046964de5d0000000000000000000000000000000000007bc53078ae19ba50000000000000000000000000000000000006f77ba70569221f008b528106aa91c0600859ca8f4dc228f800896ea74e2f13bac0083a79db1d932081008747546b8fce61200813e1b18f52c5be0083bfcc8359551a4007d3028e7114a7a6007f53f44e7394ed200756c9b1096dfe180000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115338,0x8724a3470c03d180081621e3413b5c160085373b8a0510941007f64206b21a446100830ef0cb633d1c7007d01f4e9e9a3834007f64d7659b9c0cb0077ad4e372c3d607007b01b83a9d9b251006bc12cadee184270000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 10920050268178543967531911462041992349170953063523634359462093637

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K0N66
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
