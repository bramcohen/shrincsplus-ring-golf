import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N57

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,57,26⟩
def factors := Factors.ofNum 4288 5284 4467

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34be791d5b5a9900d34be791d5b5a990000000000000000000d54be791d5b5a9900d54be791d5b5a990000000000000000000d74be791d5b5a9900d74be791d5b5a9900cf9ee1764b2314000cf4be791d5b5a9900d19ee1764b2314000d14be791d5b5a9900d39ee1764b2314000d34be791d5b5a9900d59ee1764b2314000d54be791d5b5a9900d79ee1764b2314000d74be791d5b5a9900d99ee1764b2314000d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨60,65538,0xd5cecd62e75fd8b000000000000000000000000000000000000d72d54b422e4c0a000000000000000000000000000000000000d75ebb42c48757200d90d31cee0d7b4f00d5059a79a27243100d9674d6cd7728c400d55d4f762fee93700d9df031114368d700d5cf4f18c495fbd00db3e5c56ad41f3800d72ef78bb88294b00db9ee924d8b9a5b00d76adb43f0a0e7500dbb7980afef3e4a00d1b37c86efbac30000000000000000000000000000000000000d72659d65e6dd58000000000000000000000000000000000000d77f12560143639000000000000000000000000000000000000d7bcc70d857891b00d57adffab24997400d54cf745b0feb7400d5f9a6fb49fcdf100d5bc7dcb5cfe2ab00d750ea44bce622500d726ad80ccbd60f00d7bf3c6b9e3db2800d7812ea89e063e600d9217d3afb4680800d7cc6b57089c8be00d91eb18c6afc8c300d1de6a064a68b07⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨165,65538,0xd7a18ae8c8ba6bb00d758c5b023fccbe00d7c5ed53024496300d773ccf3474d12f00d7da19c5d2dc43300d77915f8a8f7c0e00d7cadf268ab776e00d7535f4ad5fd7c800d763edc4c83c6c000d56cd534c29b93e00d345beb25843ba400cf4655d8c26811e⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,69151,0xd5e651bcaff46d800d5ecfdb7250d25a00d5f15f777c0d84400d522ca633b261b600d53ac90606e8ecf00d5487503811713a00cf4044d248c4ede00d1703754abddba800d1e12718e586b5200db845ff3776d92800d753a8ab36cd50100db66050c916006800d73440b32ff066800db326f4eeaebdca00d5f45bb559e9b4500d9d016344218c1d00d55121fb5fd23b300d9083ec29bbc51900d31322ab638293e00d33b640cfb65e3c00c944aa77e60975b00d5e3982f7cb515a00d5ea4429f1cdcdd00d5eea5ea48ce2c700d520bdd63830d0f00d538bc7903f3a2900d54668767e21c9400cf36ed007dbeb0700d16b8b6bc65a9bb00d1dc7b30000396600d917574afe8462200d751f007f496fbc00d9024a90cc7d8b300d732a9ca74cdc2000d7bb6b1de4794e200d5f1a22826aa5c700d7512174437eaa600d54f156e5cdcf0b00d58089b5b68d3ed00d310ccb6f0c104700cfa83be31d2a96100c931ddf096d8b59⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨596,76474,0xd3d80aef921e26800d3def0393e9dfcd0000000000000000000d1e9be2723328a000d30887ead3767610000000000000000000cbca8ca79d7524900cdda25b686ec5c700d9f3a8564a8db3500d5a5aac37b77ca700d99e3525eb806b500d55647ea7d13a5300d939b190a72bae900d3e3b1345557a5e00d79dfb2076a697b00d3157223169efaf00d58a9a93c92040900cf4f7dd56c8dbf600cdb434abb053f9800c57bbd32920725a0000000000000000000d3d1fb499e45d4900d3d8d8828bca16b0000000000000000000d1e14eeb7a1fb0700d3043b4626200360000000000000000000cba8fa491fa814b00cdc7ec2afc5c69400d769da06b3b984600d5a11eb9a3feb1800d72d246afb3aef800d552677c2353ee000d5c97f76a8c057000d3dd93feefeb45000d52f3e6730d4f9800d3111826a64fbd200d321f925eca593500cf45f0575edcd4a00cb355e071306f2d00c5376ad53eb7ec5⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨482,81741,0xd181164f05a5027000000000000000000000000000000000000cf6bc5b649e9090000000000000000000000000000000000000c97af0c8186780200d7eb9464ec780b100d394bc58e87409d00d77be839d4e081e00d330f33f361692600d7083a0308bceda00d1862cdd6eb7b0100d539b8d8d5da89c00cf865821af86c7a00d1ff55e1e837d1b00cb5d38f38ff594b00cb031d54a32e66600c170d91aecc89c5000000000000000000000000000000000000d17800f34fc694e000000000000000000000000000000000000cf5fe4146079194000000000000000000000000000000000000c951ee28e9aee0300d565a1ec2e7a7f100d38d4a3b1c7452600d515a761c1fa83c00d32ad978ced86b200d3838c4ae3120fc00d17d09ae87e603400d1cebd90307d1ff00cf7a307ab54d27800cf7b40b15e2d3d000cb4652ce28d9f7e00c7732d5a8aa2ccc00c12c7dd1d1c98f7⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨453,85991,0xd327af9f86e1ed200d13d910769f6a8700d1b33273b3e212600cfc1954cd8fd0ce00d11b44e4426959d00cf063f9481c90e800cf34064a12d5cfc00cbc458274d6fd6800cbb1383236f2ed200c709c89e155dcbe00c39787f5b339ef400bbdcdad5753042c⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨313,89867,0xcb2d834fa44951300cb36caf98108c6400cb3ce33e1311b2100c77d4d05432a1b400c7bd43e1c438c5b00c7e1b60df37013670bf8f1b39042e3df00c1e9b1736ad178f00c3471f2e2d6a4cc00d318bcb58fd41f800cdbd370f06f6f0e00d186029167405b900cd2a3a99cc63a8000cfd6355c659a45300cb410a3e1599d7c00cdc9ca4d8a3e33400c7f8d6a5bfee7ac00cb0a02f8058137e00c3797993fee341200c1a870f30a17cd600b952d4f82c8b7dc00cb2e40a946c072a00cb378853237fe7c00cb3da097b588d3900c77ea87138d6a7000c7be9f4db9e551700c7e31179e91c9f170bf9701686ec868800c1ec43f79d676e600c348687046b547800d16d011f93be2e500cdbe2209d161ea400cffe3baf67719e200cd2ada8dcae3acb00cf353750ff456eb00cb41c797b810f9400cd30432e02e063400c7fa3211b59b06700c96a9a94d3864e500c37ac2d6182e3be00c11dd1b19f1f06300b95652dc651582d⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨428,92789,0xc766167c41ab39500c77099b9ab222c70000000000000000000c3d38cbce74bf7b00c50e64d782ef9230000000000000000000bd4a32eaba6ec6d00bf4aeeba338c05d00cf64c575675622e00cb173bc1feef59d00cde0133da0674ac00c969dc5e8a4b20500cd183940f6355e400c777eb08fb45f5f00cb0d76655a2019200c526cd9a989b1f300c753eebae7aa1b000bfd5eae1e76249400bf20780f196f60500b5b733b55f3234c0000000000000000000c767a836b193a0800c7722fd50e0a7a10000000000000000000c3d5c0a9dc5beb400c50f8cbb2b720970000000000000000000bd4a3cf8fe0fc2a00bf4c252b3f8d89800cdd0e95a3ad813800cb18668e72f541f00cd3ac840a7a35e600c96b6014eda212900cb71308026b8f5d00c7798420102682900c965f4f9c06ed2800c527fe5496e8fa100c5c9f320fbd5ff600bfd75f6463d994400bd871d70ed090e100b5aaa02fd17ba60⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨454,94083,0xc3afabf65e11dde000000000000000000000000000000000000c1320c96a8e59dd000000000000000000000000000000000000bb165bb3425b9d000cbad07c9aae487a00c74ddd92348e52300cb1d30f6c05220900c5abd4265ebb29f00c94a2f6253c05c400c3b97d4bb7086e800c73e268d612463b00c1583b8f54f824d00c3995310fe9dbba00bbf096269107be300bb5f5317f86840200b1f2b5d824f4bf0000000000000000000000000000000000000c3ba3436c75d666000000000000000000000000000000000000c13b17d27b9c8b4000000000000000000000000000000000000bb2715a0adaa41400cdeb3f8ac9ccebd00c75550ac3979d4a00cd468cb088f609900c5b56a659cfedbe00cb7a11817625a1a00c3c40d9daf256dc00c96c49e4a1dacab00c1615f22ee9462b00c5d4af3cd58a5b800bd0154cefb7c2d900bd924604d24e5e700b1edd339ac33ce0⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨991,94578,0xcb21c1ddc5ef5ad00c399966678700f800c97f20fcfafaa6400c3055c93834a6eb00c7b8272c7f7c86c00c10c2709f61bfc800c5a105ff76b490500bd9547c921ea7a700c1fec96c582625200b7fb5399ab36f0600b9b4de2dcbee29400af1800940b5187a⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨583,100574,0xbd4cd6d1153e9f800bd57b9d3904004e00bd5ee04131f81a100b98a032d89d39dd00b9c8d1fb4a55c1500b9ec9b76f03005c70b1f8c2fa02e4d9c00b502fa9fa1d0e4b00b5552edbcdccafb00c5c85776959b56c00c13701fcb51234800c51b526903c4def00bf73a7926a1dad600c3308279db3633700bd63bf502c4471d00c10c00e0a98d69400bb01a881b077b8b00bd2bca63e5ccdeb00b5877e1b0899be000b51dbffd496364400ab99697d75100d7⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨305,101699,0xb98fbf7d012823d00b99b991a453f1360000000000000000000b5f68e694a7b31c00b720056038fe6e50000000000000000000af8285801c0aa4000b161aa5418a340a00c31401390b9d18d00bd713d6b3b9b05300c1539716878822900bbb5f3ebb6e10e400bf6c4befd37da1600b9a3da8f0de72f600bd47143e62fe55400b7387cd3ad6771f00b98f66f57ccde6900b1ef3beec6f997b00b1709e79484784d00a7e90e4d69a5448⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨359,101839,0xb5f0a589c36d6d1000000000000000000000000000000000000b352b6735285d77000000000000000000000000000000000000ad3ddba2f57131d00bf4cb48fd6217e700b9b9960f14e687d00bd99a0c4048173800b90682c7668805e00bbb9fe322ec7dc400b5fba6e737df0bb00b9916b29e79547800b379e02247b098a00b5f0889cbce2dcb00af0ba292e54fea600adb20977da2b83d00a50b0ac4419a760⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨431,102009,0xbb97a67ab07723100b70c0690f104e0f00b9f4be6de85e56000b53dcf7273deaf600b90cc031b136c7e00b330ae28cae05ac00b5df8e7342c96ea00afb1663172a364000b318bca44a7c9c100ab011e8eadb4d0800a9e0e0e5a94d2a300a103f1ea4e884e5⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨289,103072,0xaf4dd8eeb776a9700af58a0fad8b93f300af5fb5b3363c9f600ab841b8805ee89f00abc16494018b7ed00abe44ffba46d84f70a3d203c7b31e38b00a5f0d774af459ff00a74803910e266ba00b7f6ab5641698bb00b345b82b072287600b730b52d9a24a4e00b17c45731fe70d100b5404aab460dc4600af6488b1b49dd0600b3141e69f35f5be00abfa789bd5b3f4f00af2ef8dcc4b1bc800a778b9bfdf3f98900a7195d61efe14c0009d7dcbb0f991a3e⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨256,103905,0xab938d97b8362b800ab9f62e3db442220000000000000000000a7f3243399d3bfa00a91d91ad7edbf530000000000000000000a1829d35acf579000a35a6afc98cb1af00b52e5cee090c69800af83d4cf6d2532500b36c502633dba4900adc2947eb22b27200b17f02b8991e32e00aba7a0f4208b46500af513e4f6ff841600a935890b03c614c00ab9453b7bb7047600a3e30cef550017a00a37cf67c44e77940099ee74222f3f172⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨321,103905,0xa7f8bee4018bd5f000000000000000000000000000000000000a55364b312223820000000000000000000000000000000000009f444f66e6a67d600b16d79fdf05d50b00abd1e53af65d50f00afb936761ac08a300ab0f9edb5b2ae3c00add32432a15677600a901e6f1a0b16db00aba0c28313acce100a579ef4f4e9506200a7fc248d6777e5600a10ac0377fa2cbc009fcd453e614cacf009714f9385b8353e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103961,0xadc170bee94ef1400a91c31e75b922f100ad0efd600efc4f100a74aeb4181b18bf00ab1de34a1b0f57300a53827822048f2000a7f678caeeaa93e00a1b70d0855fd26a00a523b91d8894235009d08f1db7b8843c009d03e7b8236add2009300f7b90ce4877⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104586,0xa14e55d62411b6c00a158e90460dcad800a15ff7a741bcf4e009d7fcf03fdace4e009dbbb0a674b308c009ddd8acf38e5ef800953c7adf3b2030e0097cf8a7e959a3f40099344045c8a805200ab0abf0e89079a800a54ff97801e3ac800a93e346ce67eda900a381ee797ec3e6800a74961ff152aacb00a164a4107fed62f00a517b21d0b0ee69009df2d111b745d8e00a12dbe0fd8859ac009964c22defdfba8009759e5b86fa4b4a008b0ac0735460a73⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105196,0x9d74272d36d9f3b009d7fb97ce4d380d000000000000000000099b2b65706e81370099f8c9cf82c38240000000000000000000910f81a613b81150093e076513fc687000a728b45594052fa00a1745948588e75a00a56010a1e48f14b009fa9b716f043b1500a36b7ababa01894009d87ab6eeb4442300a137fdf9931ca0f009b135f404e694db009d60c6378f85f8800957316649b458c2008f756dc969308040083382cebffc52f8⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105416,0x99a07473dff9cd600000000000000000000000000000000000095f680542826cd60000000000000000000000000000000000008d0fca2b4ca371300a346d74129d4fc8009d99c7ad5b0a6e500a182d51180fd3d3009bd33cbaebb0354009f8db542d5a78520099aa9e53411d27a009d51797991422e600971f393bfeb85e900996c6d6bcb6d32c0091188bf443a96cb008720d738739c70900000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106204,0x9f62df9a01d98cb0099bb88cb897cb1e009d9f698b2039fff0097f2a01ebe5ce10009ba13b06aea4f1d0095b72725645f6c300994edd2ff9bf5e800930527826457ca0009531d607aeb68cb00893bde7f7bc16bd0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108542,0x916abf31df5abc700917f0d242d133b800918a8c3c488e76e008d07021ea88d1ca008d5ffcb431a11bf008d8bcb072687487007f864d141dff2680083dd4793e84f11a008546b107c37edec009b7073f113e52190095c844a1f1db2ce0099a2ad90b6ba9bd0093ee3852ff8d57c00978cfef711e309b0091926199a30baa400951c267ff4550d3008da777b296d38e8008f6b68ea7e2c4b300857abf44894c2010000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111766,0x8d3b8c608c7d64c008d4cb9120cc87190000000000000000000879e6dd7833e5ee008920f5dda3b285a00000000000000000007b25fdc7963945a007fec27e36351f3100976001c2b4a1a310091ae7145300683500958303d4095c2ad008fc10769b232f3700935f0fe3f4e51db008d581a6fb26fd11008fe1def5b1770ae0089534956430955b008b4ba955d5b37d10081868d5e251d9320000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114385,0x8910614d0c3d7300000000000000000000000000000000000008382c184254107a000000000000000000000000000000000000772f27988ca5559009339ff17e69a1df008d7c17eabe1aaed009150e511c8742b7008b8205305d728cc008f28c51c1bbc91e00891cd0eaf363cf4008b8df6ba7d3a1c000850789f11bfc4990087225f35b36c08a007d262e34789a5390000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116352,0x8f0adb89972db9d0089409b346023d53008d1903e6b9df2aa00873eca1661d66a40089e257af85fb2810083c50156a239167008736fe437e26c28007f69d7c002b76e70081b32ffebcc1e5200736a6a19668592b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 100355683184555623505751731721060821707530862360408810579501408585

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N57
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
