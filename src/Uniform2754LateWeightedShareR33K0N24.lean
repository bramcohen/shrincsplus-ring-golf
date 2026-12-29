import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR33K0N24

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,24,33⟩
def factors := Factors.ofNum 5607 10967 6336

private def p33 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d5586f8fcea366a000000000000000000000000000000000000d7586f8fcea366a000000000000000000000000000000000000d9586f8fcea366a00d1ae8b73c24c40500d1586f8fcea366a00d3ae8b73c24c40500d3586f8fcea366a00d5ae8b73c24c40500d5586f8fcea366a00d7ae8b73c24c40500d7586f8fcea366a00d9ae8b73c24c40500d9586f8fcea366a00dbae8b73c24c40500d9014856b0e6bd3⟩
private def g33 := p33.grid factors row 33 Table.last
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) (Suffix.last factors row) ck33

private def p32 : Recipe := ⟨850,65538,0xd7793053ebf93a800d74e5e1bdb58f5700d7f76a1e34edb1200d7be5a770a4f5d600d94f509804c146700d927ceefe0eefe000d9bc730df47aaa300d981f28e90925ef00db1df27074d914700d9c8e681a20393900db1077ef4c539a800d17228083342068⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨540,65538,0xd964480888992cb00d966e5f3e9502d700d9689defcc23e5500d9226871499d96100d9300d4433e65ce00d937d36e086eaad00d1cbe89ab8dc71b00d57791c6eaa90c000d70280cb2d6883200dd6e412b9a691b200d95062b4822497200dd8bc375f52a69000d968d1526aa028600dd98d3f78d565b500d969c9b1df4920700dd828ee90cce92b00d93cc250eee551e00dd19d7995f3f67a00d72dc888c700d4f00d575b7a6e5be0ee00cbb8ec73189107700d965aeeb304b02400d9684cd6910203000d96a04d273d5bae00d923c5c87190e2700d9316a9b5bd9a9400d93930c53061f7300d1dc797b18ca7d400d57bb5ff02a48ee00d70492e7396644900dd0ec1ae3a8b75700d9518b6cc96399000dd250488d93368700d96a1fc9733159800dd2f3e7343fbb2100d96b309486faf6100dd1f98edf5c90a900d93e1fa816d89e400dba362254dd4c3300d72fdaa4d2fe96500d506f4e0d2db75200cbc76767a471d44⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨370,69920,0xd7af084a14101d300d7b3a6a98a35ce10000000000000000000d5f48db9e93fa6700d70a77f746997430000000000000000000cf4783af594c82f00d1bc117e0fe83e800dd656eceba3787b00d937c76f9407de600dd44ef7a0ef803e00d9167766ee1baf000dd0fd4b9c733db900d7b6d1d08fbe23d00db8ada1e672cc8d00d714fe4d948222600d993b900220d51e00d351392160b304a00d123de9c9a41ef100c79cbacf8cae0850000000000000000000d7b2cdb828c6e4000d7b7703deb08a1b0000000000000000000d5f9cfef897368c00d70d2712f53fa640000000000000000000cf5502e27ea02b000d1c417a867a92e000dd0afecea74104100d93a237bb61bc6900dbe71a8a092d6f300d918b02f3fe621200db98e307651e68600d7ba9e38acfdf1500db2a7a726b064d800d717b64c17844b000d93244c665caee500d355a024bb8b87600cfafa4fe9ef4ea900c795d7b1c646444⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨403,78122,0xd56fc64d5fb030c000000000000000000000000000000000000d3647e812e64c6c000000000000000000000000000000000000cd0333c7220515000dba68192c45ebf100d762261d303186500db54ea22806ddbf00d716a8b461942c600d9ee69dd8326eec00d57416606708e0600d92eafcbc5a645b00d37cd9f8c6e668e00d5ea962da56a31f00cf2f2b946825b8900cd2adaebc07aaa500c36087170acf678000000000000000000000000000000000000d574d284ce0084b000000000000000000000000000000000000d36a089c414388e000000000000000000000000000000000000cd0c736261cbec600db3e02c6a914e5b00d7667659287598b00db01c99b5cfd60e00d71a3597d94b50900d97759b19f2f17100d5792b05bc6715a00d7ce893b2913b1c00d382905fd3c5d4800d579576095bc39c00cf352671f16721200cbc3bc70c14ac5700c3615444c4cf442⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨667,84401,0xd915a87c49f5c7000d52f2c3a23a43ff00d79e7a71f66fe2b00d3b46b4507a29b000d70fffaf5052c4100d301521826f7ea000d5253dd729c430e00cfb5f516ba77dc900d180d932af6172400c98ff5228be145000c7886c7573b343800bdc5d040cb15552⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨717,89617,0xcf15a4e6a37365600cf1ebfecea28cee00cf24bae02c66ee100cb3ee17a88ee32900cb7ccf8820fbaed00cba018f4757486f00c19762a10893ce600c544c89d2bdbe3600c5c097e54ce63ca00d70889c212b585a00d1a430f0ef013e500d56f5a97c844f3900d118c47683c379d00d3b6ac54b0643a900cf28cde6dd602e800d19d78d55c71eed00cbb67d3dc80029c00cda8193eb697ae200c7062ed601a635f00c37e16eb6bf919200bb060f5f20626ef00cf17b95a743102b00cf20d460bae66c300cf26cf53fd248b600cb42a59744749de00cb8093a4dc821a100cba3dd1130faf232ec1bc86cb3408cef00c54abb746b5a21e00c5c68abc8c647b200d7141e903f6c07a00d1a6a6910c6e94900d581f604bef8fb900d11a7e42240d34000d3cfa27cf3d8e9300cf2ae25aae1dcbd00d1ba699baeed99a00cbba415a838695100cdd5e76c980ce0c00c7092841a16555300c39dcef0e75278500bb0cfafc7b5d7d8⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨757,93723,0xcb2bc59bcfe301a00cb35aa84372234e0000000000000000000c755e44bdc5775a00c798c4bc808d2f40000000000000000000bf1fa45c0b06bd400c180b361fa2669f00d340b0b8e1bb2b900cdf41f0cdcb4cea00d1a92b4dd94608a00cd3e11d0e94aa0300cfe219215d6af5f00cb3c8f354774ba700cdb6554a5e32d7c00c7c579c83d40f8000c9e5f127f4530f600c324cef7a115e4e00bface54b035c4e900b72444b7f0174bd0000000000000000000cb30869e3838a3000cb3a77d6bb27cf70000000000000000000c75dc7f03900f6100c7a0f5abf58ee2d0000000000000000000bf4183e0380541100c18f50dc220a9f400d34fcb5a84e6fca00cdfa71e293f40e300d1c049b6b66077300cd425850d24f60c00cfff13879ce610b00cb4164eb4e151a800cdd563ceb5f901000c7cddbc3e099a0c00cb09978495819af00c32cad3d8ecbe2000bfd085e182dccd700b730a16de593a48⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨801,96011,0xc743d7f100d7619000000000000000000000000000000000000c38f660cfc3a57c000000000000000000000000000000000000bbb8efd2470700d00cf645872affdf4b00cb1312ced1d8abf00cdcda66a80f5aeb00c955cfdcc3fe4a300cd000ea4c78c0fd00c74c7f2d1365d6e00c9cc707f32cb97500c3d0ce4b8c4c85f00c703c977a273d8c00bf03adf0450808d00bbc8f15e5f9c9b800b30314f51dd0085000000000000000000000000000000000000c74c10e33b180f0000000000000000000000000000000000000c39d375f9fc8dec000000000000000000000000000000000000bbeeb3d832bdb6600cf75c51a16645d200cb18bbd191837ef00cde79174d57f12300c95d54d77cfbb8100cd0fbff8299e35100c754d02ff41958c00c9ecdf33e8fe86700c3df3ddb3f10ef500c71a877b7e732ca00bf11685a2fea49200bbef8154c965cb500b315ca8cd242679⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨1035,97217,0xcf5d2c52e1fd83300c73020f990f180a00cdbe7a43b948e8d00c575aeac758e12a00cbe6c5abdbd83f100c365a3fa3878ba100c9a8f57122be2dc00bfd84bc4fe61dfc00c5bca93b49c611a00b982ca9b5c62ae500bb7328c5531b11400ada44b9e3cbc03f⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨1583,98297,0xbf45d836338c83300bf5280044fc31dc00bf5acfd4036f9aa00bb500419013718000bb92cd352932c4700bbb8dae85d8c24200b1f7f13c684696900b54792ce3ec9f3000b5bf4eb7711094a00c79c7f2daf3426200c33b47df4b7ee6200c704241587eacdf00c17bf774bab28f300c51528464a9c4bd00bf60797de5e6e4800c1d0cf50500e21200bbd100a424d202b00bdb5799beeeeea600b7044af877daee100b3b8ea0d14639cc00ab0ec67df1adb5e00bf45d836338c83300bf5280044fc31dc00bf5acfd4036f9aa00bb500419013718000bb92cd352932c4700bbb8dae85d8c24200b1f7f13c684696900b54792ce3ec9f3000b5bf4eb7711094a00c79c7f2daf3426200c33b47df4b7ee6200c704241587eacdf00c17bf774bab28f300c51528464a9c4bd00bf60797de5e6e4800c1d0cf50500e21200bbd100a424d202b00bdb5799beeeeea600b7044af877daee100b3b8ea0d14639cc00ab0ec67df1adb5e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨654,99170,0xbb4872c161b87de00bb54cfb2d0800070000000000000000000b760dba13be927200b7a858f5a426e6c0000000000000000000af42c15ab1314e700b185a10e17b077500c39e6e2646d4e3000bf3b8a648252d6200c303598be3bcfbf00bd799733e6da54800c1137bb9884a2c000bb5d723612f49dd00bdd7385a22fd93e00b7d828e973828f200b9f10d500e76bbc00b3253c838557c3e00afc779410fcae4100a725600c8ffb2a90000000000000000000bb4872c161b87de00bb54cfb2d0800070000000000000000000b760dba13be927200b7a858f5a426e6c0000000000000000000af42c15ab1314e700b185a10e17b077500c39e6e2646d4e3000bf3b8a648252d6200c303598be3bcfbf00bd799733e6da54800c1137bb9884a2c000bb5d723612f49dd00bdd7385a22fd93e00b7d828e973828f200b9f10d500e76bbc00b3253c838557c3e00afc779410fcae4100a725600c8ffb2a9⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨699,99194,0xb756d5452f06839000000000000000000000000000000000000b39820f33a8c96f000000000000000000000000000000000000abdd0431a3dddf200bf9d6e84f2ca7de00bb3abf08ec2fc4200bf0326254dd552400b979d92032367a700bd152b826ba528200b760eb3c522dbdc00b9e21715eaf6cc800b3dd67d4af6f1ef00b708a20d49cd83100af073ae5ce769a600abdea09faec2f7100a30681f2ed1a3ae000000000000000000000000000000000000b756d5452f06839000000000000000000000000000000000000b39820f33a8c96f000000000000000000000000000000000000abdd0431a3dddf200bf9d6e84f2ca7de00bb3abf08ec2fc4200bf0326254dd552400b979d92032367a700bd152b826ba528200b760eb3c522dbdc00b9e21715eaf6cc800b3dd67d4af6f1ef00b708a20d49cd83100af073ae5ce769a600abdea09faec2f7100a30681f2ed1a3ae⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨800,99020,0xbb9eb5297b154e800b73bf4a9b1462f300bb044f46ee46b7300b57bbd8ed1e8a7a00b91620fdfcbe89100b360e73f444a12400b5dd0f813677d4e00afc27483676c2db00b1ee29ea0ad2fd700a95e661ad6db61800a7a8cfc58f72774009d7000aacc53d63⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨390,126067,0xb1682c5d7a2a93400b178309bf51bfdd00b182b588406b2ab00ad16c9dec46298e00ad52780937911e600ad74795392594f32ea1f605b978620e600a58597863c823e100a70d0977a81b0a900bd13fb6e25d488700b72b3e32e1efe1500bb0f51db1e0b6a600b517b703846d28100b7bcbb0384a4e6d00b189e033e11a4f500b51da75ba318dc300ad8a0d6440b350000af945a4cdeacb4800a73a791dffdedb500a3f55fac16effe10099c578fb38fa13e⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨272,122588,0xad4da80ab4dfa8900ad5c1875488a8e90000000000000000000a911e047d0701be00a95009b8d677e4300000000000000000009f59e50182271cf00a1c81192215697500b7d5ad88143d17300b1fef57185f971f00b5da7a2f3dfc6ca00afeb4d9b39a393d00b391d763c00245100ad663378588154b00b10fed2f6c8d0fa00a979abbe942237e00abb99ad8d5f977300a35c84ffd48258d00a1142d854bf934e0095f73d8482d2eb6⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨307,120651,0xa946f737cc317c8000000000000000000000000000000000000a52ebcdd938ddff0000000000000000000000000000000000009bfed14e1f8734500b3a63e57fc1eb2800adcb9dfe2abb3fd00b1b20f45ad5d14200abc2c22b39d014600af78b01d1a463f600a951f5503dc1f4600ad0776e6eca9b0a00a5694cbd83bbdb700a7c7249479791fa009f2fb99dfa0ff4b009d210412173eb9c0091b76298f97e475⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨346,119638,0xaf8bcd57f38c27700a9ad47fedbd54f700ad9a367f2d5ca4b00a7a8a166789746500ab66a1d4aa1a57c00a53fd12a36c185400a7f2e08d3e5913600a143a7cd822251600a39bd0d363ef03200997431d6d4490320097f992ac8021558008d08d0677f1a2eb⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨294,120122,0xa10e6574033010a00a119b69f297fd3400a12125662fcd0f9009baeb2c86d0f3d6009d051db784f6ea4009d1f3184eda69a12e917d3e5a373884100952d4af424d922a0095a0821f2841ea200ab7a9c9945a9ae600a5969069556911800a9856a9a4625f1800a38de3c4173caf500a74e52df966f66f00a12635bfaa56d1300a3bda2c77d58394009d2fbdbe7a884c2009f409bec68e3ec70095e70568f6a066c009380dfa9019ac1100895e08ff0f3b07d⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨234,120804,0x9d01cc36be14d8f009d0c5e3132bd861000000000000000000097aa87a16246f3b0099050f3c089213a00000000000000000008f0c9dd8b1891ea009161cc7386ca15d00a765a68532d370e00a17c71c6f46508000a56e61f36d389c9009f7355bde6db73b00a33b5013ffff85f009d13c246ec23bac009faf74f880d260a00992510c7900255e009b5f57a61cd083400930e4b84c64121e008fba729ca97fd8b0085890392c6f9c1f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨266,120742,0x99008a0cf75b7e300000000000000000000000000000000000093da7420af2d3a30000000000000000000000000000000000008b9026e32cb911300a353abfde0ae28c009d6765fe0c77b9400a15cdc98f04a002009b60634d1dac47f009f2ee743be8b5cf009908ccbe8b32bd6009ba6e49984b220e00951a63ef2a3488900976bb0ac35f91ed008dd90a44260ab73008bd3e89d6182fc200815b47854b0bacd⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨293,120631,0x9f47d7c7beb7613009958d80ee183838009d5101ddc8039f9009752790ee586769009b248960a937aaf0093fafa78a6ea6c4009793c2e8b11747b008ffdfa9ee4401ff00934acdc9a4c6458008925d2a3b87905900879f9187ee42873007bae0405e9f04ed⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨220,121526,0x8fb0ea15c7aa1af008fc2dab77764448008fcea306966080e008b56cb62d035dc3008b9ee89ee4d4ccf008bc7ff94915ac8b2e813a036d1b472c60083e25c1f9341f4600854c22863018346009b3ea19c676bdf400954bcb17762053c009944089fbfa4f540093412f8498304bf0097135c120b13b37008fd6aa04536508700936b9552c6b12f4008be21288f2a68c1008f0431b3b64c73f008583cccf1b3acc000834693d5d12669f007926bc384130aba⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨169,122337,0x8ba00326c69f0ea008bb0de08b4a70680000000000000000000875708e011b58eb0087a29f4c2dfdd92000000000000000002e7dc2b4d3a00af4600811ec55e15c42d700972f7840b0a3f0c00913972fbe4cc01b0095331b65aef393c008f2e5880c05681e00930564d2370a203008bbca6a628a4846008f6245117e751a40087d53af5b10349f008b1f4825141972c0081b2db9d8680b04007f7dd4970356e7c00754e2fd2e50d424⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨206,122249,0x87a11fefc3ffc950000000000000000000000000000000000008380f475428cc8c0000000000000000000000000000000000007b51e056c8ed1ee009321c2f752a92ad008d2a2d8a122748d00912612be11f818f008b2103e15c72c6a008df946ff9305c660087ae5fe00f5ebc2008b5db1669d457ad0083c8ac99690744e00872bd5d63cb3bba007d829af723a118f007b95da680fb7a1e00712a281312d7060⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,122041,0x8f18e6ab4fc5e3c00891fdb19daa480e008d1d91a6ba762f70087178df0211780d0089eb0dfd0f5734600839f6b5a01359b1008750846c709365a007fa141fbd6dcb39008313ad9396bc5390077f146e2aeccbdd00775fe829eb41d06006b79e7aa63102fe⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,122595,0x7f63442df2d950f007f7156eeea9f604007f7abb3ae282809007b1b8f073043c4f007b5477bef9f8aca007b74a3be495709f006f8b806567fe58900738162e5eacf12d00750877766330177008b0d8ebccb0e0e400851342017571dac00890f7b837854615008307ece96e477b00085c9fe6685a2803007f80f36e3dd336800832c9d350cb27fa007b88dbaacc8197e007dae510561ab832007535fd18936b9920071221f53c2e329300613ab5653078611⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,123125,0x7b4a7075a6e9753007b57d56761f1ca30000000000000000000770a8141f39761a007746e8f87d130cd00000000000000000006b28e206fc004c6006f7f8b7bb571ae20085f0c98d2697a56007ff9a88013270620083f29591a245087007de3a79e00e79f40081a51c1527ca46b007b611441a0e738e007f1a531e05f206300776eb16abcd9d850079bd8ec0c1df88000713614e9e51160c00671eaea9f3c1d730057735c3fddf4549⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,123030,0x773c9eefb43b3960000000000000000000000000000000000007313db8d64f59760000000000000000000000000000000000006724267ba40fd2a0081c8851b14f4817007bd0d06ebf5865e007fcb0523f9fb1c50079bddd11b9466f8007d85918797a8af0007746e6488b06522007b078fb4b076ae200734cb01f54fc1780075a8970e8094be6006bbdf829b6b6649005b9ba5ced955f8200000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,123118,0x7da40ecdfd5d1810077ab8e9c472ac62007ba566704357361007598a20272b6e190079628b652979ebe0073266b92e2aa06d0075d0cefebae475b006f0cf8ea5c907ed00714db187d6de2170063538827cc835ad0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,124660,0x6db1695c88cb9f5006dcca30df2476e3006ddc0d5138cefe20067f6e8b81625fce00695718d99c3f42100698436e3ae975520059a38a2c4ef876e005f00845ca9fe5f8005f5f2a3ca3e37d900797b5b7ca03de520073800874e2b46d000777574659738457007165ed481de722400752d0553e14b8c4006de68e387eddd61007166bdf7280ecbe0069a0b7a5d724be3006b68199431dcdea005f971ec89645ab40000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,127074,0x695e399334bbff8006973dee92df8865000000000000000000063658ad36d3666200650556f6e038b770000000000000000000553c03dec1edfa6005b088329ce7ff1e007544e8263a482cc006f4623e374c691000733908c79711adb006d288829d73d254006fea28f7abf28aa006982301bd3253de006d1cd4a5baf7cd50065382564a68838b006730e66418810c3005ba3cf4741f086a0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,129170,0x651a8242845e3d20000000000000000000000000000000000005f2fe7264d856b80000000000000000000000000000000000005145dd6b2f4884600710a021a4871e43006b0913db5934873006df78d82cf662dc0067d877584ad3b0e006b81281eef3de7200652956911d1b1a10067b59474fe94970005fba6951dc08bac0061f09f4e859c71d00573c37ec54963160000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,131110,0x6ba33ff2eceaf4700659efe54f00e286006986097b07b459b00636a61188aa98350067226e7e0d54121005fb527765fe8cbc00633ba8025c3bcb1005b0c31821dc8773005d605821a13b452004d859064120cc480000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling23 : ℕ := 35165986987324200544016307770159706061920618978665272150476
theorem bound23 : Shared factors (atLoad row 23) ceiling23 :=
  h0.shared (n := 23) (by decide) ceiling23 (by decide +kernel)

def ceiling24 : ℕ := 39635656461078395935144264596193953079971655306892312017872
theorem bound24 : Shared factors (atLoad row 24) ceiling24 :=
  h0.shared (n := 24) (by decide) ceiling24 (by decide +kernel)

#print axioms bound23
end Fast.ShareR33K0N24
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
