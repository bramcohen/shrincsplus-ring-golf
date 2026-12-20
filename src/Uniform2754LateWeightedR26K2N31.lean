import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N31

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,31,26⟩
def factors := Factors.ofNum 5390 10206 6088

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d540890f810477600d540890f81047760000000000000000000d740890f810477600d740890f81047760000000000000000000d940890f810477600d940890f810477600d190ab53614595300d140890f810477600d390ab53614595300d340890f810477600d590ab53614595300d540890f810477600d790ab53614595300d740890f810477600d990ab53614595300d940890f810477600db90ab53614595300d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨613,65538,0xd5c01a72a7d5dbb000000000000000000000000000000000000d723263376029a6000000000000000000000000000000000000d74f85fc4d6e10e00d904baa732a123000d3fae1aaecae8fb00d95c0172741c57e00d552685d8cd8bed00d9cfcb07dd9ad3400d5c09c28850bfed00db33d71922e5f3200d724c90b0ba06e800db8f475e3b11de500d75ba5fd7987a1100db9c15e5f48acc600cfb636851582f0f000000000000000000000000000000000000d9150c78ecd88d2000000000000000000000000000000000000d967d8f9141e21b000000000000000000000000000000000000d99e09d724d45dd00d76263b4249585700d73991eb5ebc19000d7d8fa4e3277f2a00d7a296807d0c24f00d93b0840d4dfdef00d9155d45ae7cde600d9a19e26784c96000d969e2c98a1473200db0cf33e18b036e00d9ad24f69ab576d00db022dfae60f2dc00d1ca5c164ddb250⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨886,65538,0xd97d90a323d8aef00d93bbea910b82e400d99d598e2d4fc7300d9530cc33c86b3500d9acbb86a4dfea400d954d67818de1db00d998b75db69474b00d92c3cf2405792400d92e5da7f93638000d721265513dc5f000d3240e72c4fac1d00cdbee2707fedc5c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨452,69789,0xd7975f77572d98800d79d674313e30e000d7a15d2ed7b75e200d5c7969c61abbe600d5f20b39f029f8400d7051e01efc266200cf2d1257f1160a100d1e05e2aa2d0a9c00d349b1386cc4de100dd53e63cdbf72d300d92875c97cf080000dd359a86f96cb4500d909611d10205d400dd03d4c5f5134e300d7a40ff5e5b4ccf00db7bccd642e5fa400d70ccade50e5cb800d98e9fe18b2169c00d38078dcf0567a300d1d2c02385ea3d500c90d4f49f63b6bb00d7986d53d29044c00d79e751f8f45ba400d7a26b0b531a0a700d5c922f26e08ea300d5f3978ffc8724100d705e42cf5f0fbf0acf339c8c81271c500d1e39fba99da78f00d34b52006849c5a00dbd87f9b2a76d4700d929202ff93e48200dbafd580e9e460a00d909ff3f17f26bd00db6b9f9b401ade200d7a51dd2611779400db0b16bd7caedc800d70d9109571461600d919926ebfe071600d38219a4ebdb61d00d133f3e21f082ef00c915573fdc06ee5⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨623,77655,0xd5697029832f97000d56f4c73d9e67de0000000000000000000d35b84a9950e34d00d37bf0eb8a55f1a0000000000000000000cba6cd0ae00caea00cf1bdde4871cc7500db982bd6abc2b8f00d756a52767dbd4b00db4c0c24e386dab00d71049841cc7d0600d9e90d3e175e0cf00d573578480de3af00d93521b12b258b700d3914b20280620600d710d0ca5b9305b00cfae223ecd4967800cd73752f7df042100c5227f91dc84fbe0000000000000000000d56b74310952f2800d571539a29738da0000000000000000000d35def90a0ed97a00d37e6bb5b79f9cf0000000000000000000cbb30dab595a22c00cf1f6d4e8a0d54f00db1dc8650c7e61500d7584c3053f8f4600d9d2fac0e1ec9b900d711a90d4560cbe00d959136b1810d9700d57560cb05afc2600d7b6906f662f58400d393cfff303dadb00d5850190a5093f300cfb20039f66ef1a00cd08e5161088c9300c51b2166212d3c8⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨656,83168,0xd30f180d400fa39000000000000000000000000000000000000cfdc87b8b0e5b6e000000000000000000000000000000000000c94f78f0f8075c700d97312fd719787700d52f8484d5f44d700d918c204b50eaa500d3beadf1268190d00d77afb37b29218400d3131aed199e4bf00d5aed8ce8eb7ef400d102be671fc22c100d34493c06ff7a9d00cb84aecbae4830a00c9975908b2bacd200bff5c9ca7bb02d2000000000000000000000000000000000000d3117d383c15818000000000000000000000000000000000000cfe18080acbc4fb000000000000000000000000000000000000c957b8344b8eddb00d9050d77ef5905800d531dd5867b188600d78cfe40ca7455200d3c24b7a8606cbd00d70cf475fa5769400d31584c7608a0e000d533b24f3ac1ce600d105503d453d02900d1d32152d482bee00cb89f1d4495202d00c926901ebd9ac2200bff8469397796ce⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨731,87457,0xd58eb055970ef3000d1c9d063de7015e00d51f110e6fba9cf00d13d471db668c8a00d369e51daef1f7200cf6599a3552036600d17694ff2df615a00cd21e986df3d31f00cddb3cc698f02ff00c707410a501dd1f00c510b3dc1ddad7100bb5857b626ef901⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨614,91428,0xcb7946b3f657e9800cb85ee2468d871300cb8e3db698a4f3d00c7ad971bd6f9c2f00c7ff94bf6ed006c00c917262dcac28a33cbf41b7e503959f900c1c2904649bf4d500c332c6214f99e3500d37b5f69b04390d00cf2ad7349c5843900d302327eb4d2f2800cd871ac5534473800d12db6df555418f00cb93e736923048a00cf16fc26fb4b00c00c925f8bfaa36d8200cb1d2fac701bdbf00c364a5d7e6bebc000c1366465883b86e00b7b569e85b9003f00cb7c7a7f83bfb8900cb8921eff64040500cb917182260cc2f00c7b33465880527300c90299048fedb5800c919f4d2a3483c53cbf5c4677750918900c1cb51b1945932000c33726d6f4e6d5a00d37880fe15bb7e400cf2cdec212092a900d301f47286b0c5600cd89daf9004488800d12f33da03043b100cb971b021f9817d00cf1bce2106db97400c928c76482bc8a500cb2c11a61ef8f7200c369068d8c0bae400c1418158398e37b00b7c102c9a1193ac⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨649,94666,0xc798c793c15c8df00c7a654dad5f21070000000000000000000c3d729219d5811c00c51825c70f481af0000000000000000000bbdabdb59a7c88500bf17961bd70d2ec00cfbee994a38bfeb00cb5b0568f19464900cf257df72a7b84e00c9b53fabf01ff7d00cd49ee2466480a900c7afc6b3d90e3ae00cb2ac67f2d6f2c200c535ee464ad348c00c74eaca6b1fdf0d00bf9dffec60270c400bd718c546b55f5a00b3ff61521719fcd0000000000000000000c7a006b09f2f99300c7ada6ecdfb542b0000000000000000000c3e303c47e20dba00c51e4cb5b0a236b0000000000000000000bd063e030e3c54c00bf229a14506af5600cfbca11411ea23e00cb6009860f6fa2c00cf26040ab4d07f800c9bbe566a5d54a200cd4c45b2df9335400c7b725b051c020300cb2fde9f1de323800c53c39c43afee9500c75b1de9a385e4600bfa9d72861cbb2600bd7da24ac8b5d7000b50ae9607da201f⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨683,96336,0xc3c0547ef2a95f0000000000000000000000000000000000000c11a89d18716af1000000000000000000000000000000000000b975e376f16a5e000cbed96720aa529b00c77c7590c35d97100cb3ef846119c4a300c5d7e653458cc5c00c961d96a709973700c3cc275a21a79e400c74009374c32fa800c14685241e050c700c37159cdf569cad00bb86dbc3ed3d86c00b99a104cfae511a00afe49f89b7ac5c9000000000000000000000000000000000000c3d58d8340754b4000000000000000000000000000000000000c12cb0807410a2e000000000000000000000000000000000000b9bef8d6922617200cfaedd6bdcbadcb00c78b595886f0be200cf166fc96a2f65e00c5eb485c1e1e62000cd34e241a1fa73600c3e1852072caccf00cb175e0b7d4c20200c159226118f437a00c7426a5c815231500bbac2455b4312ad00bd65f46ab2a325d00b1223e38d4c5cd1⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1625,97086,0xcbcf366c2f44fcf00c3b36cf83f2a57c00cb28f7fe749db5300c30d0015f2f471400c945fde90f55ce500c105641e7239a6c00c720fa23c2ba6b500bd680f40a38dddd00c33b0dd664da76300b76d3c856799d5800b94e6b1fd2b7c2b00ad11bd8a2d7515f⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨956,118922,0xbdfdcd2008f7f2c00bf09706c2346fe500bf105c4cb2342c400b9c85cf5075bcb100bb1043b5c47e9e900bb2961e186172ae3cb14dd28ef9f7f8700b39f89b636efb4e00b51a28a7ba7b16800c932ec32aaab7f200c36902c17b773e200c7411467fe887d600c16897b8cad615500c51bb45243ea4c900bf151377b7f05de00c191545a9257bce00bb39523ca1d428000bd5049c975edaa000b547af9e6d5170f00b3552acd4fe211700a947a4bc98c10b5⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨296,116005,0xbb001fd12b0723800bb0a0a06fe01b250000000000000000000b5eca09f0c5d6cc00b72603865ee60270000000000000000000adb4a94d554261200aff414a95fe759000c51f6c60443c93e00bf4e2560180e90100c3341adf03900f900bd569487358b02f00c119174c5fb82c700bb10f87999a098700bda2dbcd2c57c9c00b745e5e949791c300b98d4269003012200b1752394d1d907800af60e1fecc4d2d700a56266bf7c3bc1d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨326,114215,0xb70f9bea84cf014000000000000000000000000000000000000b322ff39b930a6e000000000000000000000000000000000000ab43da2a945eb5e00c118da2072db92700bb4667c9bd9375400bf324e0ff102db800b95548a26b551a900bd1e40449152d3a00b717953732417cd00b9b7788000897ea00b351c6219e12c6400b5b194bd6b0333400ad55736441b344f00ab79a6f0bc55a6b00a14344efd167115⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨357,113337,0xbd1e65151715f1700b74b5e37211052700bb3a905cf39c17f00b55cee0cdd9404100b927650a697b8bc00b31e335292ede6a00b5c09486f6c400200af4764a84ed3f4400b1a0d6c683bef6500a7df88ccdea0f9b00a75e51778354fe5009bcf8fdaa4cca38⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨319,113983,0xaf064c49cedba5f00af106cee167bab500af1713b3f4de7f800a9d7f486cdf614400ab1a45e4d6ee90f00ab34a6ca953c22a3ca11911f1fb61b5a00a39253a5afcbac800a513628fa50731800b929217d2f86a3700b3540e23c67cc5400b74348eec8f829900b1619428704479b00b52976a7cf64d5900af1b9bca6e3a11d00b1b06c4c50d9f7700ab4563f01a77c8f00ad64447dedc588000a540cf2bac7967900a32d0b405f4c9bc00992febb573ed37a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨267,114874,0xab0bc3697b4090c00ab15b146679924c0000000000000000000a5f7ae768d29bf300a72da447949d33100000000000000000009d9be87079829dd009fe97d096c9bad800b52f1d1ea96b89800af571fbbc3f76b800b347ab30e17268000ad62ce7efc02c2200b12d28e59b363af00ab1ca072fc2754300adbf085be84751c00a74ef0b6baa023600a99c1b3f8db0b2d00a16e6868974e9be009f642d181f97b9a00955ccea94638291⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨294,115017,0xa71c0813fa19007000000000000000000000000000000000000a327e72455df8a00000000000000000000000000000000000009b3afa1a3a438e800b135baadeb2fe9800ab5c31b9c5c4b0700af4f0c5dc15afe900a968ec212684f0100ad35e76fec9e58f00a72431c58c7055100a9d37d8b3b42e4000a358782a9c691a000a5c040d2778f63a009d50da6c4489296009b86535e24882cd0091419f0a91c4da4⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115085,0xad40a1e31d0554a00a765d63287b78d000ab5a8a9f68a0ee800a57292cf73be1ae00a93fa71f0c7b66f00a32a2c81f1b53c300a5db0b535c4e483009f4c685dd560b3d00a1ae7f13a3743840097d7f22e930d57500975d90be0d1eee9008bbdc4bff5f08d1⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115830,0x9f1367422e9391d009f1d813148020ba009f243eea3308cc80099f10dad4d60300009b25dcfba81c934009b3f7e2d28011f60091414e534c6cec60093b091bc908f70e00951c66ecb6881fe00a949c7d245b68dc00a36f0de9e2869be00a760f3bf85b354e00a1773b240f4d3c900a53f93a7a73d4b2009f28b5be024ba2300a1c8ad9029d26a3009b4f99914222e2c009d741226abf98940095479aee88555d200932781562b04b00008935318f4c39661⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116269,0x9b19978cfababf1009b23a98b27262280000000000000000000970bc032a1d033a00973d992952ede9e00000000000000000008dc90332af25cdd00910e934dbd90aee00a549f753bcb9c35009f6ea9b5047478200a360827b6bc89cd009d76b3e57698a7200a140d02d31f1a92009b2a99bf4a5a6ff009dd8199caa5ede600975e603f5b1298f0099b30a6888c8df9009184e86ba87bf0a008f6aa73d06f2f0f0085716738a2e2625⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115771,0x9725dffe8ea11ad00000000000000000000000000000000000093326fa4c56ea410000000000000000000000000000000000008b1f2655b1cd76a00a14755715952dde009b6bd91d63ada2f009f5f78936d073cf00997667b5c221a06009d434b7065d32db00972e1806e77a1970099e58244c775bfc009363a03784484b90095d0eba06b9c176008d59f0b5d070e190089fe7c132fe378b007b3db6989798e01⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115381,0x9d432ada57d2edf0097674b85921dc0f009b5bbd69b28f4080095725fbbd370cfd00993f60128e2cfca009328a3963ddf8260095d7482a512df54008f459879669b6a80091a00865eb3a90e008757369b864d438008102318b4f706290071ee6990e7eda99⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116273,0x8deb8b55d55a85a008f037cc6cc23ade008f0b40c71e557bc008975cb5d79672bc0089e4bab0b4785bd008b0dac1af110eaf007dac9f0c3ab7f8d008303dd6ddfacbfc0083638a05ace9d9600993c5e501bfd52a00935e8f614634236009750088aede3c8300916309d0ea238d000952b0c5ce8eedf7008f108b5c8d5750e00919be3f2b7f32c3008b1eec87dbf072d008d2702742e8be2f00839c19e2d5c50670075fd122f245f26f00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117828,0x89c3f1ea009326c0089db2f9ca5da7a6000000000000000000085544c3b46ce72a0085be0d4d38b3baf00000000000000000007942db1077d387a007f0bf6f1baa4de2009529b3349ae0647008f47fbc368cc38c009337ba8b422e291008d46fbe3380fd90009110f1f23abf8fb0089ea9639e51f027008d7720210f4dab30085ff3866c7f376f0089285372c17661e007fa909f4b9e31140000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,118802,0x85a71906f3459870000000000000000000000000000000000008160d7fc7a135f5000000000000000000000000000000000000754ceb32071f032009110b92d18bd485008b2b63cac241981008f1b5c213ea64a100892827946336cde008bece90b096db090085b85eb3f77dd5f0089535af5d6ba5340081bf6d03cf72ef3008518b1ba29eb03c007b4058768711bfb0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119488,0x8bebed895e84b5400870d55bd1d34e050089fb9c27cf4ef9d008508437406cf1bb0087b42e3ef1835a3008180f7a40b2bc41008523ae02c8aff87007d5d4976b58c582007fbb655cf9d94b700718dff27d09091e0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 322655610624102346694666268335163948022602093049076175609610341

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N31
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
