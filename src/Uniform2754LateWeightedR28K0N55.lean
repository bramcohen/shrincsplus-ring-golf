import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N55

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,55,28⟩
def factors := Factors.ofNum 4294 5322 4478

private def p28 : Recipe := ⟨0,65537,0xcfa1dd450c8040f00cf4e4a9da399cda00d1a1dd450c8040f00d14e4a9da399cda00d3a1dd450c8040f00d34e4a9da399cda00d5a1dd450c8040f00d54e4a9da399cda00d7a1dd450c8040f00d74e4a9da399cda00d9a1dd450c8040f00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨52,65538,0xd71753afeabebf800d71810f48dfb55100d7188d42dc74f1600d7550508afac86200d75aedb3d346f3900d75e4b99aed0ff900d728ed87bc9de4500d75897ee40d97e500d77276cc1c1cc1000d954f7e14d9af0e00d54a6acaa55b44800d9c09cd7b87325c00d5b242d89c0465100db2474fd362448c00d718e1f32f7b87000db77367a1dda34000d7606e87a1d080d00dbcbb9a047d101800d7824c0bfb06cfd00dbb0bf64f7d671100d162c5c06d2d3de00d714ad12d2f0bf300d7156a57762d54c00d715e6a5c4a6f1100d7518c9835d3f8900d7577543596e66000d75ad32934f871f00d7247b6d41e1db100d75425d3c61d75200d76e04b1a160b7d00d5e3a5ad207563100d5476ed6c01fb1100d73e3e751a0e10700d5ae441f68431fa00d79ef4cfaeeb29200d7163b5617ad86b00d90a0126b00c2c200d75cf61727f7f3500d943cabdaa519f200d77dd9f1804ac6c00d91bf2355c3fd5e00d136dae51bdf3d1⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨81,65538,0xd74c1332eef1fed00d74dc2a701b81d70000000000000000000d716f15498c4f8100d71ec3567931cca0000000000000000000d3703b623847d4900d3f87c43c3e11d700db5e0a7a603166500d740064a10e807300db750fec1b2183a00d7527977bae035900db7c5fe088f356b00d74ee96420c696000db650a52256195a00d723c799612086f00db0a84228263d5300d52b5117996f21100d5b6500d704f43300cf0162c5f949ef30000000000000000000d7445485f551d7a00d746000dafc727c0000000000000000000d70e58db389210600d716190e983a4a20000000000000000000d34b4b1cf67f60b00d3d22d70606a09e00d7f6be3497bf28c00d739cdce58b46ff00d90c53a047b6b2800d74b7e420f7b64600d91211f713f441c00d747241e8def92300d901f28a71e564100d71b1204d68c96600d780a4b810e673d00d517be68707b2ce00d32e5d1870a2fcf00cd14a4635a656ad⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨59,70176,0xd5b1029408f297e000000000000000000000000000000000000d517663c510180d000000000000000000000000000000000000d1407b0f681c5a500db5c04e0cc5aa9500d72f70ca7c9970100db3d3ffeed4b6c700d7102a6a5c45b7100db0c51ad82d3fb200d5b3f5f1a8a29cc00d991ca3d8722fdd00d5214d51b7b5df200d7c3f92dd39e02c00d1b00dd3608cdb900d32855317c4e99a00c9b4a74a0738866000000000000000000000000000000000000d59988ba5c6a7d6000000000000000000000000000000000000d500a35e36eb02c000000000000000000000000000000000000cfefe5a1b15c8ab00d7f89f657bd226f00d724061c09f952f00d7cd74f1c8f5f1300d7047152d71468e00d7876e60fca7cfa00d59c6bb2316d84b00d7264539b78645400d50a4c1637fca7f00d54b3c12869b6f200d163448617f47ed00cf9ce9542fb12a200c9040dffcb325d9⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨192,77719,0xd73cf01224031d500d554b729534b6e100d705bc725e51e6800d50e8d4fbd254a300d589d7d7568d5ee00d37075effdd77c400d501f020f85a30100d18a0bbdcfd8db700d1e5366f725340700cd794c782542a1700cb943e0d1e1627b00c3f2f5bdfbeb686⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨347,83418,0xd1045be1584de2f00d10ae0cab322b4900d10f28e299f9b2a00cd986e42586b7bc00cdd026b744ad19f00cdefe668a28225000c5f95dc20cf6ff900c95298ee03ef44800c9c764930aa46e000d7772a8201dd50300d332607c8b7822800d71aa1d21651c4d00d1c07d3137e5c9100d57a983b971589d00d11213a56f6949d00d3a87592a80fe7300cf0205f9bf9149600d13b4fdcd2efb8900cb076fb3ef471ef00c94caa253ca5d5800c1061ed0a5b3d5500d102e6d6f93c62500d1096bc0541133f00d10db3d83ae831f00cd95456acb5972100cdccfddfb79b10500cdecbd9115701b600c5df56821be0ba900c94e48fc89d130300c9c314a1908659900d5134f611df79c900d330e743989b2e100d3a0f17fd18874700d1be4b533c5885000d3187074d094a4700d1109e9b1057c9300d13cd01d408b71000cf00718df90844900cddcd622c3e6f5100cb0547bb323814d00c5db9106184036100bffb7e3a7ef43f8⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨412,87374,0xcd676d02aa255d600cd6fef00537dcc50000000000000000000cb181077d5d2b3100cb3b05717cd09da0000000000000000000c3a3054325e5ca400c5bce5aaa5b93a700d521268aea2766300cfcfcbc0dc4256500d39fd0db0a7729f00cf4361f4113a65400d308f86e0e6f2ea00cd75d6cd3e6e28300d11d93f051f3d8200cb52398732ec0f000cda8977121b619e00c740406f6423cb500c588bd2cc3aa7f700bd3c2a1c0ab4fc80000000000000000000cd62dd07df91c2300cd6b5665245d1de0000000000000000000cb12fca22d09e0100cb35d12fa2db9b60000000000000000000c37c3251abd5c4a00c5ac8b08e19b5d900d1a9c10cd4c5e8200cfcb0ab89753af200d133c56c5f32fab00cf3fe115e62973400cf89b4c5483445100cd7138517f1f06500cdaafbb97eeab7d00cb4cf0b257dfb0600cb4001f8993703500c737ab114c5083500c329221ab4cbc4b00bd128e32cf7c0de⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨470,89618,0xc9e1b56a8eae16c000000000000000000000000000000000000c77faa36f4338d1000000000000000000000000000000000000c160f7c0e74392700d195ba31cd3c30300cd422e05e2a363c00d11c995e623295900cbb5eebba58e01600cf60ef8d7417b6700c9eac042da28c6500cd711b4b6ac5bf300c7a7028dee267d700cb055e45cfa73e400c349059ce6f7f9800c1cfab28510e63100b945b953de55cb5000000000000000000000000000000000000c9d6e1fb14fb6ca000000000000000000000000000000000000c7737d29b1ecee7000000000000000000000000000000000000c139d7bc81e10e500cf2b3970d784c8800cd3c99015e22e6500cda6117d42ad5ac00cbadabc5ac189e400cd06a69c936ae1300c9dfd6ff5c4893400cb1461f0e3c5ac600c79a7c1913c2ace00c78aa397fde9f2200c3355ad6d850f4900bf5bbe35baa604900b90d330684fe470⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨470,91298,0xcb8d8f964a7118e00c99d00fd15ddb0b00cb12f7d0fa8d15800c911ab1beace1bd00c94cb6233259c0000c725887ffff568b00c74e5e18f1921aa00c3cb7ac69e0f16100c3b1a5864b8c52300bdf18704a331e7900bb794e93627022100b3a80e66b39602c⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨300,93341,0xc33976ad2727ce800c343d9be7733b0b00c34aac24c0e89ef00bf774040aba67d600bfb83968e2da9f200bfdd3ec175943dc6cb779fa5512f5aff00b9c9a396025196b00bb31d37962fe64500cb476241ea147b900c5ff3063df63b6700c9b542174d6151e00c54859a9d5beb6700c7f75d6914cecb400c34f51f43262b4a00c5d2977cfdb07c800bff4bcbd57e62ae00c3015bfa158a9ab00bb60f4693f0b25a00b98a78334f0b80f00b1333b37aa4506b00c33f1db5df5cc0b00c34980c72f68a2e00c350532d791d91200bf8118da5633d7000bfc212028d67f8c00bfe7175b20219766cb7b0cb6b2ed5e0500b9db24468844db600bb3a93d1a5f806b00cd56a666dceed0300c7036c96194449900cbc9a5dc438d0bf00c54d5a5a5a7907600cb076b2a159b97f00c354f8fcea97a6c00c7e8596d61c4e7800bffe9557027384700c50d5c340eebc1600bb69b4c18204c8000bb9cdd2e338b1a400b14a4dec81b1e37⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨621,95010,0xbf6623d0d2b0e9100bf7159eb2f6f1d50000000000000000000bbc13d9b9a9fbbc00bd0555586c9caef0000000000000000000b53128fc603d03700b733eb97bf63de900c77f7b77aafbec800c32933db54ada7300c5f7883f7220de100c1773a41177555000c51d930d73fa4e600bf7929d53fc5f4f00c30a4bbf209644c00bd1dd21d15ebad600bf44039b9a2c11300b7b5f084b12be9b00b702af13da7a6d200ad812f9143f4afa0000000000000000000bf7431c039d55e800bf7f895100a017b0000000000000000000bbdab02655bac4c00bd1273a7bd42b2d0000000000000000000b579344b2fac13400b7521bf0ffc695b00c9915d498f850c200c3329df2970afed00c9078194f3c1a3300c183b958193cbbc00c72ae418e492ca700bf8770074e92adc00c516b6a75a2b46a00bd2b308a0137fe000c1531f86abac7f300b7d5c73129a462300b90ebf1dd77a82a00addf07968dd6313⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨711,95522,0xbba483a6e9ecb7b000000000000000000000000000000000000b921b523febbf3c000000000000000000000000000000000000b1fdb0de7c8f54700c3b5fe1041a466500bf52ae2a8b8200800c31e8efa6cb5d3200bdaaad5679d7fb300c14581a1f72236b00bbae9c3f6557add00bf33280873277ab00b9477e2ac6085e900bb8171618a7399500b3cadffa7680e3700b3362ce01df340200a99783ac7daa600000000000000000000000000000000000000bbc00b5bcb0fa6c000000000000000000000000000000000000b93becfd39402f7000000000000000000000000000000000000b342a823c91e2fd00c5ca6a9923b400900bf644cbcc10775a00c52bebc53a278da00bdc28114df3916700c354af5d74985f200bbca69ee93d7c6c00c1417ab6580621e00b962a443b5ba62f00bd936a9b06d85d600b5077297e0b73d300b544a397d158c7f00ab10eb7785e2504⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨822,95554,0xc30524a39cc08e800bb9fe56ca81ee5e00c15590083bc586200bb0791a6cd4a3da00bf8333bd56299d700b90c72f404de1e400bd694d167351f6e00b594c6f38c3c17700b9b1ea9503ba99f00b108257cf1b1c6600b1555aadc5e7f5c00a7129577f5b8498⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨468,101085,0xb54e9796c6bb40a00b5598968c474ded00b560b9908e0af5500b18e8ea967c2ffa00b1cd7678c3f201c00b1f14e33f6552426ca9f67f6a285e85400ad063368014895300ad5bec002d320eb00bdd0f82e83e148b00b93ae1a8f3c54d900bd1f52a8db7ee2800b776a1c69b0893f00bb33b18e0425c5f00b5659f400f1ae4b00b90ecc85c282dcf00b304066580d2d7e00b5322e57cc2184600ad9062466da8e0000ad1ceead988263e00a3868479b15b528⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨297,101863,0xb192aca4f49ef1f00b19e96495d103210000000000000000000adfc847f0664b1000af233765bae04690000000000000000000a77f16197ffccd400a9618eea69a970300bb169b15315b61200b573ebefc38616000b956620fea26d1700b3b8c4484ab155d00b76f4448fcd600000b1a6e2e9169c36200b54a64b90bde8cd00af3bd231c06f54b00b194f3d7df054c700a9f3b3da720555b00a967f06b8d9ac3b009fd9da801e42999⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨352,101861,0xadf4395466576b9000000000000000000000000000000000000ab54f686ff96765000000000000000000000000000000000000a53826d35f99c6c00b74f5e48c57e24700b1bc832e63a709f00b59cdfc5fd353cb00b10846cf59c599900b3bd9d308e5e6f300adff4cdd549e2da00b194cad2e4aa94200ab7c6e805b852df00adf35fd38edde0700a709874fd67795f00a5a7dc9fc196305009bfda13ba79db5d⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨431,102051,0xb39a761685328ab00af0d8796fd960e300b1f7e55d07a243200ad3f5fbd8c692e700b10e21bd6c9c9ed00ab31a77175b3fb800ade0ab7d87a74b500a7b070ad6099b3900ab16ed6f6e67bc700a1f55568cf3842700a1cb52610ed5b020097e7adc00f8078e⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨292,103215,0xa74c3058ee227fe00a757013747c997600a75e1bbac7bb05700a37df9112313bb100a3bb1f65724fb2600a3ddf70501fcdf56c9bb9b356bb29d1a009ddf66ba891f20c009f3d4bdc413f4ba00aff86db589cd96200ab464f40bde6c8500af313850422989700a97c266f1988ba500ad3fdc4762c16cb00a762f2abb934f0100ab123ce678fab4000a3f41317b8466a300a72907db51e2898009f6cc918e6e6c7b009f089ea9fda776b0095607ecc8fda14d⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨256,104157,0xa38db10dde214fa00a3997fe5f4608ed00000000000000000009fe5b94208e2f5c00a11691ac83a95780000000000000000000996bf0839d4d617009b4ae0e7e277a1100ad2d896d891810c00a781ed86561f34800ab6a40b1be9fd4500a5bedd24b000c8000a97b2b1712b7a3d00a3a1b9b6838a99400a74b9d23d6b640900a12e591b904a44f00a388c2c783fc596009bcf9d18f0d449e009b629e232a183e20091c436c7ab4c4c1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨313,104229,0x9fec6b17076704d0000000000000000000000000000000000009d472a0ba4300d7000000000000000000000000000000000000972f0982d21940200a96958479e4d2e700a3cb7dbfc8c1e2b00a7b2a4d1202b04f00a30acbf7958564100a5c9d73649bd3ac009ff75fe1f9913a000a3958d24aa6818e009d6d27c5ab0895e009fe8bffe85823da0097f959b3111fd740097ac72fd037a046008df7723c9238ce5⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104315,0xa5b7c80bc7f2e8600a1156bfe4dbd66b00a508223b12a192e009f41a1691e1b8ca00a315280140d4360009d2d54304d4bb23009fe3791a1ab54690099a3194db4f76d1009d15225cdddf9d10093ec11cd3be093e0093d980e498cae2e0089cab33f7172a68⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104965,0x993f2141efb1a90009949568db51075f009950268930e914c00956968c11d340b00095a291c137ab57b0095c2e2179f69022008d1f41860cd4ba3008fab237dde873ad00911c9759e7691d800a3027ae08d9aeeb009d44c1701e65bdb00a13312962624a4c009b7351843c0b590009f3c069258fcf52009954a974a4fd1e9009d0a1d4730689020095d730daad9736f00991aa796c4f6dfe009149a2f368c70e8008f34428796296290081c88252cf581ff⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105592,0x95600043bb049f500956b172c5e8120400000000000000000009195afdfa4b99540091d83350ba00b71000000000000000000087e88ecb889a4a3008bb94c4c59bda28009f1cf13fe077246009964ad867263e48009d50ab4008f3bca009795db7b4210013009b598ef9163b790009572b4e4bba38050099263d2b20313cb009301ea45ef4ffec0095487d6c1bde2cb008d55dd85facb081008740c778b5f549c007b0306c9e81f26e⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105805,0x9186e7bf0307a250000000000000000000000000000000000008dd2941f1a6b3e800000000000000000000000000000000000083e8509d47dfc64009b3717190a07b3b0095850d151d11ae600996eb09715a58920093b99a314db364a009776fb8171508ff009190939b40df5c900953c057f793c3d5008f0b447752e347900915208c5887fc7f0089018f116d0dc36007ddfeb0f1b2f27a00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106555,0x974f10e32f5c5ca0091a1ca52b366cdc009586d2cea9930fd008fd3d8b803e2c3c009386c0b9603210c008d99c5629147972009137dba2021a7be0089e36df0ad5708c008d1aaf94083ac1500811bc161fa85a6e0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108847,0x8950a63afe2a6a00089639867762b74600896e52969670da50083e483ab101e2fd0085449cd7e987d2700856d2867785782700775e9eb9afb8359007bacc1700de61b0007d257a3db500ca10093599d8d966a3ed008dab100a8fe49290091878ab4f1be582008bcd0dec6e9c1e5008f71d5a41604092008975a1c848adc24008d07695691c57da008586c5b5ec7183700874dd3d57e716c3007d543da0f2f22430000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,112031,0x8523b45c37e317f008533aead6f8327200000000000000000007f7b64fa3194e200081094291a831601000000000000000000073081a13ca0ef3b0077ba1e90c44a923008f48822d1995bba008990e8b7776dcad008d68416c599da6b0087a10aa622c0d3e008b45b30511c90df00853e44cd243d0220087bd09655f5bbd2008137c729016a2ae00832f5a3deeadd4800795ed87a764de860000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114633,0x7ff5a1f98b55be50000000000000000000000000000000000007b604343ee6a5810000000000000000000000000000000000006f10556645726be008b23ccffc87c6c10085608d269296e06008938556562437bc008365178d6cf12f60087123be3d2e07430081065a4fec4e2ad00836dff3f94bfe4f007be1c6ac27a7bfe007f088ef38f395a800750845944f260910000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116605,0x85edfebf4fbe0580081282d4e15cd14d0085037829d472222007f25af8c6dc6e890081bbd4f7a9b4e03007b9f69959f2c5a9007f1cb9fa2907cd600774898d2b06d73400798b680d00851ce006b45918cf1ccb2a0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 5204544453045902565354784999093423965252047289561922685866148086

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N55
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
