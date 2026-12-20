import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N54

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,54,27⟩
def factors := Factors.ofNum 4297 5341 4484

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34f7c238a8bdf900d34f7c238a8bdf900d34f7c238a8bdf900d54f7c238a8bdf900d54f7c238a8bdf900d54f7c238a8bdf900d74f7c238a8bdf900d74f7c238a8bdf900d74f7c238a8bdf900cfa35b2c6d2ed7800cf4f7c238a8bdf900d1a35b2c6d2ed7800d14f7c238a8bdf900d3a35b2c6d2ed7800d34f7c238a8bdf900d5a35b2c6d2ed7800d54f7c238a8bdf900d7a35b2c6d2ed7800d74f7c238a8bdf900d9a35b2c6d2ed7800d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨65,65538,0xd5cc400a4560d2000d5ccfe6db9cceba0000000000000000000d7297cce2a086e600d72c10da2eff2780000000000000000000d748fd81d92382d00d75ccd5755e9c5d00d90c2a9a87d686b00d5049b836753c1c00d965ed0fdae175900d55bf9cdd7c57d400d9dd25ebe6889b500d5cd802397030ec00db3d0f22eecba7b00d72db3b1c49cfb900db9cef25bb702d500d768ed58820355f00dbb3f99f536d73500d196fea7470adb30000000000000000000d728189dcfde4de00d72894bed77de870000000000000000000d77e81170b0737200d781ddc2f7402e60000000000000000000d7a5a44ab0680e600d7bf79bc412b54b00d57d7fc8bb6781c00d54f85ae936e2d300d5fd261ef4f3e9800d5bfe5986bf00a700d753394e49a3a2a00d728e95051bf7c400d7c23580eca274800d783ffe9b4080b800d92334c74876ee300d7cf4937c87c69f00d91f3659b68f4f900d1c2dbdcbd0580a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨85,65538,0xd72a1401d4906c4000000000000000000000000000000000000d708be22db098ea000000000000000000000000000000000000d3ef1e499c4f69000db29824a992069100d7116b01f7700eb00db42f7332a1660b00d726d7f470dcc1b00db50a73adf4793700d72b057fa3dda5100db44a200f15fad800d70cfd317bf496700d9f6ac3e026788700d521be9d422313900d5d6b0616815a8d00cdff496f001cbea000000000000000000000000000000000000d77f7bd922ded87000000000000000000000000000000000000d7543216d4a4557000000000000000000000000000000000000d53af7752c3b9c100d7ac5b825e6d8ed00d760068ef64960800d7d1a78ab4ae72300d77b85a060741fb00d7e62b2b3a7fab800d780b6bdffbeba200d7d5fc3c27d958e00d759bb9017d8cd900d76b4d8afd678c200d571f97b6cf7d2f00d34338b4747bcfd00cf3d8f354a842b8⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨203,69187,0xd7bca0596b9345100d75a6241e33086d00d79b6b947727a1d00d73a9606115eb1600d761d123b6e631500d5ff6ac91b6c7cb00d70e427146ab55b00d5591bdff9adcd300d535ca6a317949700d30441e656110fa00cf79a8d5d9e89ea00c9da1db2d2b5b7d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨324,76563,0xd3d55b76924869a00d3de67e2410880400d3e4593e1c88b6200d1cbd8b7427399300d1fca5a786fffb800d30c39faecb62c300cb565cb2c4f46f400cdd40e42e0fa80300cf3a97a6514514a00d9fe100e6d2e14300d5ae39bf1e7324a00d9a5bbcbba71c0100d55c11cd80a60a100d93d8d97f046a6a00d3e865bbf44ba9d00d79e13638aba0ce00d3150c7db3d605300d5839fc80d8b0f200cf6be606e8bcaa200cf0c1618a07c35f00c56c2b5d48d916000d3d2da447d746c400d3dbe6b02c3482e00d3e1d80c07b4b8d00d1c8a0a3822134000d1f96d93c6ad96400d30a9df10c8cf9800cb4a945eb3d561500cdce2a18d86af9300cf37a5914cfd51300d7756874c7f0e4400d5ac3479dea3b5e00d735fdb11dbe94300d55a679c287f61900d5d45ba3a371bfa00d3e5e489df77ac700d532f108e1b835600d3137073d3acd2900d320d8bb254dcd200cf68f3f1e474e6b00cb7699e4b6c13bf00c55c44d6add4531⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨450,81804,0xd17f358d5e80ebc00d1865cb088e9c8e0000000000000000000cf5c90c9ac727b100cf7f4683ed812c30000000000000000000c90e12f6f3f2e7b00cb2ce5a0b33ac6300d7f09b9540b2aad00d398a43d2225bda00d77f7b461c788da00d333c6b84fb481300d70b2cade3965c900d18b4fa0d09d77b00d5409fa8643a22600cf963200ef3002100d3106ca36278e6a00cbb3e993968054000cb02fc1ec1248a000c1b61f616257ca80000000000000000000d17a8efd97392af00d181aeb6d2c91070000000000000000000cf56bcab555958100cf79515d0e137710000000000000000000c7f3f38e4ce99cf00cb21f0c3a71025a00d56d3a00429eb6500d3948d0172b755200d51b4c04a7dc24800d33087a15a3952100d38c009b31dfb3c00d1869c9a0deed7600d1dda62df61255100cf9027e3d96830500cf97eb3e4be046300cba8668fd2f45c400c77f1f7c79e780400c17595711388f5d⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨468,85397,0xcf1b8831cbae34d000000000000000000000000000000000000cbee74ff76afa13000000000000000000000000000000000000c5c8b436372622c00d59be7c6fbef99b00d14d6c89f23ebd200d530131145214a700cfdeb3356a4322d00d390e9b5639d4de00cf1ff8afb42074000d1c09ae7bc7487100cd0c8e07a61b6ca00cf5519bc7f0495c00c7b8f18dee66d7d00c735d563dd89fa500bdb07df2be7a03c000000000000000000000000000000000000cf15551b84b9194000000000000000000000000000000000000cbdf60c1c675652000000000000000000000000000000000000c59997533d6baa700d32fd512bb7f41f00d147c2353c7ad3700d1c2ccf63deaa5700cfd5daa3323242e00d12a37532a6b50000cf19babf8b05e0a00cf4fa7be465b1ce00cd04d218c62bc7e00cd00fbbd532336800c79e7816d9a5c6700c3cd6b4ef2a25eb00bd65f0151df8bae⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨473,88428,0xcfc38599ddf104e00cddab030a3998f400cf42b3c1474bcf700cd45c361c7f630600cd95ab6a6f71e3b00cb6d0e46ea0031700cba7fe7659daf7700c92b62795be7d2b00c91bde46fa5118200c343b7d43b1a6aa00bfebe6de2213ad800b910e84fbd03847⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨326,91548,0xc791705ac52fed600c79e5b55415813400c7a6d7430b509b000c3e72094b9a2f7200c51de60339eaf6600c5360532e5584a46abbdc151613e5b4800bf28376235ed7ee00bf8c6cf1f48466f00cf8d06a1493421500cb387289a76c52800cf0e6808c50705a00c999ca17d373b2300cd3e2b3f50d01a300c7ac9efb83c54f000cb2ccb36dcb726600c54553c023ef6cf00c74e344031dd25000bfc9c123665e96e00bdf050ca1549e4800b5809588abd8dcf00c7926c7a5f3901900c79f5774db6127600c7a7d362a559af200c3e8e0944d9162100c51ec60303e22be00c536e532af4f7fc6abbe5aa2fc8912e700bf29c52bcdc22de00bf8dfabb8c5915f00cf04026c7e822e300cb3916161b2e6f900cd64739d3f2db3a00c99aa452d23d41000cba5b32122badc900c7ad9b1b1dce63200c993187de9e44f600c54633bfede6a2700c5cc28acf1fafc800bfcb4eecfe3345e00bd513773c1846eb00b58493159380fa2⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨391,94024,0xc3ce27293ec80c900c3dc5d3f38c4f950000000000000000000c122ad01034e75d00c1527164617b0d60000000000000000000b9933d2222eeee200bb8c18c83648dcd00cbe20c93187c3c500c77737b135e18ff00cb3fb5b54a65e0d00c5deaeb062fd38800c96e67b971adfd100c3e6433bd0d5c7f00c75840e8101ee7100c1724e469f7bc0800c3a35e7e03e6eb400bd1a7fff0aa0c9b00bb5923a0698538400b1ff6175773a4410000000000000000000c3d8b6530232f9b00c3e6f23d8d166fc0000000000000000000c12bbcf2cd7010e00c15b934b730c87c0000000000000000000b9b0680a5a1dc3100bb9e555fe23797a00cf15a7a629b66ef00c77e96e6c34e82100cd704c6adfbc6c800c5e83937a389a6600cba6172cf89cd6800c3f0dc33053669a00c98c928554d219500c17b7b92f5c55c000c5e31a925aaebb900bd23c3c92662ecc00bd8d97b2828e9f500b30098da554891c⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨816,95064,0xc10f81eed2b8d6e000000000000000000000000000000000000bd75be9bc407f99000000000000000000000000000000000000b74c1ab517570d700c917e431a1314b300c3b1b9aad3949f800c76fe010df9ca4900c312691d177c5ed00c5a38ca9a9a3ab500c115f8861dec08400c38cb0c16d7921d00bda6d398ccd8c1b00bff12e9e55dfb3300b926c4920a75af000b791bcc6248ffdc00af02ef3885a06ed000000000000000000000000000000000000c11c4e502234e2c000000000000000000000000000000000000bd8db891aca3671000000000000000000000000000000000000b7806ed2e1ea8d500cb426db7cc18b0e00c3c2b12a818362f00c9a7c8b670188b000c31daa3b56d958300c7e34fc25293b2f00c122db5b241de7300c5c8fa7e530452b00bdbf507945bf21c00c31e5f0e0b0e5d300b9445e1233b41cc00b9cecadea18e7fe00af4efd664a5b259⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨933,95388,0xc771890103afb6400c107e05a77d422d00c5e40768f6b0ef100bf4e320516bf3dd00c51296e7bde6e2000bd53633eb45189a00c30016a15214cdd00b9fb7fcadb2130000bf32d799c06008300b54141a0e07b80500b5dbbeecd3d081d00ab4c98173535496⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨518,101263,0xb9a3a32f5f6a78300b9b180d378d382800b9ba9c20f5d9b4300b5edb398fee2af900b71e572e6c5dd7400b734d75e9ce8d056aaf368f964f0ed1b00b1402054114afd200b1a8741caf37ed300c32664b4671809100bd8e7ac070884c000c16afe21c9c26cb00bbd8bef23c765b300bf832c7e237182b00b9c0d06dfe2b5fd00bd5267eb5890e1500b7431e9417cd86000b9792109a67669100b1e84d7f781de0f00b15cd2e167a2d3900a7db1968e3ac5c5⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨301,102161,0xb5f449909a41c6e00b701a3fabbd4f5c0000000000000000000b33823d8a69c7c400b36645d76104fb00000000000000000000abd0695290ebab200adadb28df548d7f00bf5ec294fe9284e00b9d326c451883a800bdad90ed29fc0b300b913b93ad0413ee00bbca7da8a20113300b706dd3d32f0e0700b9998d746b1e40f00b384fe8902ad9b500b5f08ab47cc5ebd00af2fe0893d1d73a00adb1727f0e4a99c00a5198791014fe06⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨355,102198,0xb3340fba868b9c5000000000000000000000000000000000000af9fe4628c742c6000000000000000000000000000000000000a976c9756faf5b400bba2876c5d5f68a00b714a5ad080d5dd00bb00aa55b3355df00b5479827b2bab3300b913a6414d65dd100b33afb02005bda500b5f1a93879914cf00afd0e4878d15b7d00b3305a76a59cbb400ab40b14cfbe7c9900a9f7f709233b81300a12aa294e295294⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨442,102379,0xb7fb6dca598e02400b34c50d5931f03f00b7365a3716cd3bf00b1883bdcbd710ca00b54b372fcdd599e00af754233215632400b324f6d58c7c70400ad05d9567876f8a00af5113adf3436fe00a72a2dcf4ec701700a70b9c7f3b86f89009d16e13978a97ac⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨311,103544,0xab910ef0d4e2c9b00ab9e443a294625700aba6f0f59c461cd00a7c7c954ce5fcd500a908eb989ee77f600a91e048fbce6f176a9ff87367c6c352500a317f50c8a6dd8900a37442b8682d21d00b534bcd7a40752400af8e3fa38d10df100b3744288a0020a900adce1a0c659f54800b1843637ccd50d200abacd9eded9421a00af4a9ce2073a95700a92b67d204da50000ab61b08545f4ca400a3acc0469f4142600a32b8f6093c48ab0099849983c8baa92⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨275,104523,0xa7daa07426f278a00a7e8f0a2715e7ae0000000000000000000a51dbca2ab2553a00a548b4fe5bd745700000000000000000009d980a681c1a46a009f7b70ca9e3bea200b16d983aa3d7e1300abd23d21452f37d00afb56b60f9b9a6900ab0cb73029590e000adc750d1d3f4a2600a7f2e9a4df68cd900ab8b2a98ab6de9d00a56554d0d63367500a7cdced4224d03e00a10c2deda166db6009f88199f8833d430095e70002a166fb6⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨322,104658,0xa52230431978367000000000000000000000000000000000000a17bc03ba4495330000000000000000000000000000000000009b4eb2cc24a680d00adb1a0fe9072fb500a91286648cb58f100ad038eedd14270b00a73d218661cde6d00ab0fa8456f5b6d200a528c530e9a7b4500a7dcffcdd2d2f8200a1a9233c8d5c60d00a51b14bd697e048009d1d8a53bd5e56e009bd51f9a5c7804f00930afdd79bdb5dc⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104814,0xab04bb62d63843700a54761b7cedde3200a937788eba5c3f800a3793ec6720e12800a7445fc32a4c37b00a15e1554139e31900a517e3664a0aa69009ddef4e266fb91200a13aaad562c75c800990ca1a0b95642a0097f59bc900ecf2f008dd26446a40c653⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105548,0x9d7b5674e296c44009d8732943a59fce009d8f1cbc07a156f0099b074486f37aa80099f1c73d5f1f3bf009b0b5a8951042690091d6b155b7d2f0200951072a02157f6c00955dfe15dd04ec100a7368114e5b93e700a184c57e45351f100a56f53698368485009fba81af928874f00a3784990b5a8ce1009d945a84a2b33e700a13b359e277f7df009b16f52c71a4833009d4ea64184c978b00958f2cc858d008d009501bb0162dc6c3008b524a7814c1d5b⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105874,0x99c2d1f4ef328b60099cfe5463828934000000000000000000097122bc720010e8009738eb1c59d31c400000000000000000008f7dbb0d90586ac0091784fc70e819fd00a367e90032be8d2009dc20b9d4dc83d500a1a960ffcb91077009d004bf9ecf8570009fb67d0e8a2d4140099d8def4fb8696b009d79ce7e6d8fb7f009752508743953790099ba2c7abb79920009301e2b5f556efa00915a5f24f67a8bd0087b41d4c61eb214⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105329,0x970c2a8e8b8ed75000000000000000000000000000000000000935d85e321fb0d80000000000000000000000000000000000008d04fa7628c8f84009f9a3346c3a6b53009b009dd8d909743009de762f709eab85009926486be0993aa009bfb0b2d3493c21009712220190c36f20099bac7b83087e4d009386eca818065430097050746af917a8008dff10ab5d1ae5b008d1c075ae3cde38007f602ffbb3b23e6⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105144,0x9bca84aa04802b900971eb912805fabd009b104fcebb76077009548567e9c379090099195fd22ec37b200932d6acbdda86aa0095de8adc5834f5d008f8ff303bc8d2010091fef6b0f346169008940fa144f6ed560083f7f20be042df30077a15a3e3ff9f9c⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106336,0x8f171c83abcc810008f250c2dd4146f8008f2cf033cbf4f71008b01709cb9751b9008b4592f04563fae008b671e1f738950c007f9b2cea8e0d2ab0083e8a35f6461f3400854dcb6de811b110097f75d5cb42684000933942b79a8b1cc009725cca5207e5fc00915ec6ab64271080095248f10b095633008f32509af0da0f10091ce2b462596b71008b7c4f179adf803008d9a1e7b5102921008582b1285f3b532007b85187bf3c5e4000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108222,0x8b17e33ec0cf938008b247652c73c39100000000000000000008702fa747fe33f500874642a8618c73600000000000000000007b35b6fc15c72cf007ff7de50c18817f00950607617d075b6008f43b7e4bdedc5b00932c162f3f9091a008d62e91787003840091242767410a7f3008b2ccf257156d24008dc8c0ec4d1fc0800876fc1e6adceade0089b5a14bde11d9400818f0b38d57713d0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109447,0x871af1e406496fb000000000000000000000000000000000000831cf9de6334a3e000000000000000000000000000000000000773f5e42f91bdf4009106c3ebfbd9352008b43124183edadc008f29a40f88f532500895e3aa5cd56aca008d1ea889db2a520008724eb3c42c19a20089bdc5222e291e300835b64eb63612e30085b0db3e6f7aa0a007d2d2e7afc9e7160000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,110370,0x8d016f6bc7199b800873b6086cc2a55d008b20a9fd04afe23008551d33b0584f320089112c3cd1e99aa008312f36fb7bada00085984f0126d9f40007f22409b8a5963800815f1dff55f9e1100737dcc1ff2b4ec70000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1611828622233645613696466422925019805625973467639054822792554371

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N54
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
