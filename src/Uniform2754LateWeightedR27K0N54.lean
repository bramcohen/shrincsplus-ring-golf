import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N54

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,54,27⟩
def factors := Factors.ofNum 4297 5341 4484

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34f7c238a8bdf900d34f7c238a8bdf900d34f7c238a8bdf900d54f7c238a8bdf900d54f7c238a8bdf900d54f7c238a8bdf900d74f7c238a8bdf900d74f7c238a8bdf900d74f7c238a8bdf900cfa35b2c6d2ed7800cf4f7c238a8bdf900d1a35b2c6d2ed7800d14f7c238a8bdf900d3a35b2c6d2ed7800d34f7c238a8bdf900d5a35b2c6d2ed7800d54f7c238a8bdf900d7a35b2c6d2ed7800d74f7c238a8bdf900d9a35b2c6d2ed7800d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨65,65538,0xd5cc400b027759e00d5ccfe6e76e37380000000000000000000d7297cceaa9037800d72c10daaf86f0a0000000000000000000d748fd8287cee9500d75ccd5804952c600d90c2a9aed2451500d5049b83cd9c53500d965ed10648f44600d55bf9ce62ce86b00d9dd25eca1e239600d5cd8024541996a00db3d0f236e3e9b300d72db3b24524c4b00db9cef2668c4d4700d768ed5930aebc900dbb3f9a03f110eb00d196feaeb1567550000000000000000000d728189e4b2646600d72894bf52c5e0e0000000000000000000d77e8117b2a046100d781ddc39ed93d50000000000000000000d7a5a44b942aee200d7bf79bd24ee34700d57d7fc94b8cb3200d54f85af18cdad900d5fd261fb8cfb2f00d5bfe599213bc3300d753394ecee440300d728e950cd0774c00d7c23581a1ee2d300d783ffea5ba11a700d92334c7c3bee6a00d7cf4938ac3f49b00d91f365a5e285e800d1c2dbe66850357⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨85,65538,0xd72a14039e94f71000000000000000000000000000000000000d708be24be76004000000000000000000000000000000000000d3ef1e50ab5e93c00db29824c1e18aa900d7116b0368543cf00db42f734e1f0d5600d726d7f610c2d1200db50a73cc90006400d72b05816e4184500db44a2030292c5b00d70cfd33610383400d9f6ac4232c3c2f00d521bea0da2149700d5d6b06ee4f458400cdff49882b49ef1000000000000000000000000000000000000d77f7bdb75432dc000000000000000000000000000000000000d754321947aa4d4000000000000000000000000000000000000d53af779be8d74200d7ac5b848dcae2800d7600690d53f4e000d7d1a78d2d80ce800d77b85a27c591c500d7e62b2dfb9e4db00d780b6c0529f5db00d7d5fc3f22cd6c400d759bb928d0073a00d76b4d8e02dce6b00d571f98014c15a400d34338bdfc13f9500cf3d8f4569af1b6⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨203,69187,0xd7bca0642b58fad00d75a6249aed274500d79b6b9ee20f74f00d73a960d8ade37100d761d12d5913ba300d5ff6ad69c81efd00d70e427987ea88b00d5591beb07d5dd900d535ca76580f55c00d30441f4875420a00cf79a903234915d00c9da1e27f6e9a8c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨324,76563,0xd3d55b9d2278cae00d3de68090e6373200d3e45965120fc2800d1cbd8eb201c56900d1fca5dcf4dc5cb00d30c3a1615a822c00cb565d5b33f5fc900cdd40ea748ee04a00cf3a97dce9f28b800d9fe102f11e3c5500d5ae39dba84fae500d9a5bbe852d64d400d55c11e6182c60600d93d8daf82029a800d3e865e3053133400d79e1386f90633c00d3150c9925217f600d5839ff453b34ef00cf6be64031bdd5300cf0c1693d3d4d3500c56c2b895e78acb00d3d2da68ed47a7900d3dbe6d4d9324fc00d3e1d830dcde9f400d1c8a0d49d5280a00d1f96dc6721286b00d30a9e0ad44337b00cb4a94fcca83e4900cdce2a781434f8a00cf37a5c54f9605800d775688c9e4e8bc00d5ac3494b52196900d735fdc60efd7b600d55a67b3581c8d700d5d45bc6471505900d3e5e4aed0000ff00d532f1230d1037900d313708de3bc94700d320d8dc0ec897d00cf68f42897614f300cb769a9b13c07cf00c55c44fed5bc052⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨450,81804,0xd17f35da465144800d1865cfdee8a8060000000000000000000cf5c91280430bc300cf7f46e4def7dd60000000000000000000c90e13ff013030000cb2ce6394d9af0d00d7f09be267aefe200d398a47ee2ace7100d77f7b858b57cf600d333c6ed5d0bfd200d70b2cde8dd8fe000d18b4fee8c78a6b00d5409feb9ef0c4900cf9632638e6d4a800d3106cecd0df4cc00cbb3ea3a9c9086400cb02fd09112963c00c1b61fd352c4d4d0000000000000000000d17a8f445b0779600d181aefe0e1c6dc0000000000000000000cf56bd01b9bc9b600cf7951b5efdd8830000000000000000000c7f3f563312f61400cb21f14ca7f476a00d56d3a38d5767d800d3948d3dea73b5600d51b4c3352fc83d00d33087d232357ff00d38c00e30dfb40200d1869ce19b32e5800d1dda691cdaffcc00cf90283e57007d200cf97ebac5fedc0200cba86726c2b9cd500c77f1fb689a31ae00c175980f3444a86⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨468,85397,0xcf1b88ca9d7f507000000000000000000000000000000000000cbee7660a2aa0ac000000000000000000000000000000000000c5c8b82b8ea892c00d59be8741edc34200d14d6d1b55fdb3900d5301398fae77fd00cfdeb414612e5e200d390ea7a24aadc100cf1ff9493a05b8200d1c09be52176b3c00cd0c8ebb91698b400cf551ab99fe8a2700c7b8f3b8b4fc45200c735d877327cb1e00bdb07eefcffadab000000000000000000000000000000000000cf1555a598e0a7a000000000000000000000000000000000000cbdf6201fd6a09d000000000000000000000000000000000000c5999b15dfd51cc00d32fd592169344f00d147c2b892a3e6b00d1c2cdbea7ec07000cfd5db6ca7066bb00d12a37e512ad16f00cf19bb4a459f67900cf4fa87b864fdcf00cd04d2bbf906ca100cd00fc7cc7536ab00c79e7a249539dd200c3cd6bea7d16a2e00bd65f7b1020d748⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨473,88428,0xcfc38775c79fed400cddab20f76fd56500cf42b52bea37a0d00cd45c4c4ee526ad00cd95ad66476c03600cb6d101bab0821800cba800ea521b96600c92b6484a9cb81600c91be0981b5016900c343bdd0cadf8f100bfebe8b9aa2841400b910f725f507d8d⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨325,91548,0xc79175c16f32bc000c79e60cc81b7ebb00c7a6dcc530944d700c3e72b182f208a100c51deb8ef445b9f00c5360ae8c9827256abbdc7d62f61118000bf28440612653b500bf8c7b703b4cfc800cf8d0a5c3843c9e00cb3875987835cbb00cf0e6ac88e77b8d00c999ce7b8063bd200cd3e2ef13999a3100c7aca485151658700cb2ccf8d5b8972d00c5455990c976fc600c74e3bf536c64f400bfc9d0c405c1d0300bdf0c04286ae5ca00b580ec670805c0000c79271faccb1a2a00c79f5d05df36d2300c7a7d8fe8e1334000c3e8eb46ac5c35500c51ecba632e38fa00c536eb00082047f6abbe614992334be400bf29d1fd4a007ee00bf8e096772e840200cf0404db7b2eb1800cb39193555baa6b00cd647737a21a92e00c99aa8cc8ad88e300cba5b7fed90b25f00c7ada0be72953f200c9931e3fe555a6400c54639a80814d2100c5cc3308739488800bfcb5ebb3d5d13c00bd51827070fcf5e00b584eafc6d8cf26⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨390,94024,0xc3ce3599aa45af500c3dc6bd5f18bade0000000000000000000c122bb35eddc3d200c15280368c1dd160000000000000000000b993c0366ebd2ea00bb8c3f29027a5d000cbe21709220f14500c777402e7d5644400cb3fbd42669bfff00c5deba9e578ea4300c96e71a9388484900c3e651ece90080900c7584c6861b9a0c00c1725d7f497112f00c3a3733b874060c00bd1a956c12135f300bb5996c618edc3b00b300171fa131f9a0000000000000000000c3d8c6e8630781500c3e702f9d3b90900000000000000000000c12bcd0f6f79d9700c15ba40736909c40000000000000000000b9b0f307b2b61af00bb9e7ff3e21ce2c00cf15adacaeb217900c77ea0da59f892500cd70551dc60425400c5e8470d3438bcf00cba6229f584368200c3f0ed0a13261fd00c98c9fc51ed3bed00c17b8cb66a15f9100c5e33276cb4681800bd23db54148e6fc00bd8e1c582427a6200b300ff96af82655⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨815,95063,0xc10f91f50d1c248000000000000000000000000000000000000bd75df457c9af85000000000000000000000000000000000000b74c8b00128671300c917efc29a80e6e00c3b1cc550241b7a00c76ff0bcbfd4a7700c312763c84f5d4300c5a3a2a3bbbaabd00c11608b1122260900c38cca77eddc02700bda6f56c70d682500bff15dbfa8583cc00b926f3924bacef800b7925638bc4463400af0360fcb3adb88000000000000000000000000000000000000c11c61c655fb017000000000000000000000000000000000000bd8de02fc15379b000000000000000000000000000000000000b780f1eca676f8400cb427b0ac5cc0e100c3c2c81d05982bb00c9a7dbeaef5c11000c31dba3fdeacb8400c7e369136dfa82600c122eefa830cd7100c5c9181d37da3a000bdbf795b6f47db600c31e7a338882f2e00b94496fca4bd1fb00b9cf7ba34ba127e00af4fb53830229e1⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨932,95386,0xc771a472930982700c107f8d50e9e91800c5e42f0f5063ee100bf4e5469231e79800c512b10aee2a44900bd538d8bd1fdbf100c300350bab2617300b9fbd794729ce7c00bf330e504ac8f7700b541c6792d8941c00b5dcb6c6514dc8200ab4d7f6ea0e52e2⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨517,101256,0xb9a4012ddd21e5800b9b1e08c63cc23f00b9bafcfc7392fc600b5ee63839cf592e00b71eb5f8754ac4c00b7353a0d0c4f2416aaf375f14f6ccbd200b140e2fd745fe0d00b1a961ea30cf18000c32683ce6ea62dd00bd8eb2997169fbf00c16b2d7fcc1db8000bbd90e6d363ad5300bf836d7935e90bd00b9c1320f7316e9200bd52b615020de4f00b74383bacedb06e00b979b00f1f9139700b1e955b4117a23200b15dda1ce6f9f5000a7dd1939a8ee047⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨298,102147,0xb5f5137f1de27e300b7020a5c9a577d20000000000000000000b338df11ae361cf00b3670cac29f260b0000000000000000000abd322dad75bfdc00adaf5306c9967fa00bf5f0d2ddd1441200b9d3a0f798bfed200bdadfef8be7250c00b9140ec7265b5d100bbcb1004241f98b00b7074499d16ef5400b99a36c4100088200b385ccfba72721900b5f1af4a2298db700af30db75159f5f700adb44c12c2e04b100a51c0359c12d506⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨350,102176,0xb334eafaa06283a000000000000000000000000000000000000afa181fff4d28e7000000000000000000000000000000000000a97a39fffd2d82300bba33448e26115100b7152e1e98f57e700bb0126730d08eb200b548534837acc4700b91447138ba030d00b33bd8695e16e9400b5f3138dd70d49200afd29400d59675a00b3318c64057a3ad00ab42b0a3b9f1ecc00a9fe01042fddde500a12f860895e3481⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨429,102343,0xb7fd03fe77268fe00b34d87459f3b17800b73777a684dd68e00b189de4b3107a3e00b54ca1b66b84fd700af77292982f164a00b3268724ab34f3100ad07aad4dbc7e5500af53aa38f8506d900a72e785dd34fa2700a711f73de43aeed009d205b9a5c9d019⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨293,103474,0xab952f578a7fde500aba275dc2e4f35700abab2de8da3de5200a7cee913e8216a000a90cbd4b09f136e00a921fbc38cf44956aa106a2efcf4c49b00a31fb134e17e53900a37d52f1a52d4b100b53693d3de3425500af9108c6a5d070d00b376d2084aaa27a00add1d03c2774ed900b1876dab4f6695b00abb11e97073fb2800af4e1f0d02066d000a92f76d28849a7200ab676d8185657fa00a3b6a09f681738700a33986229356e9f00999da1e84b53607⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨257,104391,0xa7e28501201370a00a7f0f43028184d90000000000000000000a524bd68678849400a5502ac7d9bb44e00000000000000000009daee1b33ab2c08009f8b185e79c61b000b171118909848c700abd779b7226fa6500afba49b66b563ba00ab103a01f8d9b5100adcd797d6cd9b0500a7fb029bb6672ab00ab91f86bf3049f300a56d1744bcc454e00a7d923d94a34cc900a1157c3334f9ec3009fa197e58ee195e009707d32c9beec63⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨308,104450,0xa52938daeb00e7c000000000000000000000000000000000000a18889b001815fe0000000000000000000000000000000000009b65940cdbee6fc00adb7d2c19315ed300a91720d776fd51e00ad07e708069d91c00a7435172c30fd0600ab1525d54420e4f00a52fe3dbd3d9a3700a7e9161a3563a7000a1b69be7e5e96b800a524f531aa42802009d2c7201db9b137009bf87f5e6c97b3700932507fd7613cd7⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104526,0xab0a24556534ef600a54f35c3d3b57a000a93ef87d557862300a383ab3d5e6797000a74db43975a8d6600a169de2697d58a600a521e6a4f890d8a009df463e046bffdf00a14a289ef0d64510099217a1053582a9009914079abc8a2da008f086dcf732d5e4⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105180,0x9d7d18cac6d36fe009d895b1db9c3725009d918979cd8c88f0099ac7f00e5b960b0099f0be524d14a0d009b0ba99bfac933200914e2722787c3fa0093f4a56e1ed539300954de29f834ac4700a7374b9cc264e4e00a18673d0cacc00b00a570f73c59c1ccd009fbd4b7d85a938900a37a891c9ed5c28009d96f46d266092600a13d554cbfaddeb009b17c92f21843c4009d4e47641e78ad7009582e257aa332d60093634f8f35ddb0c008701a4a7e0d7e29⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105815,0x99a265a3d36fbe10099afaa9af69804e000000000000000000095dec34edf3bdd9009716f953eb1355800000000000000000008d1aef3f8766646009102377b0e3688600a3559e051d99363009daae2a267552a300a192ac9d5929111009be477803cbf869009f9bfd98aa476c20099b8c7e47709e4f009d5d49ffda559ac009730f2ae2af1b330099834beb6eaf07f009190a9b5e955033008b6af68ef2bfb4c007f1fcdfadaba01b⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106027,0x95ced0a00694d820000000000000000000000000000000000009312977b76fa3b7000000000000000000000000000000000000891a95a0256e2b7009f7346c99e88ca40099cf86933ef7201009db4a05faac00f3009906677576daa2c009bbd2d531923ea40095da5891378441f009975c6b37418ded00933af12fd1f1c7d00958dc37f65c0734008d2d584f6dd549a00830ae652c2e2d5400000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106758,0x9b8e3eea125177b0095efc193601bc700099cf9007b89ac24009514f5340eb809f0097ce4b3ed72a8db0091e3aad4934855900956fcecc09ad604008f1c0c956a2a42f00914c0b888a92b480085486a232c46b180000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109028,0x8d8c41758697e7a008da29e4a96ff19d008daf47b5c0f389100891c023711fb76500897cc9bf49b61d10089ac6f34c9721e2007b95cd83ab11f46007ff03c60e8b53b9008153aab53112c6c0097996667edf037f0091f91a1a990fc350095cefb5c803fba10091102114a2202eb0093b45a29da0755f008db7e858cbba7d9009135f09d7491b840089ca88f92185f26008b86eb3c7e43153008189ca3a2bbb8680000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,112191,0x8956ad6cd1ca3f500896981ffad52585000000000000000000083bb6c9e7846dcd00853673d72ebc1f200000000000000000007731aaf94362ba8007bffb3f1de5a47b0093841dce90d86bc008dd8f84b209bd5d0091a8f9abcdefb86008beb2ff0547ad1d008f7f799cbd58b01008975fbd48f930c5008d0555c8b922b6300856d14f59983d3e00876277d4a278db0007d96105b5d456980000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114784,0x852611fba243f4a0000000000000000000000000000000000007f9aa9da0a8e43b000000000000000000000000000000000000733b31f59c17a44008f5801edcbd9e4700899f0bb556d954b008d6fb0790747cd70087a3bb5d1171e5e008b423bf0c969600008533a589d11329c0087acf08ad4d795c0081195338700946a00833488f2afba4fe007931dd5284a7e980000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116758,0x8b229936493cc5900855bf8a1fcce62a008930d5160c12e020083587d95c8703000087043509cff6450007fe60acac70f89300834cf0e5739d767007b7e8088b446783007dcc7da3b8fac31006f78cefe79876400000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 23161733882955668374905992863718712371285227077946862189786863623

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N54
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
