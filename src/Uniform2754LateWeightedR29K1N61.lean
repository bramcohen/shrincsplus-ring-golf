import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K1N61

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,61,29⟩
def factors := Factors.ofNum 4277 5216 4447

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d347a21e6545d4f000000000000000000000000000000000000d547a21e6545d4f000000000000000000000000000000000000d747a21e6545d4f00cf998aa5fe974a300cf47a21e6545d4f00d1998aa5fe974a300d147a21e6545d4f00d3998aa5fe974a300d347a21e6545d4f00d5998aa5fe974a300d547a21e6545d4f00d7998aa5fe974a300d747a21e6545d4f00d9998aa5fe974a300d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨54,65538,0xd577e747bf7ab0f00d54a07672d20cf200d5f5b1e0835858c00d5b894a7012a94e00d74e4ebd1c3ab4000d7241e3ae2e50af00d7bbe6cb458b13400d77df9ea85384fc00d91f9da7d2d916d00d7c944571ec292d00d91e71849ec84f800d3020dcba71b468⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨45,65538,0xd77a50368c670a800d77ce5c670e651b00d77e98452ca295f00d73ee21ccf5309700d74c62ff20cc9ce00d75414ae956f39400d3071c6735a2f5800d505f4c6071b57000d54cbb33c1ef81f00db7e02d534091b500d75f120c455a75b00db9ea27da247bf200d77a8491489c71100dbb0016d35c145100d77fc049ed9297900db9ff3d4bb3369d00d758f692dc6d11500db40a2391255b4500d5780bd4cfa1acc00d711a8685ac213300cda77a3046a389f00d7761f2d845ea3400d778b4bd68ddea800d77a673c249a2ec00d73ad86aeed93e800d748594d4052d2100d7500afcb4f56e600d1f508ad80e4e0400d3ff517b990628900d5466f2b87573f400d90c9325255cc6300d75b6caa7ae3cfc00d923ea10db6ccbc00d776860bef4f82500d930a2cf49254d500d77b8f40e58a30600d926128485c24ea00d754ece0fbf346700d7c4f6330faa04500d571bfcc95096a100d36df2b31ae0f8500cd8e25dc9e4aeab⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨51,69184,0xd70260715e4f61e00d704cf707db760e0000000000000000000d547077ce8d186c00d55850cfc6bd7000000000000000000000cff6d4549d7e5ca00d19e7b7c8ff961d00db9513d8822f9f100d76296ba12ffa2800db75e697db12ecc00d7424057a8974bc00db40eec40f23f0700d7067aa71523d9600d9e8b902fa6caba00d563884eed2943d00d91747a87efa2a000d30fdbd2680b1c400d32bc46e3c2c0a500cb1c84b4dc176f10000000000000000000d5f679be035778b00d5fb4b54158a6b80000000000000000000d53a15b32fcd87700d54b3596763f3630000000000000000000cfa5bc3eca6a6b300d173fee9202b7d700d91f9afc9427d8d00d75ab6c419064f700d90a46a4ca3a85100d73a9d18f48dd8f00d7ca722035018fe00d5fe994d5c62ca100d75e86d7d9ef72a00d55652ca6a2700a00d59155e9777651c00d1f40b2f740628800cfa3fb4e1c50dc400c976bc7b7f9d088⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨48,76715,0xd50320a0892ea35000000000000000000000000000000000000d31de9943abf0b3000000000000000000000000000000000000cdea66543e36d6600db0d599a6e5fae400d5c70ce6b65894c00d9bf0466a42433d00d571a7dc1871e0700d952fe5796baebd00d505a56a7b01c3200d7c0385c2c3af8800d32c6fb3327ad9200d5aef62a266c97500cf68e3b91953cc600cf9ed5d1e3263d900c7564bce9325e84000000000000000000000000000000000000d3e701e6d7f3e3d000000000000000000000000000000000000d3042fc2fe2a266000000000000000000000000000000000000cd7027537fe8dec00d7811ab30d71fdf00d5b3fdcd7eac2d500d740d524c0e721d00d55ffa8cbc7ccd300d5e82d1f2fb77c300d3ebec38d564fcc00d5444e18d462f1b00d31252b76ff64b300d338cd51f0fca4a00cf26d9be1989d2100cd25e276d970e3e00c5a4ca438075977⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨175,82306,0xd57fa1dc5032c2b00d398acbd6825f1900d52a84d227c5ea900d3309c0bff8b65e00d3a2bf6386ae04400d17e6408c65aa0400d1f9c335615e80700cf71114c01c719e00cfad8f937f13ead00cb2c81fcedb404d00c95e70f8e3895b100c1a6fe29e0350a9⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨358,86661,0xcdee7022f2f521400cdfbf826538ca1a00cf026d9b74adae000cb66e6aaacff92c00cb9b16e8c39b85200cbb8d364a61187000c3bc4b7d4780d0800c7198df6a07a4f500c776942f98b593500d59186facc14bf200d1430d0b66fa28f00d522871fe2884f500cfc4e5235368ce800d3728b32fa905c900cf057499b714e9f00d187bba942e009200cbcbb200a2ea7de00cf0c63d29d1482500c7af82b0354bc8300c726a39c345922800bdd63301a8ef74500cdefa42961b56b200cdfd2c2cc24ceb800cf03079eac0dd2e00cb681e7c810a2d600cb9c4eba97a61fb00cbba0b367a1c21800c3c4eaa23d5a9e800c71b0aabfed3a7700c77810e4f70eeb700d502785e6cb6a1400d143b918dd2274700d3781c1e898dec300cfc5d9f65f31f6000d1e1dd6f7e013af00cf060e9cee750ed00d100dd5ba66416b00cbcce9d276f518700cd6593ae6b9c5b500c7b0ff6593a520500c572f29067fe2b300bddc13d4a541215⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨412,89691,0xcb4524103f177e900cb4d7056239a8880000000000000000000c7e24e2288971bd00c910f230511e98e0000000000000000000c17a6957184340900c37edfd79bc2e1000d31bff36605ad6900cdc2c0b420e7cf700d18d360d576523f00cd310b70b46f2de00cfe981fd5d9483100cb53349893ea81e00cdfbe0b5ce6438000c92613ccda94ee400cb69df7e8ae46e700c50e741ba7c55b900c36696a21face5000bb298009eb765100000000000000000000cb468f012acd87c00cb4eded6cfb06850000000000000000000c7e48380d4be3f300c912195f4d9619b0000000000000000000c17ba0e5e96a58d00c380466d2f37a5600d16e8381cae71ae00cdc4a6b50fcb88600d101c21f0f16f0400cd32542871db8b900cf3ee2ccf6ff63200cb54a5866b904ef00cd4d0c7d06e13f800c92742ea5796e2700c9def9c9932e5a100c50f4b489d3d77e00c1dc94e8cac21fb00bb0edc9a76ab39e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨472,91138,0xc7a9e11486c4ee5000000000000000000000000000000000000c54bb43df4536ee000000000000000000000000000000000000bf46883f7636ffc00cf7941a9e09fdf400cb29723c370771500cf03e0f977c8c6500c98c9f181588d9300cd3baf664b38a8100c7b24c4e745862a00cb438391e1da8e300c56ecc6102c5e3d00c7c415db261a89500c1225b02386a41500bfb9b30738be33300b73f4420e5b0984000000000000000000000000000000000000c7ac358a8b9b030000000000000000000000000000000000000c54d1c0f168fbbb000000000000000000000000000000000000bf42f0b4864143600cde76bec4cee2c600cb2b3df2420f51100cd51a42eee14ced00c98eef65f782b8000cb9b9fa48487d4300c7b4a7e67d9b85000c9a86f44abcd84a00c5704b8d04facb600c72b07401b65d1700c121105497d653600bf1ce474c17e61a00b71fcd229b6ec1a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨528,92076,0xcf14019dc1a3e8a00c786a054fc497c100cd77f256caf343d00c700ff82da3076900cbc0ca9bb5ed86e00c512fc6ab2805ab00c9bd5f3f5c2e64200c1b4cca7359319f00c720649909aea4900bd12a1a743f3d7600bf0f45e07f110bd00b328d980f97d985⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨773,93344,0xc12ff0615259c9800c139ab6e8d434d300c1400f7bbbf14d700bd8358dfacfbd0d00bdc11d024d88e4100bde44e8c463c1bd00b7063d60d3d5f8700b910b71b80efa1200b965bab864881d900c936874a578b86400c3e4ebadfbafe9000c79fe0a1e9da48400c338d622bd4345600c5e351ed4d4c24600c1446a1d4040d3d00c3cbb3a0dad611e00bdfaa3ada4e754400c113203f226a6ca00b999c23b8397ecf00b91176698cf641d00afdffff9bb734e500c12ff0615259c9800c139ab6e8d434d300c1400f7bbbf14d700bd8358dfacfbd0d00bdc11d024d88e4100bde44e8c463c1bd00b7063d60d3d5f8700b910b71b80efa1200b965bab864881d900c936874a578b86400c3e4ebadfbafe9000c79fe0a1e9da48400c338d622bd4345600c5e351ed4d4c24600c1446a1d4040d3d00c3cbb3a0dad611e00bdfaa3ada4e754400c113203f226a6ca00b999c23b8397ecf00b91176698cf641d00afdffff9bb734e5⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨408,94235,0xbd6d13bf929647f00bd77d15ea3c0f690000000000000000000b9ed50daf47c20300bb1ac9419d6c3bd0000000000000000000b395bbfd3acd43400b5785232afd6b4e00c574467c2497ede00c12182762b1f04d00c3ee56a8b3bc42b00bf729df6151c80400c31e1d67ac9521900bd7f4c6308b392b00c114b9be6e7c6be00bb32d7fa3c26e6c00bd6af515ea0820600b705d32c8fdab0e00b569333761a74f700ad1de76b60929ba0000000000000000000bd6d13bf929647f00bd77d15ea3c0f690000000000000000000b9ed50daf47c20300bb1ac9419d6c3bd0000000000000000000b395bbfd3acd43400b5785232afd6b4e00c574467c2497ede00c12182762b1f04d00c3ee56a8b3bc42b00bf729df6151c80400c31e1d67ac9521900bd7f4c6308b392b00c114b9be6e7c6be00bb32d7fa3c26e6c00bd6af515ea0820600b705d32c8fdab0e00b569333761a74f700ad1de76b60929ba⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨477,94234,0xb9c3c960b14bb46000000000000000000000000000000000000b74c8522a67609d000000000000000000000000000000000000b151fcdbb37c40900c1baf1523d93bc500bd58763f654039d00c126a3b176e7b2000bbba726e523b6c100bf57576f3c5805f00b9cdce17a3ce12d00bd509b86c2b882200b77301af0e80c3b00b9c1dd464ffb0fb00b31df78ddb18da800b1b01be191f23b700a939f2ece21e3b9000000000000000000000000000000000000b9c3c960b14bb46000000000000000000000000000000000000b74c8522a67609d000000000000000000000000000000000000b151fcdbb37c40900c1baf1523d93bc500bd58763f654039d00c126a3b176e7b2000bbba726e523b6c100bf57576f3c5805f00b9cdce17a3ce12d00bd509b86c2b882200b77301af0e80c3b00b9c1dd464ffb0fb00b31df78ddb18da800b1b01be191f23b700a939f2ece21e3b9⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨580,94070,0xbf09249f3cbfecb00b99caf6098091a200bd612a11dd0782100b90943f063c88ff00bb9aeff98912f5c00b713919049da8e400b98daeb33a843ef00b3a9708407cbd1800b5fa1e24a454aca00af11ed61452dfd400adda42f33299ea700a52cff3647de1cd⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨329,99885,0xb35ad24f5002b8d00b365ec69a7dffe300b36d37064d15ca200afa09a3e9eeeb2a00afe2325704e4ce800b103c91f94f1f5a78a9025ef6015e2f000ab12f5f75593c3500ab6b8107be26d5800bbd04dfa0d5097c00b73d2bdf8ceb65700bb226549bdf3ecb00b57e248c24ab5e400b93b287e12c1f9100b3722ebc1ba573d00b7189caf6fe450d00b10fa4d94160b8b00b33e34188e9e4f500aba1b1764d8ab5900ab2fe061289797700a1b5267c016066a⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨308,100993,0xafa53615e0dceae00afb1777e242e4060000000000000000000ad0c3fef8a803a100ad32d3d4c28ad360000000000000000000a5a48d522c26e4500a77dce335bd6eb700b91b04e16dbb04000b37ddca54e21dbe00b75ed32137f4ce000b1c8822ed4295ec00b57ba652c6474d200afba0095c51c96b00b358208e143e61e00ad4c826c63a210c00afa8c984b180fb600a90ac507a5bc45400a7969fad8f458db009f1765f8c5cc565⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨371,101193,0xad08313ddf143bd000000000000000000000000000000000000a96ccf4796006f7000000000000000000000000000000000000a36154a31154f9400b559778192c331200afce4a0260f5f9300b3ac339bec8a15d00af14c06fe0f28ed00b1d19cce377ad2b00ad0df1d2b3ef83100afaa8d21c3ccedb00a996273b79b40e900ad0ada709509d6e00a525404854390d000a3ed4d0d58963bc009b37ed17c4e70ff⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨448,101410,0xb1ac17aea7dd93b00ad1ba24094881cc00b10894f8547b99800ab528c68469c87000af1e22b7ace9b0200a94766433d84d4900ad01a92de3bfa8300a5d7ac47a122ffb00a932200f819356100a12126aa0737de700a116ad62b1214930097362c4e124eb3c⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨302,102470,0xa56b26c3138601900a576bc9e4d585a500a57e58820b88b1b00a1ad87d8cab65c500a1f03a676c14d5500a30b1da079a797f789b0e9c41520b6cd009d1a8311fe315bc009d74054f659a4e700af0ace88b9d2d2600a95c45e66f6821d00ad458841f6b248700a7996580d7bae2f00ab58f315e06119600a5838797969163800a92ca53ceff50bf00a3172c6a9bef8f300a55071a1dbb0b6a009daacd04013dc28009d4946852b0d6070093cb7276aa331bf⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨281,103272,0xa1bc92670530d5100a1c963b1621078100000000000000000009f17f0ab1748f66009f3f67710949bba000000000000000000097be87dc634487b00998de782de49b2200ab44c6e4cab359000a5a382275325aa100a989f255562004700a3eaed81a325c5300a7a1b9fec6d62bc00a1d250e268948a400a573fb6f7548cdc009f59ab2da53f8f300a1c5e1b8aea38e5009b14135489258880099bdc7d7ff1b214009128e869ac72267⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨343,103265,0x9f198bdce55791e0000000000000000000000000000000000009b80ca0c89c5228000000000000000000000000000000000000957a698717ed2bd00a78df15dd3c820700a1fe8d270f35c4600a5e3a7204bb61c900a12bd4bb11f3d9000a5023a93013c752009f1f9821d21b7a300a1d1c138782b2e2009bab5d2373ad573009f2067af2d97d1a009734c539fdf115e009711dd8400dc3a9008d5039cd51cdd0b⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103345,0xa3f0565db13d16a009f3bac3b5fe6fc100a32d33f2db70a39009d72242e9ba963e00a1405ba17ce31e9009b60929bbc43393009f1c74d6f4005060097f6fe5eed3a2e7009b4f6b6c218d1020093378c054790fc1009338bda687c6df200893adb20b4edaab⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103986,0x978f6ecf1b25cc000979b60854de3f040097a359157399bc60093df76e969042720095120890de8e6260095256cb5773d2bc008d27fbd72f44b35008f477e2123404ce008fa16cfd0a802a200a13300d7942b6a3009b858a1066a623e009f716040cc291120099c3c1251043e00009d8327e396723e60097a8a068985d547009b4ef36021555ca0095319c6e6c8d34a009778e4456975405008fda772185cd63c008f547289cc60ce60085d3036c71d4f6b⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104218,0x93daa499b3780a10093e83350f54afd800000000000000000009128cf42f38ba5c009152777383f72060000000000000000000896bc0a30e7da30008b903ce92679560009d67c7f42ac2eca0097c7589ff325c7e009bafe7cceab414a009707c49c1a0324a0099c6011627cf40a0093f17f4b02d9f88009790f7aeed88cdc00916dbe67aad76fe0093e3a58280e2bc7008d1a08160a37010008b3033a6750b974007db80deb9b69fae⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104017,0x91153e4714c9a7a0000000000000000000000000000000000008d69e9d3114fbde00000000000000000000000000000000000085906ca9e5cb627009998a9646e19c5900950282d7f481a080097ebb1d7726288500932c68015bbf36b009703300e197707d00911b7bb0bdf0ca30093c9ff462826709008d9685a1d16de3f00910c42b271957160087e6ecbfc2506ef0083398dd1f5ade37007726788b9a916cb⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104362,0x95ce4a5ff97a50c00912402e38fcee8a0095143b6f61a4abd008f5032283b65e2000931e2dcf1daea28008d347d9d4de98b8008fe2c8ed17e0c8200898f0fb6915cdd4008beade703383bb90081d6773727d6bc2007b0f4b5609d067400000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106277,0x89130ba88568a420089214f0c118a8790089296279b11751e0083d16dea41e5d0600852cb28fc0e58b500854e2aae9dd21bf007922a9dc8cdbf09007d6370153bd31e1007de695bc5c47db60091f8e3be1873351008d3c7dc227cfbb5009126231f35bced7008b60fa6cebbb226008f2202220defcd900892ee32dd332a16008bbc848027e81df0085634f9b9eecfa700875ef8a16ad05ff007f1a0f21cc3d9c10000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108939,0x8505226f5a936ca008511ba1fe8da63a00000000000000000007fadf24450f81c7008118160d87fb4b7000000000000000000073b5e1531ff170000796e843177d38b7008f004c7cbf4a35800893df5371c45258008d22946f31e05ec008757eeab758e3a1008b14da0861df1a200851a14c2fa99a1a00879e134c3744b2a008140371173a2439008363b37e4eaafa3007b22d9bd1bf77b50000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110824,0x7ff1e7cff8bbf440000000000000000000000000000000000007bc1e8967d3f1c90000000000000000000000000000000000006fc387425a1f8970089ecad5abe49a9900852f5a5d172d41c00891284ef800bd390083423e869ef616c008700de2f90aea4000810299b443f44d000837c97b96092428007d1b7a017bdccd9007f533161867e0610075b6297371cc6db0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112088,0x85c9eb04004d34800811890c9690beb50083f7e9461de72fb007f25d24b7377e820081cec7de7504296007bcab5819ca72ae007f4af190327afd50077bf4f0e691ac8b007b0cf0e9da31a2d006d0de5592cb8fb90000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1066833427811172216866637881815776314718645690012381499813082991

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K1N61
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
