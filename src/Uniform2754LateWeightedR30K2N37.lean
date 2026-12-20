import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N37

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,37,30⟩
def factors := Factors.ofNum 5188 9459 5841

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d529131ed952ed000d529131ed952ed00000000000000000000d729131ed952ed000d729131ed952ed00000000000000000000d929131ed952ed000d929131ed952ed000d17357e68fa7a8500d129131ed952ed000d37357e68fa7a8500d329131ed952ed000d57357e68fa7a8500d529131ed952ed000d77357e68fa7a8500d729131ed952ed000d97357e68fa7a8500d929131ed952ed000db7357e68fa7a8500d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨452,65538,0xd5c3b4da35b35f7000000000000000000000000000000000000d7259e5dfb9d144000000000000000000000000000000000000d7531b1a4cafcff00d906cf50039ac6d00d3fee6348a1526200d95ec7c91645a7000d55516c6ef9989b00d9d384ec403374100d5c4369012e982900db3663a0e48530300d7274135913ae8500db92f54b13577ae00d75f3b1b78c960100dba22adb7f1247c00d10b020da86aa83000000000000000000000000000000000000d9026fd4ad5b6e5000000000000000000000000000000000000d94fcef764e9ed9000000000000000000000000000000000000d9832255c54c63d00d74b127eb4f650c00d72478fcf2c553500d7b9dacc26e6ebc00d7866cd319f044b00d92652342568bd800d902bab7784dcba00d986431af1ed23d00d951b2968253a2b00d9f72a3619c421d00d991226a1fd008100d9e63a0606583d600d303dc26e42d064⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨691,65538,0xd966da4c3de650600d928bd7bbf6837c00d9850ced74a79c200d93ef1e47abf10500d99427bf87aabfc00d941452faf2b4f100d9829935af4bc1f00d91c64f5647378100d9212192563ea0b00d7194c152e85e1a00d3513046ba09bf900cf1660b9fbfa70e⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨451,69644,0xd7876d85fcd22f900d78d1cb09a0af3c00d790d866ccb6f9700d5bd051328f525400d5e53c25ff6724400d5fc2624124211300cf5553717832fa300d1eb89a1ddd2faf00d34cd8aa91ad2e400dd433d4494ef0d900d91a1c1b39b3c5300dd273e8a8c29e9800d7faacd848d231d00dbf1d74a80db11600d79363858439c5300db6ee7b9a0695b000d705583ea41ca0d00d988b904749f10600d3822376cf10e1b00d31d29608c970a800c94193db17353f800d7882ad7f61d9a900d78dda0293565ec00d79195b8c60264700d5be1c0a9105d3500d5e6531d6777d2500d5fd3d1b7a52bf400cf59fd26a3bf30100d1edde7c739915f00d34e0317dc903bb00dba0640551ad2e300d91a9446ce9c60100db7d9492ea6485900d7fb8b086d3927900db42c04a3942b4e00d79420d77d8530300d9de021cb3775d000d705e3ba5824f7c00d900c9cb0ddc64000d3834de419f3ef200d15b6023a5505e600c94886be40a2484⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨571,77371,0xd56362f03ac9cd200d568ff203bb2e9e0000000000000000000d35c7c2310dc6de00d37bbca511962470000000000000000000cbe80243a68dc0300cf2b0f405c25f7f00db8b09edc3eca4500d74c0b944fa693600db42d086ff4d23400d709362c7f385b700d9deb1cbfe0a08800d56cddc6a47864400d931d1a1673239300d3904e214dbefc700d713532a8a215cb00cfbba30275a214400cdb9d6098da3ccf00c57003eefc58db40000000000000000000d564c917769181700d56a6777da4d8560000000000000000000d35e1a7a94a785500d37d662b49863420000000000000000000cbeef3a53d43a7a00cf2d27846bf3f3e00db00471bfa3eb6000d74d373bf0bbb9b00d9a49d66690c36000d70a2d8343fc76400d938e667843078100d56e479c0c9c2ec00d791d7c8e079df100d391fec017602f500d56b6f05690bacc00cfbdf388188610500cd22ab09be04a9a00c550abe9e2c07c6⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨568,82793,0xd310bb87de79c3c000000000000000000000000000000000000cfe940b29aae287000000000000000000000000000000000000c98b1e578e9a47f00d96e9655d42ed9700d52c59d9672d59900d916db5a1468dd300d3bcb1999b2208b00d77b5d8c14f4cea00d314a57811de49700d5b45cc596ba79d00d108b59559cef1000d350469769c4fba00cba453d4bde262a00c9fbba223153ce100c14b4444798d161000000000000000000000000000000000000d3124dbfb694570000000000000000000000000000000000000cfec2112a1a62bb000000000000000000000000000000000000c98b5f3db8711f000d7dde2ba9e5dcc300d52dfd56152346500d76d49ce221b53800d3bf2b30aa93d7f00d5f2c853d8d8bf700d3163af17a7e4f000d5209e15a32f49200d10a34531b1b77100d1bff48cbb8daa200cba52fc165ea16800c95418f07ccfd3c00c1372704077ceed⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨641,87012,0xd574ef6037a80dc00d1cd695bd73265000d50e22d9ebac9c900d141d30290c607a00d357a97b6a18df500cf6ec36e68a383700d168efbb5229dd700cd2fce09cced32000cdd92a2a39bb55000c732ec72bec3dc500c546f5edb803f1500bbd8669275c57ac⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨526,90913,0xcb8eb805bdf92c300cb9bb278556d6eb00cba4388f01e5ffe00c7d8c8d7f53ea0000c9175a27751180400c92fd48310df83f48bf9a36c1bd4d5b100c30e001816a540400c36d02c0779e62500d38640e15b5838300cf341a69dfbdf1e00d30b7011780266900cd96766a4cc87ed00d13bf4882df80b800cbaa0733717d50600cf29c841cb5d5a300c93f5ceaffadc4a00cb4075faadb35a400c3a7286bb87899800c19de18cfaa655100b92bb0d736807a500cb922733bc0ec5c00cb9f21a6538308600cba7a7bcfffb99900c7dee93c112f70a00c91a6a598309e8700c932e4b51ed7ec248bfb978ba20fea6c00c313314d30ec6f700c37233f591e591800d36eec5c49ff5ce00cf3643f41986d0400d1fa2bfcde85b6e00cd996557b61c91e00d12cb0942cdf45600cbad76616f92ea200cf1eafe274f42a000c9426d1d0da62cd00cb3de6d5d12b92200c3ac59a0d2bfc8c00c194aebc42669ca00b9368cdc8069fa7⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨582,93986,0xc7becf518cf88a400c7ccfb33fd8ba3b0000000000000000000c50e9ea5dd3a1c100c53e3a97a9522030000000000000000000bd36bb24cdb16c800bf58509df5ee00e00cfd7bf5dccf421a00cb6f63214ffa7cb00cf388eb02e5a66500c9d3bd270ed62ca00cd645e252a0398600c7d6da7faee9f3c00cb4a4f1954dddb800c55e03ad1ee00d700c78431559ceaecb00bff6690fc1fdb3800bdf7f4e670a464b00b5662a09f91104f0000000000000000000c7c6c9e59b747fc00c7d50a1cc62031b0000000000000000000c5154d33c5fe3a300c54528041e9494a0000000000000000000bd52758d919f2b600bf658fac00f256000cfbc9770f79e8c300cb74d5041b9df9200cf288a328c5011300c9dafbb62f1f05f00cd53cdddb46e42200c7def7426991a0d00cb3dda9a5ccf2fb00c56518fe9a2996e00c77bfe5126d653a00c10251578aeafe900bded05b5526b79600b57543738b5af01⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨635,95478,0xc3fb8e9bdc6567a000000000000000000000000000000000000c14f30482f89e2f000000000000000000000000000000000000b9f38ddf433481e00cd0c8e719ee48f100c79f8c2e5b9a19b00cb5eda12c594e6c00c704f3bbbb0198000c98bae152c3c69800c5041ced8b1955a00c76ed6a9967b56e00c17f23084197cdd00c3b9caf2b5d47d000bbec4088496827900bb1c47723f4d39d00b163e61453f6947000000000000000000000000000000000000c50a452a6bccb7e000000000000000000000000000000000000c16516524a9fa89000000000000000000000000000000000000bb26eec69ddf94500cfbc5ed2510200300c7b0bf56022741c00cf2245533fcf2cd00c71035e60acb05600cd475bca2c550b100c510aeeaea0be2500cb2f7f40d62b92d00c1958d3af05701200c76d8253c54708400bd0da97f059b89400bdd662d8326e30600b1a71b4f8219b7b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1473,96116,0xcbee380471d3c2500c3ee2563087640600cb409d19df2978300c3356d2938bfe2800c96627fd13e5fa500c133b8a6e5fce9400c745a92c2b8d5e400bdb977104272c0500c3729fcaa978c4400b7ed3d0b829ed6900b9cf4c2d17a29ef00adabf4bc5abf9da⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨857,114507,0xbf1acbb2e81a67800bf25dbdf2c696ca00bf2d1ff6417a51e00bb11ab632ad5a7c00bb43be68a5aef0800bb6046832550f9748b1e50fa23d9433700b517513fc6a9c2800b5780360fbe97e500c927f8d2dc2dd7000c369efe8ce9da2f00c742283d25fdedc00c1791b0aa5d094a00c52a81f8886b28700bf32133a99bba1e00c1bf046393e5db800bb72616f38ea14600bd9749a88fa3d0200b5b3311cbc726e100b3fcf116204dc1600ab0d7b56756cf92⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨298,112158,0xbb29ac4bbf42b1300bb346ee2213538e0000000000000000000b735bcce862548300b76d14c087353e00000000000000000000af46b6b3edae5a900b15a4a4d753d60900c524b4bdf1328d500bf61e5ec74a1e2b00c34536d307dd37e00bd79006981284cf00c135dbf95b355a000bb3bf2ff291a0ca00bde681bfa04783500b79209056424f0900b9f15f5b56c051300b1fc0b30a20da6300b113410cd70d54f00a721ecdf86608c3⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨329,110660,0xb7496d6db6caccc000000000000000000000000000000000000b37b2c767657581000000000000000000000000000000000000abed3d11990aaa500c12d08683a9a81b00bb6b794ac7342b000bf538edeacb5a7800b989f3c6d11613000bd4a7c93c5c535000b75264423e220f000bb0a50adb3f32b500b3b2aa34796fdbf00b718b07e340b5d000ade3d02057d8b9900ad2b1dc0aa4695200a3123b31b6ed18f⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨359,109977,0xbd41e574aefed4100b782a309aacef2a00bb6d0d7f3eb372500b5a53d4248978de00b9643bb02589c0800b36968f22398f7900b71b4ccabc54ca600afb8541e1c3b06800b318d1a9d15927800a973222b8de226c00a920a254f245bbb009dbe1fe61570191⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨329,110718,0xaf5aa8aa6c2aa7900af67729e04bca0e00af6fd8dae0d064b00ab4ec4907e5559100ab8d08748698b6800abb082c997453f148a1e24e2d6c58f1d00a54053ed0a6fbb800a5b336ff33dfbf000b95d09e3841a26500b39e79fff940be000b787bf93dc7862a00b1bd8885561e07800b57668f07fc08ad00af7591cc2cd921000b31d9143910c90900abc7061c1f76b3600adfddddb90e0f7800a5f986d12c28ca000a50c6cf7645df44009b1c7ec3d692926⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨284,111635,0xab711fab70ed31100ab7e04dbffe1bec0000000000000000000a7769532084171800a7baf4f4b0dfa7600000000000000000009f69726f0bc0bd200a18ff55034ea24e00b573b2ab0b355e300afb463b804d1a6a00b39e51e27fa4fc500add252e49f929c900b18b68bfe348a8d00ab8704c4921a13c00af33bd091e1e87300a7e8a0638cd57b100ab31434462d938800a326fbce87d74d800a140d55648e8b4e00974c7cf14ea4a6b⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨306,111791,0xa797dbeaaaddf92000000000000000000000000000000000000a3c7d876dd8437f0000000000000000000000000000000000009d19579b516408600b18ca60581a584f00abce4043e9981a700afba5e11df973d200a9ef11972f1d05f00ada8b9ca8e562fe00a7a2cc0f2279c8000ab4f6f095dea63a00a505fed552e345100a7571f8a19c4e05009f196242f59f277009d69c11b392f7ae00933ea9efba665d6⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨335,111895,0xadacd65711d409300a7efec47212948c00abdda1843d0ab0f00a7092ab1fad816000a9c8eee2afd5edb00a3bd782588e134900a7630c60a156e6c00a1082041ceea33300a3569420d94b0420099ad0c6528f02b200995f1bc498bd78d008f02b4307ebf6fa⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨300,112944,0x9fa96a324ceb77d009fb92da0b2120ea009fc387fbc8675da009b90a331522a8da009bdb55e91a2272c009d02f2e31d12b0e48931f5072ff381f60095767a52f7843ec0095fb4af53dedfa800a9d0f79b56163dd00a509a9447d728d400a7ff5eea4d31bbc00a317b4bd3a4bbd400a5de504ac5ff072009fca95a73765c5c00a3645d9b032558e009d1073f30ab9c5e009f35d4c44dcca3e00972649d07f6ca4d0095475075b0b6828008b4f49902f12288⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨256,113928,0x9bc3c0d1395c0d1009bd39abca1b5ede000000000000000000097c02a38ec1671e0099090e86bc8b60200000000000000000008fb27474d7348bd0091d78c5fd8dd69700a5ed303fe527ea800a116bd2c8ffe49000a50d4ab5bca6a9a009f23bb5796cfabe00a1f7313a0b9969a009bdeaaf3fe660da009f7f196f66ab3250099246d24ac5d4cf009b738090b9448d4009359ff142fcd6ff009189a49bb59689e00878b11637a68a99⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨279,114030,0x97f29bafe92d15200000000000000000000000000000000000095114243b2a88fc0000000000000000000000000000000000008d535b882729e6c00a305fda35661aaa009d2637b670e9f9900a11e71decd4efb9009b34de27b8ca6d6009f0d8891a02fa9500990002d9ac33a9a009ba147a1eebd0ce00953a137a22eadbb0097a2fae836e51b2008f4da026e3bd9e2008dbdee4852bf5e700837e6fc70e16fb2⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114032,0x9f1a47615d5179c00993ae330f6c7563009d348aff07625b000974a77e80794974009b21b9bbc52c3c700951083ed0817d730097ba5aaecbb58a400913dfffc9bd04a10093a4f4b326713ee008b036251a313cd90089a2051d648827c007f279ec9413c486⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114701,0x91083eecdf046f40091117a557a90f77009117a38dd2fbdda008bf8dfd3dc8dc8b008d27cf01b5b9d2f008d4053d085569df00837f7eeac8d74d70085eaa42559c7ec9008740322bc807404009b2ebaadf244f20009550e22f8a4e6af009947f261cbe2c5500935d66d937b183900972ed0a68785e4f00911bb809de5f37e0093be981d0bdd2cd008d4fbc7bac3aff6008f85bb5d8c8a53c00876faf72f9e926e00857ef6433be49f5007ba0e72c7d400c4⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115042,0x8d1b386082cfefa008d24b452e8b8bfd0000000000000000000891f1bfdc609e7300894fea8135a55d90000000000000000000811d2a64c0d748000833c93e3be7aa9600973c739e1bdc25800915fb50a3ef2c1c00955683181336bf0008f6d09dc934bf4f00933e49ca48eecf2008d2b3b3a11328b2008fe3d403bac01b000896ffa0a4b2492e008bda770bc6515310083c005bb6a39fd30081e4e637528406e0077fe62e7809e40c⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114455,0x8934550f662c36c00000000000000000000000000000000000085549f3fde2d0c20000000000000000000000000000000000007d7051c093d6682009347a6ea7cdbc2e008d6c603f8a1e79f009164ad2ab7d9e28008b7d1057f499941008f4f21666ab2e4200893c56f03374468008d03a22fe43f32c008585fb01c6cabf2008905ec4390c4fc0007f9c31b5806286a007d67478e09054bc006f11b9f18be1e10⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114072,0x8f50a235c84178c0089766ff1c35fe5c008d6f22eeef5b73e008788173bfa34bcd008b580c14f4450860085428cf9e5d79de0089053e5940e9a25008172c63e7105ac80083e28fded37eaa70079bbc34e3690b080073babe54248944e0065efb343535f0b7⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,115055,0x81156bb18d8c39300812455803b6ef5c00812cc727e3093a3007bb99771cf44d3c007d1bf5b14e95a48007d3b0e78e046e8a007116b92437dce7f00755067334f86f7b0075cc1b4627df288008b563fcb108527600857b4699435eac700897005f7983d261008385b33ea3b9c0100874da7f5394017d00813288104870d870083d82aefea932e1007d4eb3b58d827b7007f648b66c3286f400770a9e9e3832b06006b00a426d6fa19f00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,116754,0x7d0684942e947c2007d136b4dd593561000000000000000000077a0076f109a05800790ce50da62569300000000000000000006ba3e46c254f70500715ae36dd47170200874d1ec332eadcd00816ed75418eb032008560915c507a6b4007f725b5499b2ac0008339cac207db661007d1bf92789a281c007fb9cc6162107380079326bc5e956ff3007b6dd1a0b21b3fd00731305fdb3023830000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,117840,0x77f8674666f82dd00000000000000000000000000000000000073b8b7ca5b404a500000000000000000000000000000000000067b0fad3ed2bbb600833a8b8a35b34be007d59003140c10e7008149f944f57c46c007b5933598e4c981007f2359f4fb9a5af007905ff234bbd470007b9a2569b6a7de500751372955d1aa5700775ffff67e56c1c006d9eb275f0292000000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118611,0x7f23b891175734400793f0f62ac11db9007d2fa6e9c24410e00773c5158cbf579c007b087ac25487e390073d58e0d18b9e5900776888ea11bd49e006fb8e12a01b27bc007318c0674745d61006502cf072b58c590000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 4586968195747633398052144393404404202986168175342910163305973

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N37
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
