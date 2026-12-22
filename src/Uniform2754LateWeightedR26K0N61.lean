import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N61

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,61,26⟩
def factors := Factors.ofNum 4277 5216 4447

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d347a21e6545d4f00d347a21e6545d4f0000000000000000000d547a21e6545d4f00d547a21e6545d4f0000000000000000000d747a21e6545d4f00d747a21e6545d4f00cf998aa5fe974a300cf47a21e6545d4f00d1998aa5fe974a300d147a21e6545d4f00d3998aa5fe974a300d347a21e6545d4f00d5998aa5fe974a300d547a21e6545d4f00d7998aa5fe974a300d747a21e6545d4f00d9998aa5fe974a300d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨54,65538,0xd5d1376c4a30b0d000000000000000000000000000000000000d72f06562ac6812000000000000000000000000000000000000d761558ba9e22ea00d90e90aa06c2b4600d506ee58f2256fd00d969234d090bc9400d55f1712f20e83600d9e18006d1c533100d5d1b9222766d4000db401a7c26b225900d730a92dc06455400dba193c1e27e00800d76d758cd5fbbed00dbbc8ba5b9b504200d1da750433c211b000000000000000000000000000000000000d723cba56726c18000000000000000000000000000000000000d77be48dc48f935000000000000000000000000000000000000d7b9d3980aba5ba00d577e7494c8138200d54a07689a8a21200d5f5b1e29d598a000d5b894a8f0a21a200d74e4ebe894f67100d7241e3c330039e00d7bbe6cd350298800d77df9ec4d168f700d91f9da922f445d00d7c9445988e2e9300d91e718666a68f300d3020dd8beb98ca⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨153,65538,0xd7a0219454b8e2c00d7577c4b9b8ffb900d7c4b2d7380edf000d772b54c1359d4e00d7d96ca817d434d00d778958627b1b5900d7cb77d9f48099200d75435dd666f88a00d7675205a04228200d574652717826e300d3637be7a7966d200cf706cf0dfa5a7d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,69037,0xd5ec7b6f7843a1f00d5f3252422d601e00d5f785665f463a800d529dfbda4202fe00d541ed8c32d981100d54fa22e971b1de00cf60e096896792500d184d560a6ad51a00d1f81c6e1666c4300db86337715f69d000d75572ce5ad414700db687c9c5fa63e300d736a59f8e4a13c00db35a252f64921300d5fa809fea00a6f00d9d7db73bf55fe000d55854a2b24762300d9106c2efa4034000d31f54b84a09a1100d36320636193ed700c9708087904f9ed00d5e9786e899e48000d5f022233430a7f00d5f4826570a0e0a00d527989da5ee78400d53fa66c34a7c9500d54d5b0e98e966300cf5656074b7325700d17f901907b31b200d1f2d726776c8dc00d91502f41e87c7800d7538d91a878bec00d900ae42a3fd11600d734e5090d02ba900d7ba2bc613f05de00d5f77d9efb5b4d000d75239c46bde28000d5560d82b415aa800d5870255ea357e100d31cb2147a8c85f00cfd70e84554a22900c95a3cbbbbe88b3⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨612,76263,0xd3e5f2085c7844e00d3ece92108ac7810000000000000000000d1fece2832f280400d3135dab0b1ffec0000000000000000000cbfe9ce4bc2840500cdfd411dd6496a100d9fc73298db8c6800d5ad868cf77bf0f00d9a6eedc135351a00d55dfe5d97c20b200d941e7b306e7f5600d3f1b639442c1ce00d7ac0a99ae6dc5400d3207980a38943700d59d81d7f3c611200cf644f1860e431300cdee564c5f3b9ee00c5b4c6c18ff0e210000000000000000000d3df223d7fad76f00d3e6106c0207a880000000000000000000d1f53a9eeea901700d30e7c867c5c3130000000000000000000cbd7a46a77b802a00cde82546d24614b00d76b68ec3e8d05700d5a875f17ddb6db00d72f72c6ba9089100d559a964f40e25600d5cf4647acf8bfe00d3ead7716aeb17000d5355cfeb1cac1000d31b8986e5b8b8e00d32bba8af71ef2f00cf5941ffe66740800cb59bad09e03e3e00c56207a650b0ac8⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨487,81482,0xd192aac2725e04b000000000000000000000000000000000000cf814089f5513f9000000000000000000000000000000000000c9aa470416955c400d7fb9634cd47f0800d3a2708a5f51a1200d789c9d95e53ebd00d33ca002183a05900d7135dac4af1cf500d197e0e3b9d41f700d54982b5bde8a7300cf9c93eebdf964c00d3105b7cd30de7900cb7c76d86a6d20200cb29c7729d7065200c1b157737d1a51e000000000000000000000000000000000000d18845d23d09c24000000000000000000000000000000000000cf7380940e66204000000000000000000000000000000000000c979bf168f7f4d300d56c71023ccdd7c00d39a047d4c5c1dd00d51c0290ea525b500d335b18b9f1534d00d38e8b9ebba53c900d18d6c71a90ef0800d1df8b8e5f5bc9900cf8e84d4d122cbc00cf8e7f4f91f480a00cb617242d5b13da00c7a4ab0ee39747600c15c317295d3221⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨436,85713,0xd331d08e393c37b00d14c4e299e1ea8600d1c3eb8ead15f8f00cfd875164548aa300d127e4400eb7c8a00cf1589706f1ed0500cf44a88d04128cd00cbe4ddc7678900700cbd111281c80d1500c72b8c5ae8020a100c3d9325777f6bad00bd1fb57cc39fa9b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨300,89546,0xcb44ee758b8da7500cb4ec09e6510a0a00cb5533d8c96dea000c7a3e2b4c6307b000c7e872dcd78c13000c907c1ebc63339a78bfd5ea03454eb7300c31843811de8fb500c374fdb082dfd4f00d329a997b4306a100cdd8bf7925e8c9c00d19f5029decbb6700cd3e3e9d1c068bb00cff80a0adbdea2300cb5998d14561cb000cdf01cd0e4943a500c914270d6b8e3e400cb27d92b9d7049100c3adbda8076165c00c1fc72362dc361d00b9a1b333956dce600cb45bb3af8ffbc000cb4f8d63d282b5500cb56009e36dffec00c7a55ee1bbdf96900c7e9ef09cd3b2e800c9088002410ac7778bfded68f5f48f9a00c319ba1922d10aa00c376744887c7e4700d1801afdf6f6e8300cdd9bb3201e8e6200d10d9a6fa903fb700cd3eea90c35484500cf48e7c6c3a303c00cb5a6596b2d3dfb00cd4714512c3024a00c914e523e665cc000c98f65e8158756a00c3af34400c4975300c15377fa9948d5c00b9a5e9507be76ee⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨412,92392,0xc789695d9c6686c00c794ac13ddd65ca0000000000000000000c5072ade7cc77ec00c52eddf6ab6e9bf0000000000000000000bd8ca43f8f1cf8600bf81553177d7bb500cf805d9f49427f800cb2d5e3cf87925b00cf03f41e729b96900c988e6a6b38a8e600cd31e88fe1dc91900c79c8227cdf306200cb29d654815ed3600c54950bacbc7a5800c780954a1a41c5400c10f64bd9d0f16000bf614ce71a6cd9200b715528497a03c60000000000000000000c78b1a6493b3dea00c79661d712ff8fb0000000000000000000c508545a68ffe5f00c53016afe300e100000000000000000000bd8a8d905cfbd3e00bf826865448a60200cdf115d4ddd598700cb2ea19528e828100cd5248947ae4fb100c98a8a214397c2d00cb8fe1ccc1543a000c79e3b24e77d64300c9887131d4c305f00c54a931fa27426200c700b3cf2d2e29f00c11011a6249a4b200bddb1fdeb228e8f00b707c8d467437f0⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨461,93616,0xc3e38c6d75ffc2c000000000000000000000000000000000000c15e976343642a5000000000000000000000000000000000000bb52664c61d763000cbd694ced2cce6b00c76ef7f2eef64b200cb3aae5c816a1c000c5d977786207a8600c96f8c159255a2d00c3ee384a9392a5400c766ae96796755d00c1887b58527328200c3d75c44f39d0e500bd25649f613e06200bbb2aff4d90119f00b33d56e12b77bdf000000000000000000000000000000000000c3efb3268a6cd26000000000000000000000000000000000000c16910b55544d83000000000000000000000000000000000000bb64c2be6a636a600cf0b75938ccf75200c7777fd29fb704e00cd65b433271b9dd00c5e47a37863daee00cba1cc3c855758100c3fa67b7b738ec500c997b8750c0076900c1930ebd9fc8dd500c70be6f13075c3b00bd2fabb79e731ed00bdee1e0352ac40900b336f943d068bf9⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨971,94070,0xcb41a5d6e1c334f00c3cbd033f22ae1400c9abfd2956c99f300c32780fe293bf8b00c7f033e40f61e0000c132c82d8bef25300c5dc5355423f50100bdd8fe9f67905f500c32a5d300e88ca600b936cef35979ee600bb137e5c34d4b8900af7075baf9f79a3⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨588,99838,0xbd8350968c06aa200bd8fac9cd8b362e00bd97caa74ebbc3300b9d71ef9077aeb000bb100608ae3b0c900bb24ccbb5332bc500b33dd21ce01f75600b5430b5452c18c600b5a7824052d7ce000c701aba4ae5586000c160c63f905abb600c542a75ad92f41c00bfa98a9a6175ce700c35edbf76dbcf9100bd9d5268ab9065b00c139f74acc6989000bb31fbc9629deaa00bd69ff3a8e11e2800b5e4fe720c554e900b56dc2d5de8c84800ad118f3c0fd449c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨313,100957,0xb9dc10b08be834e00b9e9bca0380a3330000000000000000000b7339ce29c90a1e00b75ed24a113d9800000000000000000000afeee74cb60839200b1c0f553105a95200c33f078f254159000bdaca2974cbeb1100c18bd6124cb400000bd0099f87fffe5200bfad9f70a02f67900b9f3421918dc39a00bd87fc2533d30a500b77b938ec21c15900b9eb5092123fea800b3379a79735ffc900b1e40044438755700a94ba9af68d1a90⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨366,101103,0xb72e4a17b92d67d000000000000000000000000000000000000b3a66e26366ddce000000000000000000000000000000000000ad9f7133b1e2f4c00bf89c785391ff2800bb06636d91f6cb400bde8d7fdb0f94ae00b93ad952a2570b000bd0aba19ee851f100b734c14cc0be13000b9ebccb76fa763400b3d519e2491f3e700b73736697e9472300af58b8db7bd566400af24942a63b5e6500a57307300b951c1⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨436,101304,0xbbede9ebe2c79a200b745f77b8e6858500bb31c0524c59a1100b585e93840a054500b94bbd41678419e00b37ae489c69c93600b72c4f83425f94e00b1134db74b6625800b367ed55a26361700ab552e86fbcc38c00ab4d274e38bd37b00a1742f9077e560f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨288,102386,0xafa92f78b444e5a00afb697cbef14a5400afbf660cb14da7900abfa5cb0eb9833f00ad241c552351f1200ad3a4ad0e62aae878a545210cfb9bb1600a75095a5846c99000a7ba3324f47c8af00b9378f4cb98c44900b395336160b438a00b77ca09a240052100b1dd24de36b6a0700b594658068b558900afc565db661b38200b361e036d82b10000ad485e2d904af8b00af8eaa8d08ae6b300a7fad6516aa809200a78f356b76e19f7009f1869cabf5f48c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨270,103227,0xad0697fa4efaadd00ad0e11382c790410000000000000000000a94cf25d8b7231f00a97b369ff7cd5530000000000000000000a30e899d6437fba00a3ded5375ee0da400b57f3584e157fe800afed42ea37e43ec00b3d13581b49915100af20f503ebea21300b1ee3b86714144200ad13457079d0a7d00afb9774b38f5bca00a999ffce75f967800ad0ef3020246ce600a54ab8fed7f9b8e00a510d972db4f012009b6dd3d4ef649b1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨329,103245,0xa94f679695f4870000000000000000000000000000000000000a5cd587231f2e2d0000000000000000000000000000000000009fcf09ed54e52c800b1d9d5bf230a1c500ad2ef379f7fafe100b1201cf8f8792f500ab6425b723d6fa400af3427936429db400a95682b72bf3d9000ad16b66f2ece5bb00a5ff802b1ae86dd00a95b4d9414d254700a17686b117cc45f00a1544549a4c39750097a3adcffbe4e74⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103322,0xaf29f652f3f458300a979e2317d92caf00ad69def2149a2cf00a7bb85981c249d900ab8192fc654a45400a5a7b48dbaa603d00a9578ee2d0b65aa00a33033594e25fba00a5984ee98b07d7b009d800b708cc175f009d894837fde15d20093922dd3fbc7d73⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103944,0xa1cfacb5f7a7b2500a1de075335fa3fb00a1e79b93edbb7b7009f10678cb469289009f39e4d50bd3c0b009f51594343538260095e070e9c308e7400995561a0b2ebb080099c43df6345536200ab68d4d35f6dcbb00a5c7c1cfa00680a00a9b182fdf9aef9900a507e03e635acc400a7c54d6c710437300a1edf389555738e00a5868d078ccafeb009f6016c162359f800a1b0819b52e757e009b0547077141a4e0099102b10f7c3049008bc5a37bd4b9009⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104558,0x9f0655f72a8404f009f0e4ca6ff1184e00000000000000000009b396d80ca5d0db009b6a798789ab449000000000000000000091a3ba4e3b0e5a60095645025b7942b400a79860374c59e6800a300f63da79516500a5e7f85508ec29400a1281cc99c8955a00a3fcb8e74bf0826009f13c3bdfb021b000a1ba8d24742cc8b009b8aa04d94d2bc5009dff2f96c50f0840097117cd2b81712300913be6e01319a2200851951a4917e4d2⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104813,0x9b2993dcc60caae000000000000000000000000000000000000976d9c17afe81ca0000000000000000000000000000000000008da58da406cd42c00a3c956d5b6d68c5009f1f74a67c89ba000a31062a042f4c51009d4a1eac6266f3a00a11a78c95017972009b30aa0fbff8904009de4c29569bc93a0097a067a206d6d74009b09ece5fdf70100091a08a9a0d66b4e008904365652705fe00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105680,0x9ff7cd9db7108a1009b3b914352bdd90009f287b29425b72d009964e8417f93332009d2be91487739a700973d2333e52c4820099e5c8e2da0e5c700937e4f1048b6b6a0095c16c2a231544d0089e9ebf166dbf6d0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108103,0x93088fd00d7e391009317398c4c89e4c00931f86ecd7c9a89008d84d81c1dad077008f038d0ee703497008f239d7d874d95200812eaf0f183b0c500857223087d49bab0085fab51d43b1628009d089f0d5b529d400974855bed730167009b2e093e2eaffb70095656bfc18567650099201d7768173c30093252f1d30aec3c00959fc66ee4a0c4b008f37df2eacd8d4100910e6a52dede1e2008725b93c7a9d4bb0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111392,0x8dcfc39758b3e6f008de8b49083aa0af0000000000000000000893629079c06f8e0089ae262fced17a800000000000000000007bc7fd136ac523900817dac6e108f8330097fe5089147f2fc0093388a33293ac4a00971994920afeed80091476a15814828b009500c308a5f4972008df93c11c1f10f0009163267114c97f70089f80639ac6b1d7008bf1d91e89dbba700832ee0ea851d2560000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114034,0x89937032ac62e8e0000000000000000000000000000000000008524607e56d3e6f00000000000000000000000000000000000077d633803d879080093cad324277a2ca008f162554325cf2c0091ee06d7fc53f27008d1ba4891a51965008fb57f65b9b83c40089a598a30d56168008d27c8afdb3bcc400858bada1b4f012b0087b73792d9fc279007dc8482f52bdb2e0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115983,0x8f88ff1211d9c8c0089d8edbb0f498bb008d9f620367f291f0087d84db92890073008b66866bba2dfe10085524630351adf60087d270bfb6eeb710081132146190c21500834ae97b28cf4dc0075190eaed76801c0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 182430045104990365350295725317666776306732917835964217015534144367

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N61
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
