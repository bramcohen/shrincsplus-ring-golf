import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR33K2N28

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,28,33⟩
def factors := Factors.ofNum 5394 10245 6096

private def p33 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d541c29faaac109000000000000000000000000000000000000d741c29faaac109000000000000000000000000000000000000d941c29faaac10900d1923347955714b00d141c29faaac10900d3923347955714b00d341c29faaac10900d5923347955714b00d541c29faaac10900d7923347955714b00d741c29faaac10900d9923347955714b00d941c29faaac10900db923347955714b00d9014856b0e6bd3⟩
private def g33 := p33.grid factors row 33 Table.last
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) (Suffix.last factors row) ck33

private def p32 : Recipe := ⟨654,65538,0xd762436de4958bf00d739b358857d39b00d7d8cf5d1fb74ad00d7a2c2af656b12100d93aeff052c814200d915890f47bebc000d9a17e30afca0b800d96a2e11570046e00db0cc0215d0e73400d9ad304cd8a9faa00db011a2b68912a300d1989f7151899b2⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨442,65538,0xd950ef65bf1be7d00d95363ef197641000d95500bd220c02900d913983b2414db100d92065f5716c53e00d927b190353e0dc00d1e7a0720c6332100d56eb191f86554100d5f38d5198d2f0900dd59c4436fa58a900d93d94c40d73fb600dd75c7f740eb1a400d954d03f96d7c8b00dd82705a4724bf800d95619fade9583000dd6e0ad3525797900d92c52ad9dea37200dd0c6b3253d74ba00d7226e655d5e0a700d59f1faa456c27300cbf852858b69ef800d95218939abb37b00d9548d1cf51590c00d95629eafdab52700d914b7f1038a04c00d92185ab50e17d900d928d14614b337700d1f5416750f4f4600d57219cf4989c4b00d5f6f58ee9f761300dbdd8e807d273b900d93e8e43db057ca00dd0283c247666e100d955e72ccc6cc5700dd0bc09e58f46e400d9574328ba34d2c00dbfcc298f39b91600d92d72637d5f60e00db750bfcd57e80500d724228405f042d00d510e251e3d426400cd02bf4291748ad⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨338,69843,0xd79cfed448b840800d7a15c0b3d42c2d0000000000000000000d5e4143e9c3ff4700d7015b7882be8f30000000000000000000cf69ecdc4593ffa00d1c08e086ef538700dd54827333ab4c500d9291e98c8f56ac00dd3605da4ae1cb800d909d675ec6786b00dd040777c43c7c800d7a45a753b9287400db7b8736d1c004b00d70b4fe140f612500d9889432a22f9bf00d34dca5a32f8a8f00d1501354038c6f800c7e354f6100dee30000000000000000000d7a0115924e571d00d7a471ffbf2d41e0000000000000000000d5e82f933acfef700d70374ab40e97f40000000000000000000cf71f948704da1700d1c5a0e8a75439e00dbdb2e4d791091200d92b177960f70e600dbb219d9b40b82b00d90bad7e4e9654b00db6d52c210ee47c00d7a772c109bfeac00db0bf008d0cebb500d70d7065813ae9b00d91615e79e535de00d350a600b48bddf00cfd05080628123300c7d0dcc8f0f1112⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨322,77952,0xd5667b9b517946e000000000000000000000000000000000000d360649f364d62d000000000000000000000000000000000000cd2538ce770c76c00db979eccc8f89d400d755efe0e40f78700db49d4d68d182be00d70deb62146f15800d9e084a89ffa34c00d56a9a5d9058e9600d928806aa74dd9300d377b42a9734bcf00d5e95e856cc3c7300cf3aa062975ebea00cd60dc6c87e482e00c3af59116152713000000000000000000000000000000000000d56a59d9e3bfd2c000000000000000000000000000000000000d3643877584de99000000000000000000000000000000000000cd2849259e0107700db1e905d57eb07000d75974c926e3ed800d9d1deee87de68900d710c14025b087900d954aed48bd4e6800d56e7f7cf6b4fbc00d7a70ff65753a8600d37bab0874a1a9c00d55f54274509f8e00cf3d2138ab972a900cbf169ee01600ed00c3a29f7e3bbffd7⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨555,84115,0xd7fb8f78a7ca4ac00d5280d3961e152600d77c6f8d72c510c00d3ac03e25fef17c00d5f6c2fabbc653600d1fcd806e79d53700d5125269912a1c900cfb8aa5d44b30ab00d1731680d09163600c9beed8076b51cf00c7c1c04a3a33c1d00bf242662e7c0222⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨621,89226,0xcf19739d9b2995a00cf2274617f5288c00cf285e15af9a78b00cb4f76ce343841c00cb8dc6e45dcdf8c00cbb1482c60f462d36c1e78b492eb785f00c571aa2b4b988a300c5fc03adc4e25e600d7064b6632de19d00d1a15528367427a00d56e3c297a9585000d118a77b64bb6d700d3b951baf7bb40200cf2c655c6b65caa00d1a6ffa0b18b52600cbc7cfe7c44e3fb00cdc76674148a53300c72857bea6caf3e00c3de03c5af1bb2100bb4e42a4f5faa2000cf1b987b37c5f8400cf24993f1beeeb700cf2a82f34c36db700cb53668485a2e9900cb91b69aaf38a0900cbb537e2b25f0a936c308b6155a6a7a100c57866880a9db6b00c701600541f3c5600d70492974ce2d1900d1a3de2e273a7ed00d56e2c2a113cdba00d11a6dcdb73d3cb00d3bbc5a20741ad300cf2e8a3a08022d400d1ae576502148b000cbcbbf9e15b8e7700cdddedab932e93200c72bb5ed064d8a200c3eae45ed53fd5f00bb5735b7d346efa⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨681,93147,0xcb38dd51ea7ecc200cb42cec018f011c0000000000000000000c77563ac6566f3e00c7b9d9dbe7eeb5f0000000000000000000bf5f62b3eda7a0a00c1be1715150a5df00d344aa79c027f4400cdfb94a5ce9442000d1b1bd3b29c808c00cd45bb9fa1d31d400cff1f338d08657500cb49bb88a772ac900cdce4c74691629600c7e793f8200b16100cb0bc462564d3b800c34fef9c52b50b500c10fceb450c3e2f00b7799d41a41d61b0000000000000000000cb3de19bbefc5ba00cb47dfbb33abad70000000000000000000c77de4d8944c0e900c7c2abd20390bc10000000000000000000bf849093b85a27400c1cead9614e160000d34384b30ca2da400cf0117b459fc79d00d1b31f142437ce300cd4a3519fecd7d200cff61e57e633a9d00cb4ed52977a730000cdd6964f3e919e000c7f099323dae4c500cb158bd0ea81e6d00c358dd64370134600c1181be52ee242e00b78917235a71c17⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨721,95258,0xc75c3f1f99312cd000000000000000000000000000000000000c3bfce0a1bfcf46000000000000000000000000000000000000bd1189872780c7c00cf721953cdcebba00cb1e9d9818cc89900cde4046ce1a15ba00c9681778e912f5000cd106135f066f0f00c765202369ec23c00c9f49c2e3a4b49400c501f9e645264c500c72528d32d365ca00bf31deb677e8f7a00bd2739e0210ead900b3579f1213bfdef000000000000000000000000000000000000c76526c9203e970000000000000000000000000000000000000c3cf167a654ddbe000000000000000000000000000000000000bd2fb73043fae6600cf716118ae0540100cb24a53d848cbc200cde64db7faf2ec900c97024aa899ff6600cd12eeb7daf469400c76e21138af049200c9fd697b26f4af100c509f27ff7fda8600c72e992489e02c800bf419502d1a1c7600bd30d844059dfa200b36f5dffde98a50⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨937,96371,0xcf633eaea90389a00c746bf8e1243f9100cdcae76075f979000c59621deb5e4d1200cbfbe354f04770d00c38c63ca51f33b300c9c50efb402d22300c10ed3de51d6e7b00c5eafb9df6d1f4500b9e17cdfcdc1e6000bbd4e122fc9d16d00af271de54485583⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨1388,97428,0xbf74fbafae3725b00bf830283b28e10900bf8c38de212158700bb8f723f04ae29600bbdc0a290815aab00bd03d73db9e670b00b35466849876d9d00b5a16609561ae1a00b71b39280da1b1c00c7c6968f347eadf00c35cbec21b7aa0200c721ad01f008bb900c1a957c6206a26300c53964bbe32f47400bf927f99145f42000c30cc848f38ccd100bd11b004c0987b800bf083e66e8120f800b748d522c5c3dd700b532c4a6aa16c7a00ab83cdd2b20774b00bf74fbafae3725b00bf830283b28e10900bf8c38de212158700bb8f723f04ae29600bbdc0a290815aab00bd03d73db9e670b00b35466849876d9d00b5a16609561ae1a00b71b39280da1b1c00c7c6968f347eadf00c35cbec21b7aa0200c721ad01f008bb900c1a957c6206a26300c53964bbe32f47400bf927f99145f42000c30cc848f38ccd100bd11b004c0987b800bf083e66e8120f800b748d522c5c3dd700b532c4a6aa16c7a00ab83cdd2b20774b⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨589,98292,0xbb82e742dddc7e300bb90e12cd4c87a40000000000000000000b7b14c0bd6cf49d00b902350bab124720000000000000000000afbbe7d5a58337500b1fa5c8717b3ab600c3d6214e1df3ff500bf674a41918497900c329410c995f0df00bdb30f40a567a2800c1408dcf4c5477500bb9aa2ebbb2de7100bf18324676ffd9a00b91dfb7d244a1bf00bb337c75186874e00b3789b2766bd21300b144bc3512b141d00a7a86b7d2f8a5b60000000000000000000bb82e742dddc7e300bb90e12cd4c87a40000000000000000000b7b14c0bd6cf49d00b902350bab124720000000000000000000afbbe7d5a58337500b1fa5c8717b3ab600c3d6214e1df3ff500bf674a41918497900c329410c995f0df00bdb30f40a567a2800c1408dcf4c5477500bb9aa2ebbb2de7100bf18324676ffd9a00b91dfb7d244a1bf00bb337c75186874e00b3789b2766bd21300b144bc3512b141d00a7a86b7d2f8a5b6⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨631,98314,0xb79f2600a2def7c000000000000000000000000000000000000b500cd51421b99f000000000000000000000000000000000000ad4c65cd20dfa6f00bfe2b7db2f8916700bb70df21d49797900bf31b6178898be800b9c013f2efefe6c00bd4be89e2e0641100b7aacbc814511a100bb26cb18f84929100b529a91fbfa424700b74f04f261de02d00af5b908f81668f500ad5b3fcbddfe66800a38c8003557770a000000000000000000000000000000000000b79f2600a2def7c000000000000000000000000000000000000b500cd51421b99f000000000000000000000000000000000000ad4c65cd20dfa6f00bfe2b7db2f8916700bb70df21d49797900bf31b6178898be800b9c013f2efefe6c00bd4be89e2e0641100b7aacbc814511a100bb26cb18f84929100b529a91fbfa424700b74f04f261de02d00af5b908f81668f500ad5b3fcbddfe66800a38c8003557770a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨764,98148,0xbbf25abd088a34500b77d18419bd10db00bb3c033592e14e800b5cf61ea64f837500b956a5719bc20bb00b3b70cb7f00091000b72c009459dc42100b121b1fa5017c2300b341962cb9c75ce00a9ee907b52b4a9a00a939ece83faf01b009f26f5abf4a97ff⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨404,121335,0xb1a00211f720d3000b1b1bfab5abefc400b1bd667637fdb3900ad599281e320acc00ada09d1e691808500adc9179a139ffa136a3707b549ddc58500a70dda6067985e200a772a89af5b981a00bd14500065a619200b739b4dc71981f700bb1a9a38621512c00b531b4014de034200b7e4eff4d8f808200b1c5569e491b6c200b548839f67ebee100ade2c74314d692200aff6395ee2ef86000a7b05a3b68f6f4200a5799ebc1a591db009b6cf486249d1f2⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨298,118527,0xad8f97b61bb803800ad9ffb0a63809780000000000000000000a9611c064a09ed700a9ac344371da8cb0000000000000000000a1033db75f79d4a00a3421c89417bc5100b7ecc83489482cd00b317f718d587c2a00b701dae5c84273200b11776306086db700b3c756fe8a7355600adab7159a010c2000b143b28748bf29200a9de75ca225629700ad1a4721b3d61ae00a3e6b7bfc6af39000a1a811977394ab800979aab5d66a171c⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨326,116915,0xa99527ecd062950000000000000000000000000000000000000a5921c9d4e747d70000000000000000000000000000000000009d84e72ce9ab7a300b3cdf65abd17f4700af062ab30e63c6b00b1eae6f72a261ba00ad0a53af42a23ad00afbb1c8c5ac33ed00a9a1f625b60436600ad44bcb29367c3b00a5d9fd5f535175800a92af25b36edf1d009fb411b545ca9ef009dc5eb021bff38a0093709f890b6c69b⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨362,116087,0xafc24c0391548f100a9fcb504ed00cee00ade1c5bf8aa13ba00a9043b599716f9500abb55ddcf7c2d4f00a59991b8ee2dd6000a93e28edc39600a00a1b89f42d03883700a516e215705b27e009b1f1be776a0766009999bb342945411008de667b0a463371⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨324,116664,0xa1677654072a74700a175f48becbe7a900a17f794fd6bb3cd009d310bdfb2b5d22009d6f5a63eb733ac009d92dac6e961b8436933e79976e1ee110095da870264b2a2400974623eba3cc84500abbf03bf0b9918f00a5f3993c68d393500a9da38133c5ce1d00a3f94fd588e115100a7a67ddc428b77a00a185f576b7c572000a526b3933ecc874009da961f0f8bbaa0009fc731bdd29c6ff00977c88969a5fcc000954b6557b489cf4008b3f60d06cf1c8a⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨266,117425,0x9d62476d5ba3a72009d701ed7ed2860a00000000000000000009939dd163a02f9000997be1f16886f4a00000000000000000008fc9cebbddff98000931c13ed3481ab500a7b5dc06b16aa1600a1e43e06260498300a5ce3b68e0c9b4d009fe7ffa1914c85a00a39c5b67cc75c50009d79cb15eb7883c00a126cd9d65d2e0d0099a80f2f1f64ff6009d00994f433ad050093ad14e335375b00091822156031fb4900876a98ad210b67a⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨295,117436,0x996c0695f361770000000000000000000000000000000000000956740f89d6c99c0000000000000000000000000000000000008d59855fab212df00a3aef6c1ce7f954009dd994a37fccf9200a1c7d7ef1459647009bdf1d0a4aa3f6a009f99fcabc2ca6fd0099771b1432a6a64009d2ab2a709787170095a69e89fbce9ae009910b84a52e6149008f81b880002d2ce008d9fdee9e14fcde0083476e084637b97⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨329,117393,0x9faee72b6c64a870099d645d67a12b36009dc7e48a5c84b1f0097dbf0a9b6f7ae4009b99940f7198f560095730ee711bdeef009926a3dae1d87e100918b39bf7838d570093fecc4876ae4c9008b002694a2cbed1008979a1f436e5bdd007db2a06e968ae97⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨284,118344,0x914802a1b496b7800915523fc38c902a00915dc3a04a0c0b9008d135072d9c8cb8008d4b339c67bf200008d6b0ba30941f543683212b1bb0868ae0085a9e0f0d173dc70087243b8bce642c1009bb192c349c4c7f0095d3e06350c99b80099c57f623564c150093d2b628b5b48c200978ea7e4b96f3ed009163a3ad553759e0095127a552296a45008d7f409ec40a680008fa372e3e91b08c008754c2bfdaab4fc00853458b625b37bc007b21eb172229521⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨231,119258,0x8d44fd7f2584460008d5195a14b9795f0000000000000000000891cf661b0e123700895850c912f71b000000000000000000007fa38dd904f06f4008300634a32914120097abbf6e2e332b10091c8f4d7f262dee0095bcb6802bf0b11008fc5a26dc690fb7009387013ee810f09008d5a62811dd9d61009113ba246e56da500898006f24b0a93c008bdacd7d6e8fef6008381fe5a49d900300816a17e25e012da00774ab5ed4ed446e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨262,119298,0x894f815b5a71fd80000000000000000000000000000000000008547bad50952ca70000000000000000000000000000000000007d3da55f9a8410d0093a6ec09cd6d145008dc13f8e886831d0091b8789f4a0e160008bbfa2011a99028008f866271c31c309008959a0e358d243f008d188f013d34bf0008580d6dbc9f9ba40087fac1f0724c2e0007f5d8750e36a29e007d874dd3db481e200732c6ea6993db94⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,119229,0x8fa84e2f83a98550089c0050fa78800c008dba201b636ffcb0087beae47ccb8cfb008b87877918575ce008557916db4e40df008915fa1f5ecf17700816a24fd8e7a8b40083dd26b42cb1dbb0079d7df7751a3cab007958ef13361f066006d90913d4015b05⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,119873,0x81354e9a47fb5aa008140f238a4c8305008148b6ab3eb0b5f007d08762dd643608007d39da989778b7c007d55c6bf0d35948007336bb6a6457a660075ab3d7f9532b84007719ba1aaf81183008ba892b49180b530085bf4a51e115da30089b6953ec6e16bf0083b8bf41eda8b5a00877dc7121b1ee9300814ddb7b32e4c3f008504f1970e4db50007d675302dc94741007f9174965e87eb8007744ec65e6b83e900751af81663b8f21006b1460043f01530⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,120213,0x7d35a1c3bfe133d007d410e4c7f697fa00000000000000000007916a56e08e825300794c7903d9293fc00000000000000000006fb1f443a63c75d007308090ec73b89c00879e729e2306c990081b416d96b2ae150085abcf760d60e90007fae19c2ebd3902008376e1cbb9f8fad007d48ee7e73e359e0081086a15790952c00796fe17be0db6e9007bcdb4d8e1407fe00737ddf8212aeb5a007157142c8f3e3950067472a2027f5701⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,119617,0x793d62032c92d33000000000000000000000000000000000000753a2f98a8ed1610000000000000000000000000000000000006d0db0f642520060083927f383ac1af7007da7c2f8a5df4e60081a1e7437b8cf7e007ba534c52aa33c9007f7284c2c7b10720079468face7ef76b007d0b1b7d55fa83b00756ecccbfc7dcd80077e6f12cf357400006f4f44122ae31bc006bd92320e46e7e2005d0074cf702b67e⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,119143,0x7f863515ea5352d00799b012ffbd0866007d96479a6c0a6610077998ff480a7cbc007b6808d1126216b00753b9837fabca850077fed33462ca86100714a9030c91affa0073aeb1be09b3ff50069416cdaaac0e5b0061b80cd416e925c005375d72e978ab8d⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,119989,0x71016bd56665e0f007110034e7eee99a0071184657f455598006b760238d078a42006be6a2d691a7de3006d0f0ad67e279d6005f90aec0b1598080063e68dcd46921d700654ce0a37a6d953007b77c219d5f5d5200758a9109c734b2200798278f3cf1a6510073829930528178e00774c28d76ed534b00711de77ca1a4ca30073b84bb95888f9b006d208ea52739a17006f2c5d16ef452d1006581d948310d6c10057952c589efc8b600000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,121506,0x6bd3ce26108f93c006bec51d633e0ea00000000000000000000674facf59e0e2f40067ba95976e9a81c00000000000000000005b2dcfa707963b3005ff5b81d2ba2e3e00775c8ba83d4815800716c00463000f69007561b31aa890ddf006f5f676fa7ddc1f00732b6c4851dc6a8006bfc8f74c89059f006f8c99fc967b2a70067fc74ffecb0005006b2b011ef5b339a00618df288fa8da6a0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122449,0x67b14d6d75a0f720000000000000000000000000000000000006358d6881b943c0000000000000000000000000000000000000573737dd5723e6300733b4afa98eae26006d4829f1c02d16300713da37c1df4752006b3a8400d2ba917006f0b4422af27d5d0067c35cd77a6e41a006b62f34e2d386e50063b80326331bf7e0067194e766c92109005d2be59a917ebd20000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,123116,0x6f19127fc1355e2006923d9b490d97bf006d1953ac7a04b9a0067158f52a75dbc50069d3fd391e5d0060063867b751caa59900672e2e1cf2d387b005f53c8d33d333580061ba73667be35310053740de294866420000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling10 : ℕ := 936153844814406962704145103062463330368245556330433347584
theorem bound10 : Shared factors (atLoad row 10) ceiling10 :=
  h0.shared (n := 10) (by decide) ceiling10 (by decide +kernel)

def ceiling11 : ℕ := 1130256059189606633656776841819370073500555081074555001358
theorem bound11 : Shared factors (atLoad row 11) ceiling11 :=
  h0.shared (n := 11) (by decide) ceiling11 (by decide +kernel)

def ceiling12 : ℕ := 1344361911890508923197072236498101652494504982959385521009
theorem bound12 : Shared factors (atLoad row 12) ceiling12 :=
  h0.shared (n := 12) (by decide) ceiling12 (by decide +kernel)

def ceiling13 : ℕ := 1578910452575042603144105666532766432016073137813003345943
theorem bound13 : Shared factors (atLoad row 13) ceiling13 :=
  h0.shared (n := 13) (by decide) ceiling13 (by decide +kernel)

def ceiling14 : ℕ := 1834342288840171710157905064558780204538974694446054336580
theorem bound14 : Shared factors (atLoad row 14) ceiling14 :=
  h0.shared (n := 14) (by decide) ceiling14 (by decide +kernel)

def ceiling15 : ℕ := 2111099526207872672089098867550088673010959491899862977377
theorem bound15 : Shared factors (atLoad row 15) ceiling15 :=
  h0.shared (n := 15) (by decide) ceiling15 (by decide +kernel)

def ceiling16 : ℕ := 2409625712949357286592486309247215212291769361580983955129
theorem bound16 : Shared factors (atLoad row 16) ceiling16 :=
  h0.shared (n := 16) (by decide) ceiling16 (by decide +kernel)

def ceiling17 : ℕ := 2730365789675682240959431035452394535154262572895968148711
theorem bound17 : Shared factors (atLoad row 17) ceiling17 :=
  h0.shared (n := 17) (by decide) ceiling17 (by decide +kernel)

def ceiling18 : ℕ := 3073766043623162962427006964964576506093541036547438614670
theorem bound18 : Shared factors (atLoad row 18) ceiling18 :=
  h0.shared (n := 18) (by decide) ceiling18 (by decide +kernel)

def ceiling19 : ℕ := 3440274067562341799536292386023033784816920165699797154108
theorem bound19 : Shared factors (atLoad row 19) ceiling19 :=
  h0.shared (n := 19) (by decide) ceiling19 (by decide +kernel)

def ceiling20 : ℕ := 3830338723259645184014001390852871244392631224586720199105
theorem bound20 : Shared factors (atLoad row 20) ceiling20 :=
  h0.shared (n := 20) (by decide) ceiling20 (by decide +kernel)

def ceiling21 : ℕ := 4244410109421298929457739067835597516883193929983756518846
theorem bound21 : Shared factors (atLoad row 21) ceiling21 :=
  h0.shared (n := 21) (by decide) ceiling21 (by decide +kernel)

def ceiling22 : ℕ := 4682939534049552699138739189222763541099553649383750636430
theorem bound22 : Shared factors (atLoad row 22) ceiling22 :=
  h0.shared (n := 22) (by decide) ceiling22 (by decide +kernel)

def ceiling23 : ℕ := 5146379491141791520164027454956564147070017956053885444055
theorem bound23 : Shared factors (atLoad row 23) ceiling23 :=
  h0.shared (n := 23) (by decide) ceiling23 (by decide +kernel)

def ceiling24 : ℕ := 5635183641663681720481908337601487461631090993623494842461
theorem bound24 : Shared factors (atLoad row 24) ceiling24 :=
  h0.shared (n := 24) (by decide) ceiling24 (by decide +kernel)

def ceiling25 : ℕ := 6149806798728108587419669536838482541712627224789831222035
theorem bound25 : Shared factors (atLoad row 25) ceiling25 :=
  h0.shared (n := 25) (by decide) ceiling25 (by decide +kernel)

def ceiling26 : ℕ := 6690704916912311241034235219293430510234109458686947290374
theorem bound26 : Shared factors (atLoad row 26) ceiling26 :=
  h0.shared (n := 26) (by decide) ceiling26 (by decide +kernel)

def ceiling27 : ℕ := 7258335085646304610344087992463678943093737597504733193627
theorem bound27 : Shared factors (atLoad row 27) ceiling27 :=
  h0.shared (n := 27) (by decide) ceiling27 (by decide +kernel)

def ceiling28 : ℕ := 7853155526606396999362655775411025485242480627392881340174
theorem bound28 : Shared factors (atLoad row 28) ceiling28 :=
  h0.shared (n := 28) (by decide) ceiling28 (by decide +kernel)

#print axioms bound10
end Fast.ShareR33K2N28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
