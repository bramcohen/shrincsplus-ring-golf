import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N63

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,63,30⟩
def factors := Factors.ofNum 4272 5185 4438

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d345afa23d4f15e00d345afa23d4f15e0000000000000000000d545afa23d4f15e00d545afa23d4f15e0000000000000000000d745afa23d4f15e00d745afa23d4f15e00cf971b8acca2db600cf45afa23d4f15e00d1971b8acca2db600d145afa23d4f15e00d3971b8acca2db600d345afa23d4f15e00d5971b8acca2db600d545afa23d4f15e00d7971b8acca2db600d745afa23d4f15e00d9971b8acca2db600d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨51,65538,0xd5d26cd4dfdde94000000000000000000000000000000000000d72fdffb3359bec000000000000000000000000000000000000d762a60ea0d7b5f00d90f4017c2569c900d507984954deb7f00d96a0e4ffbe0b0400d55ffaf52f1ab9a00d9e2bee688f357000d5d2ee8abd140c700db40fa68163198d00d73182d2c8f792e00dba2ec87f27517000d76ec60fccf146200dbbf1367b196a1500d1ee5d9982a1690000000000000000000000000000000000000d722acc44702360000000000000000000000000000000000000d77a82647634595000000000000000000000000000000000000d7b8987279115db00d5769da9ad8ecf500d548bccc7c05d6b00d5f3fb1cf84a39100d5b6dcaa644f20f00d74d2e47564ac1d00d722fedd6aad61e00d7ba78a44a67d7d00d77c94977d0973a00d91ed61e4e7969500d7c7f1b5f4f479c00d91e7cf815e123200d30baf907083be8⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨147,65538,0xd79fa3fde8e454700d7570566e445c4100d7c45224d2900d100d7725b72814996400d7d956a0262caec00d778891b990332400d7cc056b019f5bd00d754d2358331dac00d7693d83889d71600d5786e88285340f00d372dc0aec9dbdc00cf86a12c07bfcf6⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,68980,0xd5efe1f7f104c7d00d5f68b745e9574200d5faeb91ab7ae0b00d52da73e9325cf400d545c01af61f75700d5537b09c04598500cf720b08b7c37ab00d18fb7fc85203ec00d3021f76e09d98700db87550fd7ad92a00d756894598a7e7700db69ee2c2400ab500d7380736722965100db376d4b5d60d3000d5fde6b20c35ed200d9dc13817565b0100d55c317d06f4a5b00d914c49a2e5c3d800d325c7db5a9b97f00d3781f48d0b02b300c987f366cd4fbda00d5ecb945a7ce56b00d5f362c2155f03000d5f7c2df62446f800d52b41cd6c45a1900d5435aa9cf3f47b00d551159899656a900cf66deffe918e1100d18a21f81dcaf1d00d1fea8e959e5e3c00d91425d21628bd800d7548d57073799100d90027aee19cff800d73631588fa4b0e00d7ba083b953d5ff00d5fabdffc2ff7c000d75326db71596b400d559cc0be01477d00d58ab89fb86074c00d322fcd926f0f1800cfefb5e587fd1a700c96ff2da9ab7877⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨620,76157,0xd3ed59265bdb85b00d3f45a4512f5db10000000000000000000d304fa774e7ab1f00d3191b867456e120000000000000000000cd0d1da67fa17d000cf07ef7e76fb0ed00db009aaa50f69fe00d5b1c4b5a7b432900d9ab9f7076185f200d5622138445893e00d9464a66be153c800d3f92e31102c76200d7b38373512eace00d326528303e2a1400d5a786dc5e08d7d00cf6f5924b93f75000cf06c2bfa2a2e6000c5d36533af2cddc0000000000000000000d3e624ebe42d6b900d3ed1cb0df6ece30000000000000000000d1ffc7547c18fb200d313ec225ba945b0000000000000000000cbf06327b4b0ef700cdf93a7210c74fd00d76c9861c1c7c7800d5ac6f8a939647700d730f2f5d96b55e00d55d8fb60ef5f7900d5d2b73a8727dc800d3f1ea3e06f07f300d538d1e70448a8a00d3211384512affb00d3310dcea1ceec300cf6380163211b4200cb6d2dbe07733a700c57915a7e7e9663⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨490,81353,0xd19bfe135b057d5000000000000000000000000000000000000cf8ca62a96972be000000000000000000000000000000000000c9c3909b850398300d9020cab1a755b500d3a9b935e90342900d791295d523dd6400d342d2d8b18693d00d7194704aea065800d1a145200a8f23200d551e38ee05390600cfa860aabb7986000d3193aee2bf1aa100cb8d1f1de7c469100cb3ea50bad8bbaa00c1d483bc53fefc0000000000000000000000000000000000000d190e739ff0ccf1000000000000000000000000000000000000cf7de70ae72b440000000000000000000000000000000000000c98efd81c417a5c00d5704eeb8539a7400d3a0c9d7f3877ac00d51f90ac32fe58000d33b743335f8a5500d3949c0824a333800d1961de41f8785800d1e8b357d57365100cf994d9c6bbf70600cf98e08836a372300cb6fe43f3206dd900c7bf47676f16e8300c17645c292293d5⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨429,85575,0xd337593c7bfdda400d154207380f79c600d1cd045e5c16e3100cfe49968c6006a300d12eba11bd1c4df00cf1da891e32c0fb00cf4da11157602c700cbf62dbcbf934bd00cbe2311b12b5b0a00c73dacbeceec26c00c3fcd47a65b72f300bd3b29eed6ffab9⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨295,89388,0xcb516cb632d959000cb5b88718a957df00cb622bfde3c4d7800c7b893504cf083b00c7ff962d389ffae00c914061f542c0da7cbffc963374be6b700c32b79801616cc200c38dd026b07676900d332a8a601b9add00cde762f87f1ed4c00d1acc692ef439d200cd48e60a80a3dfb00d1050894904a5b600cb66b1e1f13b6b700cf024b70b21524b00c920dc8d3ac2e7900cb37e384461677400c3c9ff3f371117200c315624df11f7ac00b9ce16e864fbeae00cb524193ac4e0b100cb5c5d4f040a30000cb6300db5d3989900c7ba20cbff6b45b00c90091d4758d5e700c914ccdd2d696eb7cc10306c0b25dc5000c32d085dae4d5fe00c38f5f0448ad0a500d18a58cc0bc01f200cde867672376da700d1155e26ac9e50900cd4998428d82e4400cf5374ee063b67300cb6786bf6ab01d800cd535051dc75fdb00c921a34b140048800c9a32ea7aa9c43200c3cb8e1ccf47aaf00c170f1f051f8db900b9d2b27c4e93ea7⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨406,92199,0xc79c5d19502f1a600c7a805d64fc35020000000000000000000c5170abb9e4269c00c540632c5c168ef0000000000000000000bdb121e01654e6a00bf9f201cd39d75f00cf8f1678791ed3000cb392edb2ece10b00cf0e989cbe8ef2500c9997fecab9769700cd3faab163299f300c7b022a833bf57900cb3918044b1e0b900c55beccb5be4b8600c798c312788c50400c123441bdecec3900bf85642194fb7bf00b7363518fb90b9b0000000000000000000c79e1e0faffb33500c7a9cbb8d7e5c4a0000000000000000000c5183b442d162f300c541a3a3d1b3f570000000000000000000bdae097f3709e2000bfa0196b0068a2c00cf012a1a31d2c7600cb3a7ef1f0bf07200cd5ee337affb63900c99b33d6f648f7a00cba05cd783d531600c7b1ebe54554cc600c99b00678ea099700c55d375f249d98c00c70fb36e586115d00c123e65b3ead66200bf04dbcea21386600b72437662b6628f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨464,93392,0xc3ff91636dd82ce000000000000000000000000000000000000c176d2b40556a9f000000000000000000000000000000000000bb73b3a063ba04500cbecde374da72b200c780bc53ec29fab00cb4a880d6eadfe500c5f204e32bb688900c983b079da9597600c505591c22a749a00c77ca18a8e4600800c1a2b3e8479700000c3f93b2dbaff49400bd3e472f33b449400bbe3e26d3860bae00b3646b00bc78ce0000000000000000000000000000000000000c5064b307edefc4000000000000000000000000000000000000c1820fcf8cceb72000000000000000000000000000000000000bb86f8f17dd20c200cf173190cbd8e6200c789d81e188691400cd76787377cc8f500c5fdcad0fcca28b00cbb73a078d6c4a000c50be01e993a45200c9af3ae4017fbee00c1ae0bf25c94a9b00c71e3269d3a184800bd4930a5fe2180600bf121acf66a3ab600b35b7defe4890b3⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨967,93829,0xcb52db9d029f08800c3e6edbcef0b14f00c9c43f168e6f5a800c339fc8f8fcdd3a00c9074cdfdfebe6600c147c8d8d3d503500c5fca2c87177deb00bdfe14d19563a8a00c341fbdbf0e171000b956ae69529110100bb33e5c7407ba2f00afa39fecebf32a9⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨593,99502,0xbda123e9419140300bdae4cb4aa4567300bdb6f13bcfc070000bb00d934b6a5f8f00bb2814230dcf78400bb3e6e764646ac800b361ef6ef397a6800b566ec0b089b91f00b5d58f3fa3a941c00c711c7990303a9400c1778221434e31c00c558269935969de00bfc6ebc0004755600c37840100eacee800bdbcd49d34f6b2d00c1534266bd64ce000bb4c9da4f1a8d3d00bd8c91be0e99e3c00b70ca2a49e141b000b59a6381b96204700ad38f15e30ad8bc⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨319,100626,0xbb03059356b9c5100bb0a5ae2b12efcc0000000000000000000b752cea139254e500b781917c4d70c180000000000000000000b115268444b77ee00b1f616be81b218600c356a7c0904554600bdcd226666c617100c1aabf9dbbc566600bd1538a7018c7be00bfd19a29d70affc00bb0f7617ebf146600bdabdf33619d7bb00b7a0add20ec5ec700bb0f3e26bc91c8c00b35b4a0f9854f5000b312175771da89600a97c75b84875982⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨376,100785,0xb74be66f4e3eab6000000000000000000000000000000000000b3d4758b8e4602e000000000000000000000000000000000000add3f1e2e2766df00bfab5474daf17bf00bb1d25feae721a900bf0a307d9df017100b95783f3783d4d100bd23e35f33b2e5800b752e4e1d593a3300bb0ecfa1b1fdc3e00b503a23d80a98b800b759fa9a417412500af82fdd14171bbf00af4ddcb3b196ffc00a5aa25884592eab⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨456,101021,0xbd0e759d48fb98500b76557ccfe71c1b00bb4fe2bb057718900b5ace9d6d62ea2800b96df3f6f0a5ca500b3a2f147f018c2200b74d1801cc1d75700b132bcef213c7dd00b3926ae7941cb1000ab806c6b8d5a12a00ab7ad1ac00c062800a1a7f5a994fac7e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨316,102159,0xafd81789d52984d00afe6eaaaecd139100aff0a7333519b3600ad1a5a3d6c4568d00ad45ba2752b0b7d00ad5e71031acdc477ca56851d6b3edf6600a7784c270f6e53400a7ef4c6a02822fd00b9579169a2fc26600b3beeae3af8c70a00b7a4b9b8f51a77f00b307d4d9d6a11de00b5c0686fc6b39e000aff749587b0a0b800b389f1dcca53bc400ad6e1fcf46dbe9d00afbe1d4b1b49b0f00a91c1065d94bac400a7bb0c508219309009f36461fb9ac9d6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨289,103091,0xad24141adbee4dc00ad2c5d646bc1fcd0000000000000000000a972e2238ad0c4500a9a6742f81702f30000000000000000000a32a47f627dfb7200a5096555c44e83400b5a9129d9ee678400b1115779681b4df00b5025a77854dfc100af40b8fdef6a81400b312ef82f5235fb00ad322263ed6816d00afec10469b354fd00a9c8c4ac76d55ab00ad2e73aacac784a00a56fff2140e1b0600a52cf5d35d67b4d009b9164cd35f988f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨351,103212,0xa9750784f688f9a000000000000000000000000000000000000a70035e1347284b0000000000000000000000000000000000009ffb5fd8a827dbd00b307d5224537f9800ad50ca7c5aa995900b140e886264397200ab8c05ba43e640200af574c86e0a63cf00a97cec360f612d000ad366bb8a0dc04100a71c282fc0e136d00a9820e505216ce000a19cf83bb9ab2ed00a1737f313afbaa50097c91d758f8254d⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨422,103400,0xaf4ca1188c7d23100a9a4ba7b755712300ad939694ce3deb200a7ed4cd4c334dd100abad77855027e4c00a5d680abc53effa00a97dcdd9864932b00a35090c17f493ea00a5c37895e6dd94a009da3bfcd9607b8c009dac36091a8ebf80093d4b38f8fff77c⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨284,104443,0xa30a45edec8c64c00a3129907fd95e1800a31810ad8d2f553009f3a1c515ac5bd5009f69b3fbeeb516d009f84d2122a831197c9796caec952beb10099a12ee683e0de5009b118f4d772c7c400aba5b3e62596ba300a706ec57ab0115300a9f9431bf9f554f00a52fc018fbf661100a907972532ab09500a31bca3f74a285400a5c644c26537a7d009f9607453545fea00a1fc472d3d0b5f7009b39522279f370c009b0218ec170320a00915e901ccea7162⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨264,105214,0x9f4c36f92864049009f558c4bfce5ac500000000000000000009ba185dfa105f36009bda73fd1a660580000000000000000000955548247f8c4c200972a6fff0c8245100a905320e2add79900a3427de4fd24bef00a73742e13e3587a00a17312185503d1c00a5451fa325620e3009f5c0bd13ac42cc00a31e3ccfef250ab009d00295b57a393e009f5c2448596f0a700979b0f9a2fc6dac009762bf808cf0466008dcbbe88d17b18e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨325,105173,0x9bac6a4e143861100000000000000000000000000000000000099237c3c459319e0000000000000000000000000000000000009324e1e0cd9d41600a545d0a61e19894009f8fc7ca07fac9f00a38524aca050021009dcdca590117c4c00a1995c9a0c22aa3009bb55b59ff07b94009f6cd05d522b2670099428ac950c5de5009bc176e363555390093d53d54f817b9c0093bbed931f83100008b09933ecb920fa⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105240,0xa19d9f6d6a6d093009bf76cf2a628b61009fed5fdc8b95982009b22461bb042697009f02786fa25f3c300991100735d45885009bc5a4a3432081c00958318690c2eda300990a6861dc13d7b008fe79d9e6af196e0091029a883bed628008700625b585a58b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105885,0x953b95464a3fe63009544d4e6d8e7db600954b00efe592591009179d5c233844860091aea15839d6f8c0091cc79fc167f5530089dfb81d1d1ddec008d0466edfb88349008d4ac7f809c8f03009f048e529b920c700993c59cacf91c0b009d34251d5a287d9009768e7c504c4014009b3e4cd7a4ce3a000954f174936cd8980099107644c7b14310091df3bc16a5017a0095328e6792e5cbe008d776b317944bce008d209f44687094500837fdf7e4f6ef24⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106103,0x917d740bc97818f0091881783f67e1b200000000000000000008ddbc86b2706ca4008f0e498dc5e034a0000000000000000000872c0d668fe4d0300894215bf851e8fa009b3698dc53008e400957829dfd29401700996e8a78ed487f80093acc03f158499b00977bb92fa4e0a6400918f623c3a6c88b00954ba5700e86b8f008f237dcaf0c3d5600918e9241c731a680089c309067b9dc6a00890720a44891850007b84286773c9cfe⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105908,0x8dc39cbfae84f740000000000000000000000000000000000008b24ffeaa008a88000000000000000000000000000000000000834d0c1f87756bd009766297ea4eb2c10091b195fbccbbe0c0095a78d09c735d4e008fef924824823790093b7d607df6335a008dcd89d9d6b840900917fc9aee679b0b008b48079d2109e8a008dbe5117c528f99008589a7f03277aaf008120841ad314a7500750fafc8e5704e4⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106308,0x939add7fb1be65b008df0914593085900091e245dc7ddd0be008d18ee86f3ac0eb008feb9c91f2875dd0089fc26fc82ccfe3008d98e5cd8b666c70087457fe4286715400899bf191aa939b2007f87e06cce59aff0079062540e94873100000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108330,0x85ca1634f3096800085e194d9ccf03040085eee25c984f39800818070df63726750081ef57d26cea817008312f89bfd0f9bc0075e4381b09e5804007b28104b47fdd36007b954da14937405008fc61f49ce03c0b008b1043ded3c0c8b008f03ab40e7b83da00892a33f91807613008bf76d1f04057470085f7f2cec8c8ed700897c43b615cfc6f00832437bb757bc6400852ab0e9f208c8e007bd5e28eabca9910000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111099,0x81b6d63813ecfd90081cbb5ee1faa7c600000000000000000007d6743d0c873f04007dd1e32a47f091f0000000000000000000716cbc01c57af480077314aa55364b0d008bd1ba5a684e71a0087143f10444ddf3008b02fef5dea025d0085254c455b20a350087e4f77389941490081d98f9eb12dc1e0085655124a1cc082007f09cd6840430ee008130e140081b3300077e487dd5bc4d300000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113044,0x7da5e60a4f0c1a6000000000000000000000000000000000000797aa8589d5a5540000000000000000000000000000000000006d781a4be68b7cb0087c3b75ab9c00ac008309f1de3a17db60085edbe8c296362f0081153ffd090feb50083c5ee5df3df96e007db5ff40c1aedc300814b39c332630430079dadee428d06a9007d244256b0027d300736cf815b72d8c30000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114346,0x83a781fc84b0b41007df034afb341b630081c90c35975a11e007bfde52cb472d82007f9c4b1389228a6007987a18e132174e007d2229dcc94445f007579c7d87b9cf650077d0f2b9f9259690069c19f4669ddb4b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 504537099689753185666532021973880327783703539175124602810194584

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N63
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
