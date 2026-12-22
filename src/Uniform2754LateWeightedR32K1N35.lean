import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K1N35

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,35,32⟩
def factors := Factors.ofNum 5030 8874 5639

private def p32 : Recipe := ⟨0,65537,0xd15c609782a12f900d116b3ac6880f2d00d35c609782a12f900d316b3ac6880f2d00d55c609782a12f900d516b3ac6880f2d00d75c609782a12f900d716b3ac6880f2d00d95c609782a12f900d916b3ac6880f2d00db5c609782a12f900d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨354,65538,0xd79968a2729f49400d79aa43942bbdd400d79b737e5b1614900d7cfbff26d9c93900d7d99a32b5f6f6e00d7df3757a4bfff000d72746a76bdd6f000d776c128cc898b800d7a1e43f865579b00db0ae390f5b6dd200d7019fc16de263f00db57f56bc80de0400d74ae230075e3ab00dbb1beaaa15afaa00d79c00b486484f900dd06f9640f4ad3b00d7e2c74d75ac1f600dd20c0871882c8b00d7bc4ab5db6ea6f00dba4242eb98be8800cfed1f4617340b000d799fde4b2fd5ce00d79b397b8319f0e00d79c08c09b7428300d7d079b324f319e00d7da53f36d4d7d400d7dff1185c1685600d7281db1669c5cd00d7779832c74879500d7a2bb49811467700d93be698f58764e00d701f6c43e81e3a00d9976e3c88cd48900d74b557ebae8f1300db011dfc354b13d00d79c95f6c6a663300db37f7ebc3ae30a00d7e3810e2d02a5b00db54971c2d3230100d7bd21bfd62d94b00d9caf4501df687a00cffa678d6a7c563⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨491,65538,0xd79832b6250e55400d79aaebba025e4d0000000000000000000d73cfb6a0d1141c00d747eb817b5c4a30000000000000000000d337fa5920aa44000d3dd9e8af94307500dbd874a82af4db900d7ac262d261bd5c00dbe76222753923a00d7b55181a1ce01200dbdc8b728beebf900d79c615f117acda00dba6ef411ac0ce200d74ef373e3d077400db20d94a2bc285400d52a779bc1da7ca00d5177bb0680636000cbf5fc582610bf10000000000000000000d799620a9a1d75500d79bdeecfc32cd10000000000000000000d73dd3c5cd3044c00d748c796503896a0000000000000000000d337944433530f700d3dd7ab26039e9500db1b627b3e23acb00d7ad5acb41bfa6800db24ede8853d6dc00d7b69388c0bb31300db1f09d738beb6300d79d9226ed577e100d9ff168d6d82eb600d74fd1e5832e09f00d95cd576690594100d52a79f42a6996700d34154d07ae53ae00cb88e3b8dfd9b45⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨288,71741,0xd5d3bd525d795ab000000000000000000000000000000000000d5162859145c36b000000000000000000000000000000000000cfc6695bf2177c300db9a2c4a95184bf00d7629231cdd5e7d00db6b48ff7b1e7c000d734418faa8db4f00db27a2a369beb7300d5d772d4a33bb7100d9a299cff40719200d52225a0a49bdcd00d7a6a2855f4baf800d15e0e45c6ddc2200d12481c56be62bb00c7668b1d4443d2f000000000000000000000000000000000000d5d488eabc55da9000000000000000000000000000000000000d515610555b0233000000000000000000000000000000000000cfb1f58efdb21b800d9f0b0f85fd723b00d763d8e0b202e5a00d9b97b4cdaf790e00d7353399c9aafe400d968763bab841cf00d5d840fc95fd0db00d9007226d127d2600d5216523e8aabbe00d703933a95cca4500d153f01dde8a27800cf5736d46ef7fb300c73a24bd66775b5⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨397,79169,0xd9185b8063e1dab00d57fbb1a697669b00d7c14d691fd0a5600d529cbf9f89c35800d743967dbc662ff00d3878961dce332900d58c09f5f2d534100d18aa7d2fd6efc600d34555117af0ef800cd38a850c3f63df00cb21903506cf95f00c30465bd9d1a708⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨472,84974,0xcffb6fe2c501cab00d104a56002daa9100d109321d52d146300cd6b340e5e0d15000cda302957bca45500cdc2ceda40cdd1b44c55a7818afd290100c903708381f669800c964398f653633f00d78a7f0f8c329e600d33ff13dfd0cafe00d722d89955dac8900d1c91b993daab0800d57980b48e95eae00d10c4ba4cde0c1400d392ce1a741555b00cdd6fc60085eee900d10d6c2d4dc365600c99f75519aafad400c77800ad0d3b06300bf19be60e3fb29700cffbef8cc3b8d5f00d104e53502362ea00d10971f2522ccbe00cd6bb837ca8330c00cda386bee84061300cdc35303ad43ed844c55e58989fa258c00c9040e7d21d844600c964d78905180ed00d5e357e0e6a11d900d34033fbf0e25ee00d5665561da8761700d1c97de7088324c00d3d34eac3e31cd200d10c8b79cd3c46f00d1f717004f9c9e600cdd7808974d50a700cf56a63308cbe2b00c9a0134b3a9188100c5d50052b7e9c7300bf1b5a259ccb333⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨576,89140,0xcd41f9ca0e907f700cd4a7c57b88df330000000000000000000c9c9297825a04a500cb05c0f4d38428c0000000000000000000c30169dbdb6b2bd00c53dcc917d8fddd00d519a93d66184fa00cfc04293f82e42800d38b88ee195be7200cf30401928f086c00d1e6eb34524da3e00cd506646dc4229900cff2c5419583c2d00cb1bd39b2fc460600cd53c955e28120f00c5dbe80a352ab0600c3b0e5f5d2b2f3000bb3d5ab286a5b630000000000000000000cd4289fc0de51d000cd4b0e039a47e8e0000000000000000000c9c9f9574966eb500cb062e309df44710000000000000000000c301f8f16a501ce00c53e0bd13515ac700d35a42c47cc680100cfc103209120bb100d1e918377811c8000cf30c3b028dda8f00d12e51415ea7dec00cd50f8f43134c0700cf37ef0dd16b4b500cb1c44339625c4900cbadbd031e1997f00c5dc4511888a38b00c31213ae4e02ffd00bb3b14fd96148fe⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨613,91464,0xc98f58d53a4adf8000000000000000000000000000000000000c7251ea33c93557000000000000000000000000000000000000bf9c0eceda58bfc00d16d37d1a5912b900cd1f98fbd35befe00cff3f87b8a3637200cb7c4d479e7863900cf2b76a0117e4f400c997ccdb21382a400cd2a85fcfc9934a00c748908e23515d100c9871dc44842fdd00c1bba3c82bbbd2a00bfe2885dbcfe57200b728191890cc52e000000000000000000000000000000000000c990317591b47ac000000000000000000000000000000000000c72593c651c7f8b000000000000000000000000000000000000bf9af31743065dc00cfc1ccda011114f00cd2049144b11be200cf35b250a39237300cb7d2d51f6a0e8500cd74781f46565a100c998a857287c0ac00cb75ddaae54eefe00c7490ec8885eabb00c7eefa8fc48a22900c1bb1a0d794abad00bf33431554c441b00b7234d8b0543c28⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨667,93055,0xcd1478faf38721800c95f9eaea946d2200cb759081ffc61b100c7c6eae5ebb14a400c9b516a58af886800c5d5d729101232f00c7a2c93f0407cb900c359b1c226dc71b00c3f2df4abfa03d300bd3ba911e15d6b500bb26f0f0f1b1d5600b19bf4b577cbba8⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨474,95016,0xc1d2fde7439723300c1e39e1bd45947c00c1ee89766f384f300bf02640d7ed0d5100bf33462f8b6773200bf4f20916719b1044b598b126d959cf400b910eaf74789a2800b972a1fc588753d00cb066e5f1e8fd9800c596d96e05afb8800c95769086ff91e200c3feae0292c933400c77fccbc33804fa00c1f5f9eb259780000c5548e0177dd16600bf60cd40bc8650800c15706197edc6d700b9ae6f62d2b4f7400b78abc0298f917100af13c7b3d4c43db00c1dad5f16a68b5400c1eb7625fb2ad9f00c1f661809609e1600bf08f54a3498e9500bf39d76c412f87600bf55b1ce1ce1c5444b5d8ffcf078e77900b91b29f886a0f7800b97ce0fd979ea8d00cd37dc79191981d00c59c52c56a7c03b00cb9817d8fed052500c502e138eea6e1d00c9c817144653a2900c1fdd1f54c6912300c794b320cea8c3100bf675e7d724e64c00c397a2479c3982200b9b8ae6411cc4c400b9d5159c363941d00af27cdbb266da1c⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨766,96704,0xbdf2290c7f1e5b000bf01a6a9bf8dc220000000000000000000bb1d79dc52a10e900bb52ccd952625880000000000000000000b32e12fe111d4f400b556f7f5f1cb00500c71fd8c515f76f800c1baf789712dd4a00c5723484247cb7f00c11113bdc3e30c700c39732f4dc03e8500bf07a127b96650900c16ac82e4d0813100bb766de6dabcee700bd954dc744fa37800b5f8aa5f8c4769100b3d26f21a83a38800ab480411688ffc90000000000000000000bf02210c9a24b6700bf0aca67e166f870000000000000000000bb2ce052eaa14a700bb62ba1906b267b0000000000000000000b38d6cd9588f11800b5772fa5db137ab00c95610617532a2a00c1c7b18b7e1961700c7b7ef58683c15b00c1196383236cb2600c5e3e595ead4c4b00bf10d4b7501622400c3af1d12c59a70600bb86b0ae43c1d6700bfe1a505a58038b00b70d684299e127c00b71525002390f8000ab923f1f27a2042⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨881,97323,0xbb10d6139b86a24000000000000000000000000000000000000b758d853023cde9000000000000000000000000000000000000afde0fb48aa76b800c33355f62525e4500bdd7ad8c7d6824b00c1896a966dda34e00bd21bb2bf01bfc600bfb09767a7c2b9c00bb182a4905ab19000bd857cc23053d4f00b78da6f25284bf800b9c332ae4d883f200b1e40dea3b3741b00b1066ac68c6b9aa00a73bf2d2b58d21b000000000000000000000000000000000000bb213cc08ffbf1d000000000000000000000000000000000000b7761f95e8b568c000000000000000000000000000000000000b13b8a28534a6dd00c56d394f19f51f400bdedfbb556354fc00c3d384a1f35b26a00bd307d9830096be00c30109361af1f7a00bb28beae36c186f00bfced959e3de1f600b7ac178b0d0f74f00bd0c1771091960800b3140e0c37c42cd00b337d833222e7f400a7a1779f17c8abb⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1070,97462,0xc183c9307f1231800bb0bf7a1028ae4700bfef99b2c929e4200b94aa0cdda391d200bf0f7dbfb29e20b00b741acf7689a86b00bbe220d970ed3f700b3bfcbcaaaabcda00b9095e665ba2ebf00ade963519b764ec00af2a94ff5457a9f00a3744a61256ab9d⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨634,114158,0xb50dc20814bf89f00b5184c4baf8a7aa00b51f387035a7b3300b1039d9f59d3d7600b1335c89b78aaae00b14e90fd0b0faf544a79912e99dc2a2c00ab02e53939a796900ab5fea1c0dee04300bf1cea40b77946a00b9590b65a6afb7e00bd36a861a3b5ebb00b767f3f7a6aca2500bb1fea6c4abc07500b523efc9895719a00b7ae07d3d3e886100b15fd4610613cb600b385dba1d3fa68d00ab98d7cb45f54e000a9b19763899b45f009fc2e7916424a5d⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨306,112359,0xb11ad7a5225d3bd00b12519f6e6a70440000000000000000000ad23a25cb3d3ec200ad584c39b839bb50000000000000000000a51a69a15c28d6200a73cf57375116ee00bb19d5f52d3d88400b55286ac0792b5000b9386ccdefa6e5400b367b4e6210a0a400b728ba25a1007bb00b12c4472746110100b3cf982cc8228d600ad7b7748f61d07f00afd58087ab0218600a7d6b6d350ab2cc00a5dc171faf472da009bf8a8e33045f5e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨331,111080,0xad372a161c589af000000000000000000000000000000000000a961d354d39718d000000000000000000000000000000000000a1ad29377d0bf8400b721aa5932934fc00b15b188f1e52d6b00b5455e7b53edab600af7684ade7586f300b33b0521d45aa7500ad3fb225af5559d00aff807db0e3a41b00a99678bb87c26f800ad06326a8f5ea8200a3b77f200b2d35b00a30603f9d08c4100097d616dd0a49917⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨363,110531,0xb3345acdf2dd62900ad6f5a45efdd45800b15bc5a787afff800ab8ddd1e71db7d300af5101b637c221500a9527b75e6bc0f900ad096642a539ada00a5965732b9afb0f00a9024169579f867009f4296d3c7fc1a9009df1413a3cc06b800936ad9f6f158849⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨331,111403,0xa54057e7e7f2f0c00a54c5228d3e0f0200a5542ffcb58e71b00a12dde6ac99e60600a16753f19d3606400a188113b3e63ed04497973c76d342044009b142b829201540009b78079be78f49d00af4be06629f51be00a986a7e63eb2fe900ad71ef156c6056d00a7a0c8b098f545900ab5e5806df2337100a5598bfe93e422b00a907919df0df64200a19cd7b22d321e600a3c899f9a17e971009bb5250ce230eae0099bf0b69a2b74c4008fd02fbc4de8ef8⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨282,112467,0xa14fd32845133b300a15bcd53521e4af00000000000000000009d4b578faa4ba88009d89df5e61faae10000000000000000000952e8bc5e721128009755f5ef906ecd200ab5da2b7829487a00a596ab37334d3b400a982829e5693e0100a3ae9dfe9ef168800a76cce64237931100a16429a310e45d800a5177edc47a6370009db3a86ebc964c100a10dc08993890860097fab0cdb5b8bd00097095df308c98b9008d0deaf4d1aca9f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨304,112733,0x9d6d4282105c691000000000000000000000000000000000000998dec833c61c4a00000000000000000000000000000000000091d44a1fa3292fe00a76ff3bbbe5685b00a1a8aae835ca8ba00a59693b1ad328e6009fc2397fe1a814d00a381b062575159b009d774efcbb27fbb00a12bd20dd88ec430099cbac8c83793bf009d2ba2c8691c1740093ddcf3f6e8a043009328c3779e5c49000890034e05607758⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨331,112878,0xa387b6d25e7a292009dc093e899f2f6f00a1b0271f6f46eda009bdac71e38063ba009f987f24bcb783d009989140380c5e9d009d38a5b4a0f49e30095c8485e2f439550099275be9df4a68e008f6364465ee6540008f1d229b20ead3d008391a0c4693f61d⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨292,113923,0x957190a43f6748600957f79786649ab30095889c1eea711300091549b101a2902d009195207df533e920091b9e3e5d5d134b4487cee8909c85bfa008b33eb70215ff64008ba1ef06be76aa9009fa23d439f7b5a00099d957fd7afa90c009dc7b462a66c4c40097ed599f2f43534009ba544957fee3ef00958ed56d7adeb120099352de4bd34a6c0091d13809d5c7e03009506685ed3db69c008be5436075e18bd008b0488af7fe220f0081087491b0d1b1a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨245,114877,0x91833da49807f1b00919117e0873025000000000000000000008d77c8de8691c13008dbe21b4ae30a460000000000000000000855caafd710ef8f0087814d1303dd26d009bb50e26c06e9e90095e973b815ae7d40099d909bd220a48f0093fb58ff3d534ff0097b50e71d4c751500919ac389804f8cb0095481e2fbaa7d67008ded22ced976f1500913782d6ac1e8b300891bbc89485c4330087399b313747e04007d36aa83035d9a5⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨269,114938,0x8da62a6a22cccfe00000000000000000000000000000000000089c5bb56128e3af000000000000000000000000000000000000830f5755866e62a0097c9add02294cfa0091fd6e814c1fa1a0095f0266f0ac7caa009108f46fcbb7b780093cdf55f53ff33e008db1c4f851d0ade009160fca0625220b008b05ad679eb5bfb008d5c1e88437913b00850f1df1531d4d5008360d756ff9bbb200792a1a43fd1b4d4⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114892,0x93e658f71cd1c11008f0cfabdc6b25ca009307ab8fc16fc09008d17dcb368209c5008fea51fd77dbd5c0089c83320fae2fa0008d71d6308ff008f008705cf4f62644b700895a2b78284b84d007f9d19e844700b3007f483e12c7490210073c33a2c9c131a0⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115526,0x85b4ed2edc76d730085c4619b8a1c8680085ceb1ed28a958c00819a45db99d5cb10081e1b03de83850e00830507d35e2e47000792c3058135e044007b841b5130f8db6007bfb5ae272daf4f0091018be768fab27008b1c3aaad88a425008f14dca6910655b0089245bd7041a0d0008bfa729d11402bc0085d5866da011ded008970fbb4f88d31f008311b77a11ef99700853bdaa7ea2f298007d237e6d4c52c22007b27de728ee87d000713d2e994d1eea0⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115841,0x81c24e727ee284c0081d20fd3d1bc33900000000000000000007db677262c8a026007f0335b35072df10000000000000000000753f397180ab1570077b3faaa9cc541a008d05915fe6e489f00871fdea7a9e5c68008b18822e2f880c5008527c2a94e843e60089016998b8fb4c90081dce863d6406aa0085807888da17a27007f1d79e769ffd7900816bf4b04a4583b0079426ce919cb2100075c0b44f40de73800674229c240ee69c⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115550,0x7dd4e2b376f2ccd00000000000000000000000000000000000079ea7c46ddd6a83000000000000000000000000000000000000714ccb811b9e7970089054c43a6cab7c00831f855e98a85cc0087192f68683a6c6008128d53b5a72aa2008503d0e272d046d007de1e37d2fa59ee00818874291f42423007b1ce86e989136f007d7688f9939dfd10075023ed4c5c6cfc006d0cc6b7175a167005f1dfcd8178eda9⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115521,0x8505e961cf6ea09007f20371f4daadad008319634d431f9c5007d28a488e535628008101d0bd5db2dda0079d99f950517920007d793a54aabbee00075fdcb36aafec3b0079404fd8c9153f9006d841559b4d743c0063293da24cd0b2e00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116974,0x7580608f44717ac007596468242b58da0075a2ac9d8e092da00710f0d4906b8264007165e6144e6d773007190a7b360813a60063df88348df2b3b00692532a527dcc090069916148c150d6000810198c33d287e1007b19f2e265075cf007f0f959110a860c00791b19cf9d1204d007bdd6f2acf274190075ab1f632688dff00793fc490f06277b0071abaa9df17000a00739b62c633c204e0069d1562d5e0a10a0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119258,0x7153c4f43b01fc60071661d092d0bb7600000000000000000006bc7aaa6d5ddca8006d34d1eed40be0f00000000000000000005f693430ed5499400652e5621445e4e8007bdf7df03e6bed50077043816a0494870079eec8807a9246d0073fe02f29ceb58b0077a720920d6037b00717243ed4e2843c0075164b0051f888e006d66b2b5a4607da006f886bdb94135860065dfd7313b00b6b0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120976,0x6d2ee534a1b237600000000000000000000000000000000000067bf38018d29df30000000000000000000000000000000000005b74764f53c12780077ab6326f084e600071ccfd712899a800075b2a1b90dd298c006fbcc306e7e348b00736dd0049a69968006d3c3a0e1ec8159006fdd8688341fb510069264f40d508e92006b64e399f9338120061696fafff5c2710000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,122225,0x737218d8302711d006d8d64424d03eeb007174124cc68d548006b7a67060c8804a006f33d885867c3b900690604202b3c284006b8595ce2b716fa0063ae52f8f974d57006712851ab3f85030057bd451b405d8460000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 330385087309969650490933627438400457486002939514173558139210

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K1N35
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
