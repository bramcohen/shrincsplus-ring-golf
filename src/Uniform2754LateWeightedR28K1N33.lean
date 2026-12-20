import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N33

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,33,28⟩
def factors := Factors.ofNum 5314 9934 5998

private def p28 : Recipe := ⟨0,65537,0xd185fdb2c82e01900d137fe28a024ce100d385fdb2c82e01900d337fe28a024ce100d585fdb2c82e01900d537fe28a024ce100d785fdb2c82e01900d737fe28a024ce100d985fdb2c82e01900d937fe28a024ce100db85fdb2c82e01900d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨484,65538,0xd7c14adaf3fdc2000d7c2ac243c2949e00d7c3942b7b6cdff00d7f5dbac57ad6bb00d900719a8c6aecf00d903960263f17d000d728eb075313a1400d781e3ecf86a8ad00d7b22e1cbd454ff00db283cf8e0353c300d71dc5efb7f8b9a00db7c74289b988f900d76d9b185b3e78d00dbdcfd1c8edf38000d7c4323fca975fa00dd1e37b6435484200d9059474d08b94300dd33683e34d4e0400d7cfbbdf939eb6600dba3b8487a0402100cfe16f8a9dbdf1500d7c2d404b5c6bce00d7c4354dfdf244d00d7c51d553d35dae00d7f7c0426fea15b00d90163e5988941e00d904884d700fd2100d72b10177b397a700d78408fd209064000d7b4532ce56b29200d9889531420148400d71eac864bda14000d9f89d200ede05f00d76ecc2bd6044cd00db3ca7056117bb900d7c5bb698c605a800db7c5bd026e670300d90686bfdca9e9200db964cd79678f9e00d7d1e0efbbc48f800db00ab47cf64dbf00d100b63525f13ee⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨643,65538,0xd7b2831e0e6907400d7b53dc3007f0f30000000000000000000d74c4f70040419f00d758354dd406d180000000000000000000d33728266781cb000d3e639d4b23f83900dbfffb14237edba00d7cf34a6d0c8cfe00dd0676dd189fa6600d7d601b888645c400dbfd27db73762fa00d7b71b38faaf10700dbbf0b93bc2d04d00d75fdbf8a5ba47400db2c88af8c5decc00d532ba1a8335f9600d50f79ed706474500cbd91d7622759020000000000000000000d7b5d858e64e93400d7b89543b98e9dc0000000000000000000d74f36c387d2ba500d75b2657b6504080000000000000000000d33d36e0f7449ba00d3ecf1ae2cd585d00db57e4cc0b295c000d7d25f5e40add9000db615612064efed00d7d95d28af2488200db577f3d7fee45a00d7ba744621fcf1200db2e915dbeace9500d762d32c4abd9d700d9969adc27fafae00d53649c7ad441a400d35d9a1293c5d5a00cb8e10f3ad86e32⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨365,72053,0xd5e8725fb1f045d000000000000000000000000000000000000d51f089ab342a69000000000000000000000000000000000000cfbfc77ef4dbfd300dbb2ae2f4aa434c00d7772d4cf5fb19800db7f0dfa6fea59e00d74468221c251dd00db35bbc4430a56600d5ec6962f2ee46e00d9b2dde793b687a00d52bc1ecbba9f7a00d7b0e75940eea9d00d15ffb11a0e12f600d115fab37d201cb00c754c0126c1196a000000000000000000000000000000000000d5edeb7f59b6099000000000000000000000000000000000000d521f9222184bd1000000000000000000000000000000000000cfbb2c2b19b9c4e00db26b66515f2c7200d77b3dfe63237d000db04a72c0fc2e7500d747ff369c8e1ac00d9a6f05a06ff27200d5f1e9aed1f5e2f00d92a62dfa26129c00d52ec8d915ffca500d729dc45aa8c85900d15e9ef9c92a3d900cf6dc811cbcf0be00c73c6d054d57400⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨470,79396,0xd947bbe86d43ea600d594af748adca2c00d905815845cf78600d5390c9b9cbcf5300d77682196022e6f00d399c6ccbb0427400d5c68f6b01f291700d19a6e4c66ea1a500d36faddfe351ba900cd402245d1cfe2a00cb36a4f78ef9f8e00c305b82566cc295⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨520,85156,0xd107b7fd8a440a500d10ef809e5d8a5100d113bb09bfb2d6c00cd76eae05ffc59b00cdb0f4783908f7100cdd2061f9dcd70740c5639b85e2a5ace00c90992c2505ab0100c96cac48d47d6d400d79d13bdd83494000d34ec6139988fb500d72fd7f4713e8db00d1dd1721d3de0d300d58929f1f6e3ff000d116f988c2adc6400d3a1bb5c911fb9f00cde7021fb740db400d1153713994777000c9a952a52c82c2400c77df85f230f71d00bf1e141eee735e500d1086007282984b00d10fa01383be1f700d11463135d9851100cd7845ba145f22400cdb24f51ed6bbfb00cdd360f9523039040c56d98e094bd27000c90b2d61179655d00c96e46e79bb913100d71b531a74aa6e600d34f760b69fe64a00d5a323e70353ef500d1de1a3ca70984c00d5107978562bdf000d117a192609340900d3241e6ab26517a00cde85cf96ba3a3f00cf8af453a0c8fc600c9aaed43f3be68100c70b4eb947a21bb00bf2227373a97c99⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨611,89299,0xcd4ce5eb3604de500cd55c330b17d6a60000000000000000000c9d5da4207225aa00cb0d5007e50b7370000000000000000000c3074b04ca5991800c5450f549d31b3200d52513ec3f7c2be00cfd2278f33b949400d39ac455220091500cf3bb66d71d21a300d1f853b79d456cf00cd5bec5044544f100d10160aea495b9e00cb24324aa384c0000cd5cc47f9d235a000c5e6ef49a3468d300c3b83881110fd7e00bb432f2f80c00260000000000000000000cd4e9062614767200cd57718aa43a1db0000000000000000000c9d8d26880cc12300cb0eda027302fd30000000000000000000c30d62c5bf8fc5d00c54809314317fbd00d393627bf537e6d00cfd42c80709ff7400d31c58a3aa40e2400cf3d217fdf3c1de00d15e983d38fa33c00cd5d9d4ff3967e900cf6879fc553f11600cb25c517cee619f00cbee017a130517f00c5ea368e1e31c2100c33810d3ff3162900bb44663c3052356⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨650,91602,0xc99b3d3f0289032000000000000000000000000000000000000c72c90ad5087797000000000000000000000000000000000000bfa4e10a579b64800d17a05a78a1681c00cd2988d60461ffa00d102540b5e8a42200cb88bbb6294003d00cf34c9151f8643600c9a4015be5c3f2000cd32fa5fb450ea300c751344907b489300c990c20396f513100c1c57ad8862307700bfead5cab8d957500b72ccc02de784f0000000000000000000000000000000000000c99e534b46d40eb000000000000000000000000000000000000c72f347fb9fad40000000000000000000000000000000000000bfad8a44a17956800d1049e881a9c4d600cd2b8ae2cd4d13b00cf664ee7f81408200cb8b7822fd5b91800cdae0149e8e3b7000c9a71fab5f8baee00cbae749031b5b0d00c753f56cc855e7600c91bf60a91b8f3400c1ca4e25c675f4b00bf5dd8e69d9292a00b72dcb3ea048668⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨707,93156,0xcd3effdc021f64b00c96c96c7f0ea6cb00cbae7db9d25926f00c7d74c1723ec77300c9f6def2473ad5e00c5e64f7f97ec8b500c7e0dc35f3fcfbd00c365b798fb33e6000c51db89a7de986a00bd4a3f620a5e21600bb4f3a399a2a63c00b1b923b8a9e8bdc⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨520,95049,0xc1e3712f6474e6d00c1f4a6970cf3cfb00c1fff3ef199909a00bf0c3ce0dc32ada00bf3ed23ca8d838500bf5ba49ad4eeea640b5ae114c3dbf9ff00b91d766262f214200b983b1631e7e07100cb0fa8f2a879d1d00c5a526f95c2bf6200c96369a164ebe4000c508469050172eb00c78d376636e4dd100c303d3932dc7e8000c560c0bb193f8a100bf6deea708e208100c164e0eec038c3c00b9c242423d30bd100b7a080e3d09421700af2140b1d5d8da400c1ec005bda4883800c1fd35c382c76c600c304418dc7b653100bf136da58df91ad00bf4603015a9ea5700bf62d55f86b557840b5f4b5a0d8c7e3b00b928cebfab44d7e00b98f09c066d0cad00cd4ebbbc7f779a800c5ab1976d1f47cf00cbb5ee77cdca68c00c50c212d986077800c9e970f30243a0300c3081b2968b1b6500c7b2a77a89ec3ab00bf751f6bbaa875400c3b7bce82ef9f1c00b9cd9a9f858380e00bb009a685aa8c2f00af38e66a2d3843a⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨837,96687,0xbf023b044cafbdc00bf0b1a4ea759fe30000000000000000000bb29067aa527ef500bb6045e42e88a920000000000000000000b33b7607ad2e20100b56613356f119e500c729d9e50b9b28a00c1ca754a78331fe00c57f35bc23a281e00c11ac378bddbd6e00c3a5d2be2c7609f00bf114a9c96825bc00c1786d76628e05f00bb852f5e83783d800bda6270674c4e8d00b7079da2b40715d00b3e59682476967500ab5617924cf06bc0000000000000000000bf0c1fc9e49aba700bf15186a19b944c0000000000000000000bb39edcfc14a60000bb71c0cc903a6ee0000000000000000000b3a09ecd6273a9b00b589be69c0a210000c96f016c297cfea00c1d84f2cab0314500c7d82ec602288d000c123d3f57020a1c00c703e16e19f458f00bf1b59facd9a19300c3cfd3608f0fdf500bb9707ec442c49800c104155b0240b0500b71a84fcb30473b00b72b2a52136ef8200aba6c125a92fe32⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨951,97271,0xbb1b50ec4a9b172000000000000000000000000000000000000b7671e0dbb82967000000000000000000000000000000000000aff205f425f958e00c33e43c6c64fcbe00bde8a0c766cb7d100c197b2fb88618d900bd2c6658eaf182300bfc0cb0e1a1a36b00bb22e8af731f5c500bd94c1eee017b3b00b79de49fbc66f4000b9d60e73a82e6a100b1f8ca0e27263a800b11092ba56970aa00a748bed445c9117000000000000000000000000000000000000bb2d4bbc8dd88c5000000000000000000000000000000000000b78753b88bcbf1b000000000000000000000000000000000000b14b6af69e5899600c58828a33cfaf2f00bf007b897ce56d000c3f65b99cedbb3d00bd3c89773144ab100c3147f199824d6600bb3515777641ff600bff2bbb5c63f34700b7bf60636d53d1600bd2198b7514558600b321f40bb7833c100b34fdbcb7a11bc100a7b6c4229b093fd⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1151,97398,0xc1a0eea6f349b2b00bb16fb31b02e0b600c10aa267fff6f1400b958a7d3598a43c00bf246dbf119214a00b750007917e3eef00bd03fa87f8e121d00b3d53e9798b91bb00b91e7d2d42a187d00af01423ef4505fc00af412df42da4d6f00a387adbe91be60f⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨667,118167,0xb54312bfe07567800b5500e0adecbb4700b55894afabab21900b12adf7d60948e800b162b70a1d9ceb600b1828872e06294740a7bd034b7b706cd00ab1de8ee30e91de00ab853a20d3ff8cd00bf7d426644259c100b9bda491f287e9e00bd91bbe503450f900b7c0f51550536a900bb6712af0b2f42400b55e63b4efb574e00b9029bb47e9934e00b196b93bbca683400b3c32398dee692f00abc47541e5f590800a9d7dd7ee67a936009fd8165884e2f09⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨292,115269,0xb14c90e4e89ab7200b158fd47daa792b0000000000000000000ad4b2ddb92ec39e00ad886406cc6d30d0000000000000000000a53074ac51cc30f00a75b8328d04d7cd00bb6ae07adb7d51f00b5a60ea6db0b3fe00b987fc31f84d51100b3b4ab6906435fa00b769fd060b956f000b161abb68e11e9800b512b1a472b9f3400adb147aa57796a000b10d3f9cccea2e500a902fd590b00b5000a7000f1d10493bc009d067051733298f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨316,113464,0xad68bdc69a643f1000000000000000000000000000000000000a98df19674c27de000000000000000000000000000000000000a1cc41122247b9300b76b3a6d06a339700b1a667ad90bd0e500b58f43dc6773d4000afbdba5415ea44800b37992b522788c100ad72ea7bd8bb66e00b126a798dbed81400a9cabd186058e1000ad2a082dc37909200a3df2887538873500a3180df51e69d950097e5c99a523c9d6⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨345,112627,0xb37b45d42457a6300adb72476238799b00b1a3a0cf45c15ce00abd2517fd58661b00af8e3f5f0f3251300a983d86eeebba8100ad32adad416e42b00a5c578c8a6b441900a922b28f47db989009f58eda279d2594009f081e1e93abb5300936b73582598406⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨304,113349,0xa56ade22e2d950200a5789790019813400a5819b1494a640d00a14d1e86ca6d91a00a18d3e33b53c6cd00a1b1c7a141708c04097ab6caf75ab20d009b2651d623b3a07009b91183b96db12e00af92268fc2b4d7f00a9cc9437873690500adb865f86fd8b9300a7e27df82f3a8c800ab9911bbe7deb3100a587bf2d46e0fc000a92d3213bfacf8b00a1c8f6fad862bf900a3fb3e732a4f87e009bd2711c5ce31c00099d51807de00842008fde7fb2be8ef9d⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨255,114314,0xa178ab68c8154df00a1864be97f7e9b600000000000000000009d6a0e03859f345009daf8952c4f548a0000000000000000000953dedafea5a59c00976b8224546e01400aba2255d43823f100a5d9b67fe1a36af00a9c6987910148a800a3ed0d42ccd4dbd00a7a54ac493dad6000a18fcf72426057d00a53c47f49c33542009dddfa1f92d4bfb00a1298a334741e1000990dbb226f413aa0097183f54d7b2d18008d16154feddb003⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨279,114501,0x9d95f08a4e15a0400000000000000000000000000000000000099afc87e62bba7e00000000000000000000000000000000000091eb22fa4aff98600a7b2b6a1d4d186800a1e92453890600200a5d8be900e7731f009ffe1fe4b68cf4300a3b8b41b66dc8b8009da14986a3972a800a15018642ab79dd0099f4161c15f9dc9009d4867ec114cf9f0093fa511e860f426009337aed89e2e4ce008905f3d16967cba⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114573,0xa3c966fad1d89ae009dff1c47e59742000a1f0fb49029854a009d0a455925029d0009fce0d757f3988e0099b110b7456ddcc009d5b521544837a30095ec283707e21ee00994158d4d2e599f008f732f7bd483ee4008f1cfad81479eb300837cd5abbf7c93a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115294,0x9597fcbd2292d690095a6a8874424d770095b072f41a8c0c400917953abf68c6f20091bc73878d718ac0091e265eb5e2fdea008905cd3ccf44907008b58c35360cf65f008bc3e962361a038009fde77b968ec9a1009b0aa0880d36e91009f017aef43223860099125c026195acb009bd653895feecd30095b6eec9696214b009954adbc24008d90091fa3ef0ef5af5200951df48965aeb1f008d03ef62cafd5980089f2cf7ad3489f500810a0a4b4096ae6⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115686,0x919e31d8bf46e3d0091acffdd198646f00000000000000000008d8c458580d61b5008dd6c9f9565021d00000000000000000008511c8304674bb60087801592d9f3d65009bdfa2c19712e7100970a77aad3eb8d1009b01509d5bf169d009511acbfcb18c8b0097d735d165a2d8f0091b731e97102c5300955da6f34a29b32008f03e245dc58a94009145671772b4a7700891d85b9b16dd240085727e8ad3a5d2d0075f3ada8f2973de⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115443,0x8da9aab25d7fa2900000000000000000000000000000000000089b6aa62efe8ee3000000000000000000000000000000000000811c02625e2885a0097d8ef1c10cee21009306a714b846a170095fcfe536e93f0300910ef69a6daa0380093d52a4fbace860008db5c0bcb75e3ae009160435f51f02a8008b0001126bcc6ae008d4bf51f2a703b80083c61408e415ff2007b9e69ec0f3ed4f006da3d8a9ce5afb1⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115410,0x93d3c4128d6976b008f03cdff74a3a950091f6b60fbd73e03008d0b49e78b4166c008fcbc0ba957b7be0089a90b977bb7a24008d4ed888c89c1f60085c4daa3fcbcc40008919c5721f88fd9007d4b07c3e3bd9b80071af6603fa7805600000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116808,0x85551051ca5f237008568b748a5821ac008573d7d502a766a007fdcf38609f084f00813b9f56540ba8c0081619a6c6a2fd7c00739908ef348c8280077f430306239ac40079565f474eb48b8008fc6755bd575a8e0089f6370836223a7008ddf908be0f28fc0087f8626def10e72008ba51a26d5f11c900857b6cc66c8d1ae00891913d5c7546000081799900410cf64008365b1f8d72663200798ced27497cb500000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119013,0x812b095d28e2fed00813b65cc2d4cd5900000000000000000007b8c8fc3bd713b8007d0e078d1923e6e00000000000000000006f341a38b7ff174007501e3a56448728008ba2981b8593dbd0085cad649af053de0089b0a5c7eefd5700083c21f52c269362008771faeec3ffaa30081463be87e32e320083e58cd05caddd1007d3a3707a746906007f52bb1016be7720075994c4f30ffea60000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120676,0x7d089033dc472e8000000000000000000000000000000000000778214204adf8d20000000000000000000000000000000000006b3db4a21609d70008771d0e238f1e2b008192e912ec37e29008578da3ad762d74007f854cea7e26ee200833d4a078367f3f007d1461e4f95789b007f9d4be05bd53aa0077fef91f85d2c44007b32339d9fd1fa70071344cf8a2150070000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,121904,0x833da0dca11a97c007d5882510d4dc71008140046379c3379007b489174ccae029007f08e4f3f7e11ec0077c65370a82d30f007b4e962140f42e3007371e14895745280075d52909bdd9f9300677bcf4bb58a00c0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 63377900627857968420227431820459407398885964654513586700404601

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N33
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
