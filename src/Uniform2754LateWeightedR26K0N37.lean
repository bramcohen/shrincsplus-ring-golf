import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N37

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,37,26⟩
def factors := Factors.ofNum 5188 9459 5841

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d529131ed952ed000d529131ed952ed00000000000000000000d729131ed952ed000d729131ed952ed00000000000000000000d929131ed952ed000d929131ed952ed000d17357e68fa7a8500d129131ed952ed000d37357e68fa7a8500d329131ed952ed000d57357e68fa7a8500d529131ed952ed000d77357e68fa7a8500d729131ed952ed000d97357e68fa7a8500d929131ed952ed000db7357e68fa7a8500d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨452,65538,0xd5c3b4dbad70161000000000000000000000000000000000000d7259e5efd78f0e000000000000000000000000000000000000d7531b1bae525db00d906cf50c456f7900d3fee63618483c600d95ec7ca1f4e02d00d55516c8011d43500d9d384edace316300d5c436918aa639300db3663a1df3defb00d72741369316c4f00db92f54c6bc477a00d75f3b1cda6bedd00dba22add57d007100d10b021ccd4dc3c000000000000000000000000000000000000d9026fd58648358000000000000000000000000000000000000d94fcef88ea7638000000000000000000000000000000000000d98322575da0adb00d74b127fa7ce74300d72478fdd8a9f9d00d7b9dacd74c39a900d7866cd455c175d00d92652350b1826f00d902bab8513a92d00d986431c2dbe54d00d951b297ac1118a00d9f72a37cb9db0700d991226bb82451f00d9e63a0859d329200d303dc3860aca1d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨691,65538,0xd966da5383c507400d928bd814d1aa9700d9850cf5ac2397000d93ef1eab7d76c400d99427c892bdc3500d9414536779816c00d982993f279940b00d91c64fc542613200d921219b3c3666600d7194c21590b3eb00d35130747c1d90a00cf1660f9a5dd67b⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨451,69644,0xd7876da36d5be5c00d78d1cce294da7600d790d88470272d200d5bd0540c1238e000d5e53c5492adca800d5fc2653349ab8600cf555421dfa0c6900d1eb8a07f242c8800d34cd8e1600451600dd433d57890710800d91a1c2c96d2ba900dd273e9cec972dd00d7faacf980fa9ef00dbf1d76c580a8eb00d79363a3356931600db6ee7d647e8a4500d705585662adba900d988b92d465b29500d38223afeb74ff700d31d29e4766f0ce00c94193ffac45c6e00d7882af633542f700d78dda20ef45f1000d79195d7361f76c00d5be1c3958ba2e500d5e6534d2a446ac00d5fd3d4bcc3158c00cf59fddc32a6dfb00d1eddee51bc5d5100d34e034ff4c5d7b00dba0641daeda58300d91a9458acee50100db7d94aa9799ef300d7fb8b2a94c49f300db42c0601732e3400d79420f5fb617b100d9de0241e98ea7c00d705e3d2ae790ab00d900c9e5baa2bc000d3834e1e803685b00d15b60cfd43cee400c94886e46c85684⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨571,77371,0xd5636335ae5c2a100d568ff660c458f70000000000000000000d35c7c7e953631900d37bbd02bd919f10000000000000000000cbe80468f05849a00cf2b0fddc96e4b000db8b0a2904a204b00d74c0bc8725cd7900db42d0bac1ff12b00d7093659393272800d9deb220993749700d56cde0cb4a952600d931d1dfac9d18100d3904e805c600d800d7135372e8a27e800cfbba3adc1cfb2200cdb9d7e7eb77d7300c5700449e53fe500000000000000000000d564c95f267dcbc00d56a67bfe997eea0000000000000000000d35e1ad89d6bc7400d37d668b8616e0b0000000000000000000cbeef5d3cfacedd00cf2d282490fee9300db0047424eb0e3b00d74d3771f89eb2d00d9a49da9965598200d70a2db18bdf0a000d938e69e9dabc9b00d56e47e45d21a1200d791d81a75b544300d391ff21be4eecb00d56b6f6523b80e100cfbdf4365aa53b400cd22ab32ff0deef00c550aee7895f3da⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨568,82793,0xd310bc1d19ecfb7000000000000000000000000000000000000cfe94217a4c9efd000000000000000000000000000000000000c98b2271fab7f4500d96e96ef3de2d1c00d52c5a5d6466edb00d916dbd6ba61ff600d3bcb26b5fd56e100d77b5e47634dd3e00d314a60debd905200d5b45dbefec0f0a00d108b64af8d2b5200d35047978f790cf00cba4561285eca2e00c9fbbacabd876f600c14b4510e23579a000000000000000000000000000000000000d3124e5ab1c2089000000000000000000000000000000000000cfec22871318999000000000000000000000000000000000000c98b63bffd7231900d7dde3820df09e000d52dfddf6046fe000d76d4a70c9f174c00d3bf2c0a9f14b7400d5f2c94959238dc00d3163b8d192e10f00d5209eba49adfdd00d10a3510828cf3900d1bff5e368fd56100cba53233fd0a7e700c95419619430a3f00c1372f74f3a42bf⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨641,87012,0xd574f0ef1b1dccc00d1cd6b77588d00a00d50e2410353c30200d141d49a88065f300d357ab36557d48400cf6ec592e4bfde900d168f1e75bbf7c800cd2fd07643bb69c00cdd92e4b0009f7400c732f38493d893a00c546f71c0600f9d00bbd86b1c5cbbc27⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨525,90913,0xcb8ebe08821144700cb9bb88e822715900cba43eb1ede0dff00c7d8d47afede04700c9176050b6ac83300c92fdade50552da48bf9a747b16ed85900c30e0d0a91661c300c36d11e331748ba00d38644e3b11c7f500cf341dbe3bbbf7900d30b7310a01d36a00cd967b425bde26d00d13bf89bb8acd4500cbaa0d5f0cb3ff600cf29cd12edaf54700c93f6365f8329d100cb407e61ceb29e100c3a738e5526da1000c19e1d89ea1e77400b92bdc2adf6805100cb922daaadfecea00cb9f2830ae149fc00cba7ae5419ce6a100c7def5b2f7fdf6200c91a70ecb33c7c000c932eb7a4ce526748bfb9bb65da058f500c3133f02cb8fe9500c37243db6b9e58b00d36ef01d5fa15b600cf3647906bcf5b600d1fa31a019481e100cd996a91fa7dc8b00d12cb46e8ba1cec00cbad7d0138a189800cf1eb4798f1aa2200c9427401f4c295d00cb3deef51d4b36200c3ac6add8c976df00c194e974ea2336400b936bd331b6ad7f⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨581,93986,0xc7bede9e42432c300c7cd0aabafc79830000000000000000000c50ead4811a781d00c53e49ebcf232e30000000000000000000bd36fd42c516d3f00bf58741827f811a00cfd7ca5757fb0bb00cb6f6c20a67b11000cf3896a858d0b1300c9d3c9da2b48b7300cd6468a389e2e5b00c7d6ea14fdf40a500cb4a5b1c7efd4dd00c55e1375666539500c78445f86cd6d0700bff69172e01400800bdf86fb4443ff6300b5669a82f4177810000000000000000000c7c6dadad9874f000c7d51b3fb0eb7a00000000000000000000c5155d4ed78f18000c54538d99fa56640000000000000000000bd52c6daee6173300bf65b688293ed3900cfbca1bcf81b31100cb74df1c7ad062b00cf2891b5aec948400c9db09e0a0b4d4b00cd53d7ce0271ca900c7df0884c5bf23d00cb3de610ee2f30500c5652a4da08b58500c77c123c0d439bf00c102674c7947c3f00bded7b6eaa4fd5500b575ba4f9c79d44⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨634,95477,0xc3fbafd0d90ce33000000000000000000000000000000000000c14f50c274e5e17000000000000000000000000000000000000b9f42549bb565ee00cd0c9aa41919dd600c79f9ffbd794afe00cb5eeb95a97523800c70501910adf8d700c98bc4e64273e5500c5042daf6dc447600c76ef0a9bc026d200c17f44c0dce3dba00c3b9f7b667e03bf00bbec9533832891900bb1cb930319e0c700b1648e4ddadf68c000000000000000000000000000000000000c50a5a22693a34c000000000000000000000000000000000000c1653eda3748065000000000000000000000000000000000000bb2750ef68ac96800cfbc7300f6e8a4300c7b0d8f1c4ed05f00cf2253d015ee95900c710478f76d7a2100cd476eaab0427a300c510c40e2c8c2cf00cb2f94c3ad37d1f00c195b71a77f234200c76da75cbcf898100bd0ddd659f9f44e00bdd71f0c96999c800b1a7e37530e4915⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1469,96114,0xcbee61b942ca05d00c3ee5e64ff334cc00cb40bae9c802fb700c3359475cca6eea00c9664e9671dc4ff00c133e79e5c2814500c745d4bdb68ec5400bdb9d3fb14fc49200c372e904fc40a2500b7ee25e2033672400b9d07cc5509334f00adadae60a8efdb6⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨853,114496,0xbf1b128adde6c7e00bf262467667b5ce00bf2d699a620c98d00bb1219bc3f1183500bb44374bcea176500bb60c567a2aa5b148b1e71d48350653700b518200b01c727c00b578ffd1a31692300c9281461274fdb500c36a25d6ef9940200c7425064771ff8700c179607be0756d700c52ab4a8de99ea900bf325da025ae36d00c1bf7109c69815800bb72e4233f0b36300bd97f2859f9ed6a00b5b4497cf6f92de00b3ff553a22395ff00ab0f3c006b94d92⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨294,112136,0xbb2a29594c6937100bb34ee37fa8db380000000000000000000b7368aec74e141700b76df2bf06917360000000000000000000af491161bebb09e00b15bda6ef418ab400c524dfcf26758b300bf623aebd83a6df00c34579f80168ccd00bd79737867db2bf00c13634df41fac4900bb3c73ea53b351300bde7463ba34e26e00b792f179ff26fca00b9f296f00459c2e00b1fdf5ce098a37200b11581f3790daa000a7255612451ddcb⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨321,110627,0xb74a5a6e48776a4000000000000000000000000000000000000b37cc45e309c76e000000000000000000000000000000000000abf2cbe647e1b6c00c12d645c31ba90300bb6c19624063dc200bf5416d1822157100b98aca1f3a68c0c00bd4b2b24a2d7f4500b75354234a09a7c00bb0b0d830c2447100b3b457feba54fb300b719d6c84dd8ee500ade73fcf980539000ad2fa3e8244adc500a3185f743fed264⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨342,109924,0xbd42aafa947496400b783e31d3b2c40400bb6e2682d1822c100b5a6e249db483c600b9659b2bc3d2e4d00b36b3a5bb7f722100b71cc0c531e0e5900afbb876a7fb385100b31b079d238ac9800a9798748e40978b00a929319b6959403009dd1666250be4ec⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨298,110623,0xaf5e273af9783db00af6b01a6a9b035700af7372b4880a1bc00ab543afd8b11d8600ab92f2bc2b7d93000abb6af144c2674348a1fbb66657ca7b800a54a69bba28e78500a5bf4795955285600b95eaff491778f600b3a10da521e787a00b78a0add8132f4d00b1c0ddf9abbe98900b57939413a6c86600af79330455eb20000b3207c2143569fe00abcd5c4a5e5758100af03456603cce4600a70366c77793ae900a51c7de99a211f8009b3556678b97ae9⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨253,111458,0xab77182fe3ff47900ab841858a59a88b0000000000000000000a78032f9beceef200a7c55021b5e171c00000000000000000009f831f7f33a439e00a1a24d840440bb800b576678fdab20be00afb8af12d868da600b3a228337e67eee00add7f191e62141b00b1902e81b07367600ab8d2ae79c39cf700af38c648e04c84f00a7f377fe8d4b70600ab38f08cdc76f4700a33239262afe8c900a15b92fd29d90a800976f4853bddbe49⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨274,111512,0xa7a16a9f7006744000000000000000000000000000000000000a3d7b715f26b27e0000000000000000000000000000000000009d30999733747cc00b190f6c001ad36300abd4fdf532933b000afc080a1986a87700a9f7ee3c9a6433600adb05baca48e12700a7ac7d8f6fb4d5e00ab5778229acb2fa00a50e70c06b9dc0200a7632696540d968009f295445f06e59a009d8c978411903620093664951b450902⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,111505,0xadb390bb20a20b000a7fa24b4c1dcf2100abe7159e95dde0900a70fd6049de5b8a00a9d484489ebcda900a3cbd267e4b8f0e00a76ef14d8d1a9c200a1141b6b39abfb800a3675f3361757730099d3e202be58ed7009977d27c185c0cb008f18784a6974e5c⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,112168,0x9fb41022fe5ed0c009fc3a3f98c364d1009fce0941e91f1c5009ba1c5803a5cb7a009bed1646cc80632009d0bd50c7a46a0c0091ba270bcaed65100957c1d07d6596010097019670cae518700a9ce62b948604ba00a50b90816b2679900a7ff7477dfc6b4700a31b59585d7d43700a5e1eed9ebcdde6009fd4eba4671b8b500a36a0d4773e6bdb009d19360d7045c12009f3dfb27f9bc27000972c6b3a4e2c08500938afb92e4afae3008569eb799a170e7⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,112846,0x9bb798b3acbca5d009bc7614dca5a03e000000000000000000097abc04d3834d030097feef4a91283f700000000000000000008d5d2c260c955a900917f54f4952314100a5d16996d9128c200a10c4876357bc3100a3fff6316896063009f1aba54b6b731700a1e15dde481966c009bd23f7ca437057009f6f05d5b573d3e00991acf9b8b86ad3009b5c19c03772f110093309131196aaa8008b1b4e5d2fc7cdd007d2c68c7cb868a8⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,112973,0x97c3fabeae2e00000000000000000000000000000000000000093d2b0267a3fc1b000000000000000000000000000000000000895944c756c230200a1d0bf13b992701009d0bc1eb71287c0009ffeeae998b6de9009b1a25072b090f9009de0a9c1ec4a9b30097d0d5d59ea2281009b6ea788fe6e4a7009511ee2264e02980097588d38b908f65008dbe2d1f2d7cb9c00812a10baa02e3af00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,113383,0x9dcd6f8c8a07cd100990970190dce09a009bf8429ee627b3e009715739a26d55c10099d363c4f7a73e10093bdb1d9768c259009755d35e37ddae5008fd4ae8a0472abe009316c3fb40dad7000859143d9b2ddf220000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,115265,0x8f5a6620bcd75ec008f6f0181561f351008f7aac70e43ec590089c2eed8a9f07ea008b314f446447ffb008b589e2f826d605007befd1e0db03c0000812f2816479c4e600819f0366f56b08c0099bcd711048bde10093fc293ccd177170097dac7a4094f37f0093019d0ac415a7e0095a2c8055335331008f829fadacba336009313b9bf24f6407008b717373e1ce0d6008d383ef4c96b0610081e1246ab81ee050000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118066,0x8b213fc7ae15014008b321ca182809910000000000000000000854e4a9e5e9d1f80085df3c1765367bd0000000000000000000777578f73422761007d389b08e751bbf0095912a498c2bdb3008fc57e9154d6f9a0093a0aff5aea51c7008dbda7e2940811c009162275a3273709008b3d465d8cea4b2008dc2464a62e6bae00871c38395416dc3008910c8a53b0b861007df0238c58d43ad0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120461,0x85e02348d875f5f0000000000000000000000000000000000008127d2f333fe12600000000000000000000000000000000000073811cfa7a98c6f009155b886ded9e9a008b7ee2885017581008f5b5fd3459086600896f53ffa0903a3008d1f4f7992d62010085f7d39978a75ab0089647c2a93a76da0081a279f2c9da6410083ca8692d59f466007975b67b9cd3c8f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,122461,0x8d1673125faf742008735b55784a978b008b15dc9ae530dc9008522d47c40424f80087bf4c8fff93e4f00817edd6a1d8c7f500850a0641f2c2fd8007d0c045a1eed5c8007f4d700a6bf9942006fcc64dc40d8cae0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 13875667511526245479354027774636804930448365136295972084533468479

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N37
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
