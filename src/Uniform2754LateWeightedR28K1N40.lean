import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N40

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,40,28⟩
def factors := Factors.ofNum 5109 9152 5740

private def p28 : Recipe := ⟨0,65537,0xd1674a85100a39400d11f6ed0d9a1c7600d3674a85100a39400d31f6ed0d9a1c7600d5674a85100a39400d51f6ed0d9a1c7600d7674a85100a39400d71f6ed0d9a1c7600d9674a85100a39400d91f6ed0d9a1c7600db674a85100a39400d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨343,65538,0xd7a72ae3f4e86a200d7a8705dbddd71400d7a946211b59d0700d7ddc9aca6792ff00d7e7f2f0f75308300d7edbd1b8e6405300d72c7c1f9140f8d00d77e74088659a3000d7aaf112fb13b9100db14b36f718fee200d70b0ac828eda6200db644180c5e8af700d7569b1acded38400dbc08b18f4a3c0600d7a9d7c3c4df07400dd0f359beb1868b00d7f169a3242440600dd28368b8b01f0e00d7c62b430d9af7400dbaa2177383ca9500d1215929e43315700d7a82430e2bd48200d7a969aaabb24f400d7aa3f6e092eae700d7defda662879f300d7e926eab36177500d7eef1154a7274700d72ddcfcbbd678800d77fd4e5b0ef22c00d7ac51f025a938d00d951ca076514e8d00d70b9ddb7fcb3e800d9b33f17cf6735f00d7575ce54a2428000db12401bbad283e00d7aad110b2b3e5300db4be279b98bd7300d7f29d9ce032afa00db6877bc2e6c34700d7c78c20383076f00d9e0c8566918b1800d12c08338988cbc⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨481,65538,0xd7a7495f701b78600d7a9dab339a54c30000000000000000000d7492539bdfe6f000d7546a85ac0ae860000000000000000000d353af912e0cd7000d3fd45815b1e7f100dbeaed958f5c8d000d7bcbce5d6697a200dbf9ecf4246652700d7c5cae08b0015000dbee44d175b62cb00d7ab9be53f41f0700dbb6bc4167adc1e00d75ba942d78b57900db2d54a2ac6eea300d53bc804a6b456800d55068179b3a91b00cd427f243efbf0d0000000000000000000d7a950bc2eb573b00d7abe380eeeb9120000000000000000000d74ab2774939c0e00d755fdef692c3450000000000000000000d3548400d6ef3cc00d3fe86a12a8b5c300db2fb5d643c428800d7bec50e38985f300db399f50e17172500d7c7ea8542cd19f00db330fe7578263600d7ada5ae53de40800db1167959249c3700d75d409750d791e00d9774b11de4ae9500d53c89d6dcb727700d38f7361c4bd87700cbfd2d2eeafd68b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨305,71695,0xd5ec9f890eba2f4000000000000000000000000000000000000d528672597befd1000000000000000000000000000000000000d105d7627682d5a00dbad651214f213d00d773468ea141c9600db7ccc68fab9e0400d7434b64b5287f000db36c9a36db93b300d5f077b433783f200d9baf57991989c800d534d237bf59c7000d7c7a208659dd6700d185872e2756fcf00d17a073816213ed00c7eded74997f66a000000000000000000000000000000000000d5eeb2f4de95a3b000000000000000000000000000000000000d5282cc4327be19000000000000000000000000000000000000cff3fc4ef9a84a600db0c1db23ebc4e800d77597baadb990400d9dd367ccf44b4800d745220409ac6d600d986bbc4e0a964500d5f28f80a78bfd100d917c42f5dc350700d534a4285846c5500d720624e268d95700d179ff49c07e6f600cfc8de0bef5838f00c7ae8659e603e61⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨412,78943,0xd9330bc5c78f54b00d59929a1d061e9800d7ee18798db7ead00d53eff831f9b61a00d7665c0fbae73a600d3a731555219e4900d5bc40bba76a29800d1b2c2b79dc90ee00d378314ec3f2b2700cd74f1b286a8f7100cb99edcf02ec53b00c37d442fb7b8d7e⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨437,84537,0xd11b3297ed3004600d122af68b6a5a6a00d1279a51950b98000cda4e0e8e1aa36f00cde25b3d6ef7b4300cf02b15ce8ca65b4ec5d66b9065c569600c9414c43691dce300c9b4bed289210f600d7ad2c9130824c700d35ccac0640ba6300d73e807a303dfc800d1f6271d2f20f5900d5a1d1a9053741800d12af401612ec1800d3c62e139ee4f0e00cf0dce95dde21f800d13d68b76a7c7c900c9fb6675627c35000c90d629a194cd9400bfa8ec27fab7da300d11ba71ee3153a900d12323efac8adcb00d1280ed88af0ce300cda5d682106f83700cde350d69dbd00b00cf032c29802d0bf4ec5ddef90ae03b8600c9428314d15608900c9b5f5a3f15949d00d70f0d45ebbaf9c00d35d43582751c3500d5947b198e6f28e00d1f6d93d88e8d4000d50a80e261f6b7d00d12b68885713f7b00d3241eb1878863200cf0e49627544c5a00cf9ecaed648097d00c9fc9d46cab46f700c75980af0e1b3cb00bfacb74d8ec0d15⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨530,88493,0xcd7427cb759d4d800cd7d8f90241cf2c0000000000000000000cb132e90b8c270200cb388eded1986690000000000000000000c36973870591fef00c597a86158bc52200d53aef5ef284e7800cff6b863fabcdd600d3be3b3c771e3eb00cf58bed338aedb000d316720dfccc73d00cd84180fa239d2500d1235067d9ae9fd00cb5166f7a7cec7f00cd9c7dde41573d600c72b3db1be1455100c53efef7e844ba000bbddc520d96cd770000000000000000000cd75433bf809e4c00cd7eadb27d424f00000000000000000000cb14136093418ca00cb397d86f5762360000000000000000000c36a6de43e83a6100c598d124115b76b00d38f16368461e9700cff81ed22fad86c00d31c5398454b23900cf59b7b3aecf7c100d1644067b617d5c00cd853807f6e5eec00cf77410ab28651000cb525bdf14402c200cd0c4081c436b6600c72bef5ee05a9c900c39f6dac96c4ad100bbd1fce800a7ede⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨571,90679,0xc9dd7d794ed6d91000000000000000000000000000000000000c76bcaf950f13cd000000000000000000000000000000000000c126504c915cb5500d1a58330d6c49b700cd4d1edb317662e00d12379f5855b6a600cbbda253ec878ad00cf62604bb5c563700c9e716f0252804400cd68d38a50bc05300c794a05fb6120ac00c9e9e4f780b8b9000c324364e23758f100c1693eef0e8e9be00b7df5a559898674000000000000000000000000000000000000c9df5927ed918e1000000000000000000000000000000000000c76d0d14f339e09000000000000000000000000000000000000c12586f8e46bf0700d10b883e555d9a400cd4e7a4d08cdebb00cf741a79cd0a7ed00cbbf6b43e9babac00cdc61e84a5dde0f00c9e8f827facecdc00cbd16a13d733bd600c795f530ba89d1c00c93eeaad519b23900c3243e3c1c92b1500bfd9fac4f7af7bd00b7c1e8ad05ee415⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨612,92216,0xcd53fbdd3493f0a00c9a6100adb222ac00cbd02e637eb8bdb00c914525f6e3e78d00cb13b10740c70d700c7231f0042df72400c90e026d43bc05700c3bbc11b6f035e700c54ee74394ba3ee00bdcad922b895ffa00bbe1f184edbb0b900b36d7904679bd44⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨457,94114,0xc32d5813f7ada2600c337a54b761dbf700c33e6957e39de8c00bf5f13c2fd2aa2d00bf9dd3aa08e4a9000bfc194a81d74ccc4eb7478296af7c69500b99970114569b6300bb13bd1db1b709700cb449d70f6427ef00c5f94d8df9c6ea100c9ada12a88b0c3500c5414bd635a0ea300c7e874c1da6951600c34305605b26e3300c5bd5c4c27b7bd500bfd844d149975af00c1dd8d95f3aff6e00bb3f3416f34f63c00b94ca99180e46fd00afeb36d92aec45400c33350fb2db7ddc00c33d9e32ac27fad00c344623f19a824300bf695eb1c3d5ed900bfa81e98cf8ff3c00bfcbdf96e4201784eb77dca7b0ec33c200b9ab2ed7c766e6600bb1c9c80f2b5a1900cd85c28981ae17300c700b9c988298f500cd01ecb138ef9e500c5469bec599242f00cb253d9820cf1a000c348fe4791311e900c90b5e58f8181e800bfe28fc01042a5b00c51eb1eff5bbb3800bb48137a344dfbe00bb8f6c19142247c00b10b18372406bdf⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨817,95685,0xbf4f0e3d9920eb300bf59f442a85390b0000000000000000000bb9778eea8a4c1600bbdd7a2537ccba60000000000000000000b3f2ba8fbbbaf7500b709581d31eef0500c7711572ed7ae5f00c31d49930454cca00c5e0bfdb875a0dd00c164f3111ff180d00c50d8e00cd5593000bf618d3fa3a68c900c1eed020447dddc00bd0619830c821e100bf24a8b85c4860700b78010ca01198bd00b594cf580bce92400ad2498dd91b05b80000000000000000000bf5d76ac3a1b32200bf68800c5d39e8e0000000000000000000bbb1093fff5095100bbf7ddb4f96a67b0000000000000000000b53f25aaefde8d900b72676b213f292100c9bb2720dde36fc00c32713bb1a8261d00c9209d2e1ad1e0100c171e4117fb871800c743a660368a9f700bf70311fc8db8b600c5290e925f1e50000bd138e510a1543000c15f64145bcd66d00b79edb8c2f7f1f900b7e60c74572d26f00ad7086ae6f04e72⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨916,96176,0xbb7ea0c455e0ba9000000000000000000000000000000000000b7fecbe6b86b62d000000000000000000000000000000000000b1934991440ac8d00c399d85cf2b596f00bf3c1c051ade0aa00c30a077359b771100bd8aac63437d06a00c12aada61c3d91f00bb883c720cc74eb00bf152444b6255c100b922e493948a00700bb517b6faf8853b00b37fda61e52e92f00b1d14ef8b27d5c900a92580e7e5f483f000000000000000000000000000000000000bb99ff68ed76339000000000000000000000000000000000000b918de784bc0627000000000000000000000000000000000000b308c4a60b395b000c5ec182899eac8200bf4df7ed2bf5dcc00c53f6ab21fd8a1600bda2abd342c970400c3669e3f52286d200bba3e33e78590f900c14cc26c00331b500b93d4f6474ff24200bd95359539624f800b3bf0ae40af023c00b5175818eda7a2900a9909fa65f7d483⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1072,96249,0xc3105d292777fff00bb7b71c71d2803100c1613675dfa79d500b9dc8fbb1fb169300bf8b4218e5851f200b7ddadd382cde9600bd69a04dfd86ffa00b55dd5e3dcb04f900b9a222b3377e6ce00afa730b78228d5800b1176cce6d89f4500a57c6be054894d7⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨608,113457,0xb5b2c6d2fb5be6000b5c32d70b8eb31a00b5cdf2f8a959e4500b1b53c5a3afdaad00b301197e165a2b400b31706a35e285974ea990eca3de5db0400abd62e78f8c08f200ad3cca7400f5c5000bfb9672da5816ea00bb0ca022bd6214e00bde574bd485b3c200b91b44884a9335300bbc8dce0e27368100b5d549a8a3798f300b95df96c746b64300b324f08a01edd6f00b54d68dc1873e5a00ad6ecabd6c2047e00abb66967928b93100a1e148c891236bf⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨290,111215,0xb1d78dab7f0f19800b1e7dd43b8811570000000000000000000adfdddba130a35f00af2a2144552b4c10000000000000000000a71b9ccdef887ac00a927f7efadd034800bbbff84ed31342000b70f060b339431900b9f6b24a1c64b5500b52413a1a26c8f000b7e630b0e33445900b1f340628baeef900b585e774f9c8ba200af46f391eb8c31100b19d0ac18daf22500a9b0772abc75ff700a7f17e706e3bad5009f0c27f2069afb2⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨315,109775,0xaf0c15c7bc56ab2000000000000000000000000000000000000ab3e83b48c0cd37000000000000000000000000000000000000a3b5a0120f2ef5500b7db26fcdb2e7a800b31f132e3cd237b00b70e820c580b66c00b13a8825827f7d700b50aeb8d8a9163000af130a16db83db700b1b633fc8dbd52100ab6a7f3500a7a4000addab1b7c3bec2600a5a37b67941533800a5160c5327d8444009b071f3ff0be918⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨352,109182,0xb50584ae634fe1b00af3a5b98cc629fc00b32b1520937968100ad59cb90860376000b12764bb49195f700ab2d63b550f279e00addd7608e28d22500a778728dece0b4900a9e4f81f781907200a14ed69e7f5eb2500a11316a211268700095c078202f24ecc⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨304,110009,0xa728f8c38a0788200a733a3000c1bab600a73aa4242e81a6400a326c2323030e3300a35bfd976171dbd00a37a524b95544d94e99d5929e2ea7ad2009d2862783e75446009d90094676244d700b1235e1936dadc500ab5a36127cf5c1a00af49819f354f17600a9776b5ff6ca01f00ad3e7a7697d2f3800a73f69cbe04054200a9edb40640e9e8900a38d917f77e2bad00a5c666923899753009dcf78cc0c9ddb9009d0d29be113fb610093233eb55b42888⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨264,110960,0xa343d839b1e5ffb00a34ec7d8d572ff300000000000000000009f52c9c6bb873dc009f8dedcaf73435800000000000000000009767ad6e14c350a00997aa02850bd14900ad3de23c500d3f400a7759d0355a76bc00ab64e6b523142cc00a59295d681fbb8200a9584fa1b37697f00a35668ef4b3a63200a710318e83cc133009fb56887742b4f700a315cd861440692009b13b8e378303f6009947e30bbe3d62d008f5b344f7199946⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨284,111106,0x9f6e3d50e3e772f0000000000000000000000000000000000009ba55b1f3769865000000000000000000000000000000000000951c38aa4cf332600a95b37dfde603c400a395493cd0940e800a78615c72b7ef3900a1b5bd93e6e1dfe00a57aa3b30037081009f77af97974a96400a32fc0072cdcdc6009be10d1abeb5554009f3f1db473aeb2200970f345f811c9bf0095799a047f0a11b008b5847d1081b7fe⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,111177,0xa5801d18a1517f8009fbd305210cb7c800a3af18a2fb9cd84009de0460a627ce8900a1a11b3a3beaa8d009b9988bbf79b04c009f4980dbba056e90097f2df55e354815009b477d1cf9f22980091b7072566dfa2f00916a165c203af240087149b891a31700⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,111891,0x97970dbec4c05650097a4ed757d8fd5b0097ae2fb1b3ffba9009396c15a4c676520093dacbada7cee01009500a14f12d541e008b512cd9a02c4cb008da589ae180404d008f122298bd1ad5000a1a62e480169566009be8046634b250e009fd5585a4c41020009b04037bab2e7da009dbe5719515a56a0097b451569083ff9009b54b28e66893c900950cb778602e7af0097383e5c4d2d358008f3a532bd464334008d562139359e845008388f5cfeb9e9f7⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,112264,0x93b05f775d597b30093bed91c5906b6d00000000000000000008fc09ae10cc218c009106fed3f700322000000000000000000087719acfb2af4350089e11ae42d72ca6009dbafdee23e3c860097fe894cd067fca009beaef4d5f5fc5d00970f78bb09d8bc10099d3ed30b378e460093c8cdd764aff8800976d75480e61f44009120669c02ca7b5009370054add5bdd2008b605d4acd3bb9500890cd3f4f0bb5370079ca69ab92d866a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,112042,0x8fcd6e609f4c1e00000000000000000000000000000000000008bff45227b115a1000000000000000000000000000000000000838513774e739510099c747067fedb760095063f0c3562e370097f9f802546c82a009318075421992890095e504908a030ab008fd9a768e5f2ca200937e282501e7a50008d269b4bfb5b4b8008f80b353fa3bd3900871e2e597781952007f6bcb923ebe4930071bf95b813096ef⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,112111,0x95d48a9df1819b400910dcda27aada5a009503a1360dfddcb008f1ed1fe6a1b6af0091ec99d49f6e25b008bdbf3baec3ce6a008f76c5d5ec6851f00890cf9f3736293f008b4d8f8832ffc21007fc63169120dd100075be3d6308f599500000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,113663,0x878a35d474bde2d0087a03757a33ec2a0087acad0e2b2fda90083233cb2f0c34f500837ee18ad3b98330083abffc15d5bde10077189c23e57796d007b5724cef3d8fca007bd5c1336ab791e0091d78215214af50008d0debb3c6de1b10091000718e7f2b60008b177e1c3134a0b008dd128f948306780087b52a7609a5f56008b4356fd10bcad60083c8809f9d5358a0085b5ca32de5f05a007d104d9986306d90000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,116031,0x8361ae02a721ba400837452417f97bba00000000000000000007df36e558cf734e007f4f9c8f49b05aa000000000000000000071a6bc0d7e09e00007761d6d27261cc0008dbf39f150689180087fb802c3bf475d008bdaafabab7c9fb008700091592414740089a2ca6b45914c0008380ac9b2c5e4e400871d5982fdcf13a007f848522b2ea28e0081a7212a185c004007918ca5c85233cd0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,117792,0x7f3fb887865700b00000000000000000000000000000000000079f1432c1803c0d0000000000000000000000000000000000006db3e9232e9bb790089951865e5483830083c8ae97730441b0087a77001d2339770081c55723bbf786e00856f72878324991007f4d6af911f2c550081f0c33bcb9c89d007b440b24833b18a007d84f65db58d8830073a701af28f5ea40000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119040,0x856411894736f27007f8f8ed63e5e7cd00836fda27f86337d007d87610c583edbe008139b9defff608b007b18529b4440fa0007d9af4e11bfc3010075e221b4b2db33800792d4fe250b9ea3006b048f8456ec2f70000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 247856222106733419500911646982711682653280542240809933493491090

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N40
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
