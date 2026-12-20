import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N64

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,64,26⟩
def factors := Factors.ofNum 4270 5170 4433

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d344be6e6c093d900d344be6e6c093d90000000000000000000d544be6e6c093d900d544be6e6c093d90000000000000000000d744be6e6c093d900d744be6e6c093d900cf95ee0a070b8cf00cf44be6e6c093d900d195ee0a070b8cf00d144be6e6c093d900d395ee0a070b8cf00d344be6e6c093d900d595ee0a070b8cf00d544be6e6c093d900d795ee0a070b8cf00d744be6e6c093d900d995ee0a070b8cf00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨50,65538,0xd5d307d7ba6f108000000000000000000000000000000000000d7304d27035aef4000000000000000000000000000000000000d7634f58e1d978800d90f97ebd88c12b00d507ed5eec23c8000d96a83fda8e85f800d5606d12d2bd0ea00d9e35ea51e15af400d5d3898d97a533a00db416ab89ce88fa00d731effe98f8c3600dba399f9fca66d400d76f6f5a0df308b00dbc05b085cd87e200d1f86f0e0ff96d4000000000000000000000000000000000000d72223ffea892ba000000000000000000000000000000000000d779da1a6d32732000000000000000000000000000000000000d7b80578da2fd3500d576012e7df5af900d5481efe4d0490c00d5f32ade3b677c200d5b60ab3401727500d74ca5818970c5200d72275dc40f4a6400d7b9cb99b17cd1500d77beac4c9eb49800d91e7919e16103b00d7c7535e54f997600d91e8a5c494306c00d3108cc1ded1677⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨145,65538,0xd79f6ec99268fbc00d756d1e615a02dd00d7c42c6b879476e00d77237438f5bd3600d7d95716e6520b700d7788c1b6f10ad500d7cc581d736d66a00d7552966e73582200d76a3e765be7a6100d57a80cb60b159000d37aac4a628ce5400cf9206ee152c59e⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,68951,0xd5f1a643885f3e300d5f84fcd8bc939700d5fcaff3c4d578f00d52f98b3891887100d547b7ba1d240ac00d555762c22b447400cf7adb2b64eacfb00d1954e7d075daab00d3053cc9e36e94600db87f0ac8b213cd00d7571e23ecb97a200db6ab19912b5dd100d738c16c9d989af00db385ce3c7601af00d5ffab1a39bde4200d9de41dcf429cc600d55e2eda083858200d917000cd19309000d32917691f7397800d382eaaa09a602f00c9941b93502e3e800d5ee6a5b177c4e700d5f513e51ae649a00d5f9740b53f289200d52d23beda5ccd300d54542c56e6850e00d553013773f88d600cf6f5bdddf1206700d18f8ed6447146100d3025cf681f862100d913c4c4835d1a300d75516b00b6a5a900d7ffe21e880f83e00d736e0bcfcee73700d7ba0cc1bb87a8b00d5fc6f31c8daf4400d753af5095fc10700d55bb9e5597c9e400d58cabe8ce102b700d3263795bdfd65300cffc59946e3fd2600c97b3cddd7f3704⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨623,76104,0xd3f12867fe5e4af00d3f82ec417069640000000000000000000d307d82f6c53f3800d31c0f3dc5593960000000000000000000cd143f0a3fb86b600cf0cbc07a22fdf200db01d595d07459c00d5b3f5e739d53c600d9ae0ae7357ea8a00d5644335138b88200d9488ca27cddee100d3fd064211171c300d7b75b7a3b1270000d329544c9bbd4ac00d5acae8595fdb9d00cf75091ca1ddc4400cf0edcc6635b53d00c5e3bbed0558e750000000000000000000d3e9c088b05b72800d3f0bd522f7997d0000000000000000000d30299a1093081500d316b77926d2e940000000000000000000cbfd28c755c5b4a00cf01040ec1896f000d76d43edfec78f000d5ae7da7004161900d731c45ba2e125000d55f92a89d2367a00d5d48c0ac1cb0ae00d3f58e4a95c64e400d53aa19972fda5100d323ec885d6d15600d333d12a515fdef00cf68c66e0f8aa3b00cb7742fbc5190e100c5851fe4ead221b⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨491,81288,0xd1a0cc037ae983c000000000000000000000000000000000000cf928799b68e559000000000000000000000000000000000000c9d0bde94fba70800d9043dde80ed1d500d3ad7996d84dd4100d794f575f64a4bc00d346041921ab1f300d71c528f1bc379c00d1a61bc9510cb5a00d556355a059dec000cfae7738690537d00d31dd1729fb078800cb95c62d09d037c00cb49b3c1e6c951800c1e751a14e499fc000000000000000000000000000000000000d19558d12fa1f59000000000000000000000000000000000000cf83432090aa1f5000000000000000000000000000000000000c99a01ab4d3242700d572575623e0ec100d3a4467558c816e00d5216cf7c23d3b500d33e6b6e7d7b55e00d397c527a5ac43d00d19a97c105cf08500d1ed753f310180500cf9edc5895ad90900cf9e44117309d3a00cb775d89ad7c0c600c7cd5937aa1a7ff00c18402df84d88b6⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨425,85506,0xd33a3b1bfd0ae6400d158291249e720300d1d1c031c7368e800cfeadd2f1befa2a00d13248065be1a8700cf21da5b231557300cf524b8488068a200cbff234b48cf66b00cbeb1ea00acf73800c7471f717a65ba700c50801689b87f2a00bd49d07eaae015b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨292,89310,0xcb57e94d3c3668b00cb622b07d327a1700cb68e788c030e5600c7c35d6857201a800c905d24bff7003100c91a69ba776232e7ec108a9c9469758600c335944daa991a600c39ad7ade33a62a00d33750b099630b900cdeef734687c69800d1b3bfce97fe95600cd4e6b6a8d9b7ce00d109b56826ed9fb00cb6d7e6d4c65ea300cf079dc67572d1700c9277aca305923f00cb404402876c34f00c3d8d100435167800c321dd767b2fe8100b9e64397cb2add800cb58c26958cfd0000cb630423efc108e00cb69c0a4dcca4cb00c7c4f3fb4eafe5300c9069d957b37e8700c91b3503f32a1837ec10d8a326660bb100c3372ff5f93491100c39c735631d5d9500d18fa98f837f99200cdf00031b61222300d119661cfdb50b100cd4f20eafc9896800cf58f0337c22f2100cb6e578968ff51900cd59ada3722d94a00c9284613ac2109600c9ad82988f0fb8100c3da6ca891ecde400c180ce84d1c628900b9eb15dc4edae57⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨402,92103,0xc7a6461c1adca8900c7b223be99af1ac0000000000000000000c51f63b49fac57c00c549970a03eba620000000000000000000bdc521d02d82a7a00bfaefc5844b7e5100cf96c08461425db00cb3f56201bcaf1500cf1424958f9fa6400c9a227e89f265aa00cd46d9b18430d1300c7ba653d20bd30d00cb41150eb9b135200c565b18144ee90f00c7a57e206e59e9f00c12dcc6d60fb7a100bf9944eb134c2db00b748831bb3872600000000000000000000c7a80f6b288826400c7b3f212f09037a0000000000000000000c52097bdf6e979d00c54adb5f8bf97330000000000000000000bdc1319baeeea6500bfafe653f917b2700cf05a8e97e5cd3700cb40acf3c9d85c600cd6576db101ef6b00c9a3e47eb4eb0dd00cba8f9480b1828a00c7bc36fd1fbd83d00c9a4b886e54e02600c567002e52c57b700c71797cf6e1415700c12e68382ca9acc00bf11ab3b473e2f300b733c35145b5f69⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨465,93280,0xc5072c987b0026b000000000000000000000000000000000000c183b11a6802843000000000000000000000000000000000000bb860693e0a23f000cbf88ed3c604aa700c78a0f6f603e2d300cb52dba415ae50d00c5feed5e551b1b300c98e4babe33657800c50cdb80bac1c9c00c7883b4b20fb0f300c1b09c2d19aec8d00c505a230bdde91e00bd4bb04df4481f800bbff32dbb8302e800b37a3a52ec16ecc000000000000000000000000000000000000c50deb7135ccdd5000000000000000000000000000000000000c18f581b2432bbd000000000000000000000000000000000000bb999e455e038ec00cf1d5a86b4d553700c7937b88de1913b00cd7f488fc8c5fb500c7058ea761ea0dd00cbc283779c3027500c5139ef2f6c3b5300c9bba7912a7df9600c1bc5e8cfcc52f900c727ef4441c310000bd56ed050ba14b500bf211bfb5342ffc00b36fca2611e26fc⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨963,93707,0xcb5bfac7f1c721500c3f5569b4b851aa00c9d120a0220689d00c343d48fbd7dc4e00c90f6540115da2500c15304a0fcf26f800c706f71ec33998c00bf0909f02dea63000c34ec3dbe7bfacd00b9684c8fbd72be600bb4628493b25f5100afc12c947c5abf3⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨594,99333,0xbdb171695ff80d800bdbf08c45b6b6ef00bdc7f5e87b19f3900bb0ca3892d462b700bb355e66f60580500bb4c937d06ae0ad00b3768e962bfd78400b57b444f28c1bf200b5ef89b6756675800c71a7be7c8a802c00c183d7f855ecd4d00c563c9f2d93c26400bfd6e552cc0e08a00c3860b7c8a5504900bdce0ac26c07af600c1611768a66a71a00bb5b4d7d17aeacd00bd9fc0e56bc77ed00b71b59319678b8000b5b41b55e852a2800ad501ac3a16295a⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨320,100451,0xbb0eb7136c7a20b00bb1651bb0c0c82c0000000000000000000b7647a1966b60d900b7952f0cb7999a20000000000000000000b126f28eeddc3ae00b30a8748541672b00c36390cf5e06eed00bddeff46928e4e600c1bbb7f7ade2f3c00bd209c0797bb61b00bfe57afeac9e79700bb1b9d1bc8cc2da00bdbfe11db60bec100b7b5958742ba06e00bb1dba0ae62a9f100b36fde79155c20000b32557073c11d8900a99a98fa6059efe⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨376,100607,0xb75cda4813591de000000000000000000000000000000000000b3ef5659a8fe6bd000000000000000000000000000000000000adf4f3f0f1fbe3700bfbe11560baf73200bb29f3a0891912400bf166c669a246b700b967bf6a8ff5ac400bd322638375a6f600b764237018b432800bb1d17c11326d1d00b51238820470bc200b76e4eec1a8165b00af9c9a6c11535aa00af688cc4351579900a5cf908e287464c⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨454,100846,0xbd1c0b109bc903000b777aa9bf6386f600bb6174f9c25b71500b5c3e72cd89322d00b98225f14c07fed00b3baec05c05e50200b760ca68d5d86b900b146186fa22a91100b3acdc836399db600ab9dad2aa7a105d00ab9cc3041792e3000a1d2a80cc15fe52⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨314,101979,0xaff6c24687d70ec00b1033750b8c035300b1085cea552381800ad2edc03553114b00ad5cf8aa5be6ba900ad773ecb9e0d35a7ea58a096ccdc0cc800a798899275eb36300a90c4c039a145a800b96b2327bf4f56300b3d8e2537a64f6900b7bd9ba9ac5d98200b317ce90f035ef400b5dc50c1e36a2ec00b10bde9662dccfa00b3a436eb94e1c0e00ad87eaf4cbed1b500afdf8f8be49839400a9337b95000c01a00a7e70fe96603b6a009f597eb1a4d5fbe⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨289,102898,0xad3937eb59e491800ad42056a4845f170000000000000000000a990de2755f11b700a9c7e885cb8052a0000000000000000000a347a2aed7194bd00a52274d46b4c97a00b5c4331af57c0b400b1232077fc8efdb00b51372223f9f58500af566f326da891a00b3260984abdcb5400ad48264e123996a00b10846ddbd7e2bf00a9ec8663a80448d00ad474d9cb83b04b00a59134542c4a9df00a54d2216222f600009bc186a2f7c7eb2⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨351,103006,0xa992bf046901ee3000000000000000000000000000000000000a716b2c7de81188000000000000000000000000000000000000a118b363ee8e66a00b31a8ae6e2d7db200ad691cee75c12c400b158775830d8a6a00aba9ba64959714000af71b2bb4bf8b9b00a99b2d7d87d8c3c00ad4fcac4127700700a734a73979a888b00a9a4b0ad1a7003600a1c6771b7606de600a19fd7ac07ead9a00990194e69b9b562⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103184,0xaf6688a9681c00000a9c60d3f286d18600adb410a5319d23d00a90ae6bf8b2662800abd194531d336b300a5ff4a52601f1be00a99fdcf2bc76bc800a3704e69b06c6e100a5efab00423f1d0009dd207aa0a5cdfc009de0fdaa9e93ebf0093e92590e6a5466⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103886,0xa325c4606e80de500a32e6d7a3e1baa400a334350f23c1bea009f6444c11697cda009f9680502a139b8009fb2e616682b6210097c4fec7c2210ed0099ef015c21ce644009b3ac424301771800abc2383cb8b1b3500a71c4dbeef4034d00ab0f40a8f357e2e00a54a634da95d41000a91d3bdad3d930a00a33808e26a58ddb00a5f04b8963ad05d009fc4bec98ae3a8e00a31a72997df68a3009b656d81704f0db009b0931453eea4ef00916cb15d6cdb665⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104157,0x9f70ef1998e3c01009f7adb638cf92bb00000000000000000009bde0356f9965e5009d0db4f7a6c347100000000000000000009581b0f2685e782009764e55dc865c0400a9136f472d6afbe00a35b7b87d0d240600a74bc0f5031315000a1944a0d4fee65300a55f31727f4e52d009f81a8c9227962200a339fed9c783340009d21cdee633c4c7009f865923e25ef110097dfe3b2bbc180b009771fbc8d74a7b1008de73e3a2d3a2a1⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103601,0x9bcbf139125f575000000000000000000000000000000000000993cb82cd947d440000000000000000000000000000000000009310948d8f48e5a00a54a1fa1612b1b5009fa0bcc8ce0361a00a38fae9e200ec86009de809f5a5296d400a1aa9e927dc045f009bd56536ea941b0009f81895120b6ce000995e90fa06cc2b3009bdedfb6a3deb5d0093f228e0cd982c7009341adf4edd3d640085e865e2e64a555⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103500,0xa1814b22ce59093009be6051b6f1cf45009fd1d589847fa89009b1bd087d7602eb009decef34c4b19ea00990c5c1b3f73b40009bb0bcdc8d41744009574fb1a57e55e00097e5c785061a49a008f543cdab41c611008b59ab07ad9e324007f4bf9d6d818605⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104794,0x9502838797126ad00950eebeacb56d01009515f265e8a2e8b008ff6ecc15fe5bdb00913b009359bbd7d00915a48bad40776f0085bb8cf09b31436008b03f150f9026d3008b62c99016734e1009db807e8d6d67c9009914148ab222e72009d0511a8897e9c900973ada9230aaaf5009b09dc3d225f80f00951abbd8b3b66ea0097b16b65af9e9a700916e0be55554936009398b2e671057b5008b9adbe38ed2d2b008334b841518454600000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106768,0x910bcde55e0083400911742d5a0da06100000000000000000008d060bc1578a0b1008d45be2d45711950000000000000000000814e19e01ff1ed600870c0b7382e31770099dab44151f792500952781969d0fe84009913fcf0b8027790093499081d40ea5e0097126941b83950c00911edee4ea05c4f0093b9cc3a5172852008d6d0b04e82f215008fbd1da7259eaa60087a823e010a8bdd0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108059,0x8d166ddb3b237180000000000000000000000000000000000008925df39990a0da0000000000000000000000000000000000007d5883bc4d11d420095ebdf370178ef5009130a2a3c540e8b00951a96fede224b5008f4f983c06fd0c00093158d96dd50b42008d1fbe7e10ba510008fbafa68cf8abbf008961daf1ef40809008bbe4d831a6719800834070fa858ef130000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109092,0x91f0772db5bec04008d323be362cc82d009119f21c6503277008b4cc479fe7f856008f0f691ee36969c008914bd5d695444a008b9e69ce1624e4c00852df1b80de5bb300876d0cb7d04539300799bdbfa234f0d10000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 18834841267479212640547788856564208552732047757290059910472211999

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
