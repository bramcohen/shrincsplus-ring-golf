import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N29

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,29,27⟩
def factors := Factors.ofNum 5476 10506 6188

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d549f515adbeea800d549f515adbeea800d549f515adbeea800d749f515adbeea800d749f515adbeea800d749f515adbeea800d949f515adbeea800d949f515adbeea800d949f515adbeea800d19c725b192ea5300d149f515adbeea800d39c725b192ea5300d349f515adbeea800d59c725b192ea5300d549f515adbeea800d79c725b192ea5300d749f515adbeea800d99c725b192ea5300d949f515adbeea800db9c725b192ea5300d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨688,65538,0xd5be28b3ebb81a100d5bee717602433a0000000000000000000d71fc05da6ee22b00d7225469abe4dbd0000000000000000000d73a88d8cae466f00d74e58ae47aaaa000d9040881ed7328b00d3f98a06589fd9b00d95b14183a6cf3e00d551833e66fe8fe00d9ce8cdae17688100d5bf68cd3d5a56d00db32fe554d8e9d900d723f7414182afe00db8e11a41b7fbca00d75a78af73c43a200db9a2134e824afc00cf97692df047e380000000000000000000d91c195a38a926e00d91c936faec89830000000000000000000d96e45a279961ca00d971942023b3c6f0000000000000000000d98f906239b209d00d9a8f8dcb4470da00d76bd5344134a4800d74219586898e0b00d7e59561b1f66c800d7adf96c99d68bf00d9436c4afcf9f6600d91ce69c74e9d7200d9acb5736ef238100d973ad473ec4c0000db14026ce81163d00d9b885a8352596500db0866878105c6300d1b625a6e63ba19⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨855,65538,0xd712db02cc8cd96000000000000000000000000000000000000d5dd7f8cd306ae1000000000000000000000000000000000000d3822c5b6ea3c3e00db1602ff337588400d5fec6431d4b08000db2cbeb92d8604600d7124a5a261d89a00db3759e03a86c9200d713c565f339a1500db27c97a29d831c00d5e5be43daaa80700d9b51048dc506dc00d3d3d1b0c72b07700d3ac18354d8bb8e00cb5b2806d9db0c2000000000000000000000000000000000000d95e0251f8a173d000000000000000000000000000000000000d92fc78b429f899000000000000000000000000000000000000d5e7e5df67f3b4300d989bf8247fc39600d9457005e7cfd3800d9aa94a228a8b6d00d95d6fb71aba05c00d9ba6795fdb6e8300d95f2eea412aea000d9a57ea0f0263e600d9351102501dade00d9372129266f3d900d7284d9c360656900d3202e1d7dd681e00cdac85c7704bb94⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨544,69814,0xd986d0234378a2b00d930331f42f286e00d9653a23b4bb75800d9104dd28f5dd3a00d92ce12cf56c24900d7aed0a30a0a53f00d7ba0e7e5a548f400d7122855249eda200d5ccc20cedffeec00d3519a0cd9072c700cf00cde0dca081d00c90cbc96ba26f1d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨430,77954,0xd56226ab9c57a6c00d569c602a98658300d56ec798401402500d33878d8b3945bd00d35f3d58e71a22e00d375543142de99f38cb3255cfd69f32e00cf0a92effe445fd00cf7314bbb9c568600dba1351835f04a300d75dbdbda21db1700db515830f437e0a00d713d5a6161c11900d9eaba973165dcd00d57230bac39e80600d92e25993c330f400d383588dec31c1d00d5f7a4544d5c9cc00cfb30a476d5b17a00cd5f661bebbbac000c50ab8d892c694c00d5632cfa93a181200d56acc51a0d032900d56fcde7375ddcc00d339ba4af65093500d3607ecb29d65a500d37695a3859ad1538cb3fd6f017596db00cf0c994017e846e00cf751b0bd3694f700db2cc6c11694e3400d75e96860a63a8f00d9e8a1e7a5945f300d7148764732b1d200d964d17adfa25f900d5733709bae85ac00d7ba5182761fa6b00d3849a002eedf9500d5743b5126d931a00cfb5109786fefeb00cbf122daa622ba100c50dfabe89f191b⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨662,83728,0xd30409fc0c5db3a00d3099679bbfb5ec0000000000000000000cfac7640059578e00cfdf5fb3eb6e3230000000000000000000c7c37fa534c848a00cb3b02a932fb4b200d9722c9fc91845a00d52e01541ece78c00d91610e18a194c500d3b9076f5f279ff00d7746e1a3b4e91000d30d6e961e9961500d5a6462f4ec3e0c00d1008cfde075c9100d346fd9d95b0dad00cbe32cbffccdc4c00c985833783b429b00c12523aff8363070000000000000000000d305a0101f94bd300d30b2f963d6bb550000000000000000000cfafce16e61006e00cfe2d1500bd1eac0000000000000000000c7d4f7031d5e38300cb3f2595fe53bbd00d90c3377158565d00d52f92b751f509a00d794f77b7d9617700d3bb6dac5e79bfb00d71032df3060ee400d30f09c39a2291500d536800c32ae0a700d1024df9210bfc500d1e484bed95691500cbe7b161ada3d6a00c92051575e1a36000c127a138458b08e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨704,87406,0xcf5f433f3e2a611000000000000000000000000000000000000cd1939a07bb70c5000000000000000000000000000000000000c568db3b50ae64900d716eacef4dc3df00d1bf79eef1e876b00d590a89790ba4de00d137952d37f6efd00d3fcb1aa1cebce300cf65905423cc34f00d30e515145c575600cd36665a195d9b700cf79a8c4b64adcf00c7adc5677844dce00c5ab0686c074eb300bd02d6a3793fd9c000000000000000000000000000000000000cf62a05ee6cc8e2000000000000000000000000000000000000cd1c7d7a077ad7f000000000000000000000000000000000000c576022ea29c53600d595638c156bff400d1c330bed29eb2800d524bd4f3b9785600d13a4b4f175ec3b00d3751867c19c50b00cf68f50e0b3664200d18f21b44ffc1e900cd39c938edba2bb00cf195a269d7ae1400c7b4e920d3643e800c53fe296cf24ef200bd0711d28d6a36a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨771,90292,0xd313397712a8c0800cf2eafb8977637300d17f7db92fc56b700cd95080bfd3b8f500cfd0e190ec9c20c00cbb43323ac6492700cdccec82978952200c94ea20a08ad36900cb16f155fd4895c00c31e14d8a5e0a7200c127ae0243e630e00b75e4f8d68aede9⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨654,93318,0xc7b8de006172dd700c7c84d761ab85db00c7d270aacaedf1d00c3e4b250fb32a9800c521aade548392a00c53ca11868b116700bb55164c379c02500bde626db7aeaee700bf4ba269bce44f300cfd8c7e274656e500cb714e77206beb300cf3af275379679f00c9d85358716272400cd66a6a9598daaf00c7d958c374a47ac00cb423d09fc96dbf00c54dbd0042a08f000c73df1595fec28b00bf81d53e80c2f8200bd42828aaac623400b3c02f49f66cc2d00c7bc99d6e850f6900c7cc094ca19676c00c7d62c8151cc0ad00c3eb0e6fb7426b100c524d8edb28b73600c53fcf27c6b8f7438bb71cea3087d0e400bdef9ad4290457600bf505c6613f103b00cfdfbec840f771700cb73c75177bf5db00cf41c84299bacbd00c9db9c2a488efff00cd709c511cac34400c7dd1499fb8293d00cb4f5702a1edcc700c550eb0fa0a86fd00c7569323dffbbc200bf868f3ad7cfaca00bd55f322aeb012000b3cbf2ca6921b88⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨595,95938,0xc3d1e5fdfe4794a00c3e1fb5af3c71bb0000000000000000000c1047af341f052700c137799323fca280000000000000000000b7fd9f604a17d0400bb2b3c7e09e0e9000cd0a015d9b5bad400c79acdc5c38534900cb587eb99e485e900c5fdcd017f8c55f00c97c9df8fe08ba500c3ed32a9eae3fef00c751dac4de3dc4900c15991858bdbb1a00c36ff3ff3f4386c00bbbcfa1028aab0700b98a09188afb14800b1048ae2f0006600000000000000000000c3e310fad28482000c3f33c7252fbc950000000000000000000c112b94a40f5a7800c145f92d9d2b1ac0000000000000000038b94b4971a3b3ff500bb4592dd858057c00cfda258f29fbd9500c7a6ef069613fac00cf3306b11df92fb00c706c6ce8432ea000cd53382a712777400c3fe82d06ab217e00cb2d1ba184b1bcb00c1683a89fc50cd700c747eecd743a06900bbd834877d263ec00bd5f2dab479d55700b12a745e75754c5⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1306,97241,0xbff5220bea6bac7000000000000000000000000000000000000bd340288b1cf657000000000000000000000000000000000000b58ae5a524e6d5b00c91cc1cda44b22400c3b543115430f9200c76c59db2e3933a00c30c34a309c6a9700c58f0254bdd084000c1016e5cc0bf40b00c363465f5749fb700bd65df76cec5ae400bf911a0b3ac30f400b79f5691201705500b59fa52f292881c00abe8d7190cbf98a000000000000000000000000000000000000c10c3d227e321f2000000000000000000000000000000000000bd5302c39724233000000000000000000000000000000000000b7105352e301b5400cbfb9232dce92c800c3cdc59da67ff8100cb44b8f53f6a2b100c31c45b2426046f00c9639c6bd64b5e300c113417c39c50fa00c73ca22fe8a387900bd85c80d2a33a3300c36579de1216e8100b7e3ff0f16e876300b972700fd00681e00ad5548406327a72⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1513,97786,0xc90a73a86d1f4b900bff2d7990be312300c752f900b50b77700bf32532f94144c200c5703eb1ad8dce700bd27506f2c28bdb00c3422a34078263f00b993d5e1ee7e18300bf58d1456ef321600b3ac0f24516be8c00b5591143ff7fb5700a92ef2ef9fa32aa⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨889,121377,0xbb2d0d40a72604100bb39897983ffb6800bb41bca974d893e00b70a930c4ae538600b73d9b7629c8c6600b75aaf62dd0862838ad6f489e15564f300afe3661c4c5161b00b14a469d0c3ac2c00c587d608a198b5a00bfbc1d6a447203f00c391a07f2a0aa6400bdb29fe6a466c4e00c15bbed2efe937c00bb4752d2fc8e06900bde354f7f0c891a00b76d2308a8237f100b99356bbd54ad6400b1807c3e69fbf5a00af7c7d5c24b192a00a564ff05ccb34a4⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨279,118132,0xb72f032293f769700b73abcadc47fa2e0000000000000000000b320e44ea0b9a5100b3584e54a75a65b0000000000000000000a9e15d4c3f38c6c00ad1f5f0c52630ef00c16bed95645746700bb98bf65766a40f00bf7f37d0019afcc00b99bc45a0d076de00bd57c99ed370d8a00b742ef23821733a00b9f9349116f7a1100b37d5710924e81a00b5db5f12ece4fb200adb0df5a9a4767b00ab8a17d2f0cd01c00a180d23de08e76b⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨310,116103,0xb341ece55b5552e000000000000000000000000000000000000af54ae939fc0627000000000000000000000000000000000000a764227c4d0cb8900bd62b52a2ccc9e100b78ebcd65ea9ed800bb7caed029a86ab00b59a63f52d48e7700b95e641bcad71db00b34b5b5cbec72ef00b709404d0a2aa3c00af8b29d00da444400b3020c2d06f024f00a985357f7c0127100a7a38501de029ef009d58ebdb8d3e3ff⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨342,115141,0xb96982e415f324400b394d6ff44ee88d00b786df0461cef7200b1a3afe55e5b54000b5695a01c95cd8600af52e117ab4269200b30de9d399e741c00ab7cbaa6de4789200adea909ae62b87500a506b1b5b6027e100a37f0decec28cd60097d3cc269a1c008⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨299,115854,0xab34a817414813e00ab40a5f0d7c457700ab4886216442aa300a70d9a80f5f795c00a74370e4decdca800a7621de976f5e31389d29e07721ea0b3009fb4fb98f53a95d00a12bcf6c30ebd9f00b5766b7ed6e532200af9ecd184ec99c700b390adef96f8fd600ada81d677cd06d600b16a3dbb168d84700ab4de3bf37442ec00af01e5ac768171a00a7759527d307ecc00a99a5b23a85b3d300a15d93fb500a263009f3e4a4ed2cf48a00953517e2224f3a6⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨247,116893,0xa737ba5ad2ebb1800a74370b59c3b7c80000000000000000000a31b2ce4c79264900a354b407c145b81000000000000000000099b17e70e43e925009d07a0d7780405200b17be43a09e973f00aba0462122cda2200af9354f191cbd6c00a9a6884a027f8ef00ad6b5faab7a714800a74b9ee1579d04e00ab075865f0e1e7e00a37b2e72b8de0fb00a5d50f635195955009d8c90e7455b4f3009b76d482edf2e60009160a40fb7cc7a1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨276,117169,0xa346936b46235210000000000000000000000000000000000009f48d0fd6f7e87600000000000000000000000000000000000097496be273267b800ad808354e44138b00a7a26eebe2ccad000ab980465d849c0800a5a92ad60a8160400a9715db2e0a016600a35023c5675b46c00a70fb97c6272600009f808644c6666f900a1f8879c8f35eef0099684f7a88c3c8200979701c7f1b0119008d4150c8c8a7bf6⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,117308,0xa98928d069bfa6300a3a8d033a8e2cb400a7a096bb100236000a1aefdfb60683ac00a577e1406d8be1a009f527481f0015c100a3105d119569c82009b6da79ffec5b40009dde57e2bf7aaf10093eada577662a6f0093685959088f7ef0087b07494cb2f884⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,118100,0x9b340ffe6764f5c009b3f87450e61fa6009b472e2018c056800970d058a23414ae00973ee48511bc67800975b15f5215f09a008d46c33a1e4eb66008fbe30e483679c3009125f11901fcd2000a58f33d6e21f6d8009fae207fb59178b00a3a2bf42a2ea16a009daea1e8a3d5f7800a172bccf954980d009b4c3f5746ebf5d009f021efc5fa0f3c00976ccdc4290bc68009995c58ae429bf1009152e02f7a8550c008f2a0bad017b9b000852ac255d27648b⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,118559,0x9736d29fe28935600974226dcc3adbfa0000000000000000000931d7f79f9b6f04009353ff9bb20cfb6000000000000000000089cb0c4ba8b69eb008d14d1464f65f8100a18a30f962b2e2a009ba80485cb11cfd009f9cb674caec19b0099a85a4c4d0cfeb009d6f456bcdac705009749f5c8efe32b6009b0764e82798750009377d86fc747de60095d52c4d31b19d3008d8f8e093b080a8008b6ab479ceca777008162b0035c97790⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,118057,0x934096e9ccb796d0000000000000000000000000000000000008f437b2c5a7664c000000000000000000000000000000000000871e4b35b28049f009d8237ac7b9779f00979f8df2b149e1e009b96694c61c786a0095a2c5fc57403d500996d93bbc84ed5e009349bf52865386600970bafbf2020cfe008f78ea4a8abcc600091f0f095902d43b0089604478595130d0085f780735fbe86300771e8f7587b98cc⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117648,0x9979017a40cac88009395bdc0f787bcf00978da05cae9eb26009199b12619d1f6900956543e7a0abbf1008f40636e043aa990093013e8691e06b9008b556eb5dc77154008db931f71d87fa3008355853b553f022007be1531c1da7fb6006daac1af20c8d81⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118526,0x8b06ae1f2b0c8f1008b157e55e7a984c008b1de17fd41ba4700858420cde4a72820085f8757684e3f6f008718dd8511fcd870079a9f84b3b6c47a007f02841b16103ed007f61b7e411ba98300956d2752c602d13008f87b74755eb82800937c4a692d0f7eb008d84bfd4e8cb02400914b3e4eb16f513008b2398887d396fd008dbd79bbe543f2d00872af4c23a91952008935599cbbb87d1007f9a00557df2e3c0071c5233d211bc7900000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120060,0x85df356c387f48f0085f82a7607312c00000000000000000000815df83ecbf50400081cc8bc77ff755900000000000000000007540dbcc5177f72007b0a92db894f5cd0091545b4497db41f008b6b15430bd5d80008f5d9e272fe1d90008962e6c83fc3d75008d2bd214086f08f00870459c1eb30810008992b5a59b1560e00830857276329168008534db5e77570d9007ba6dcb4ebe28c50000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121016,0x81bd68ec3a9917d0000000000000000000000000000000000007d689e8f93c5933000000000000000000000000000000000000714adbfe61a8984008d352d2b9f49a12008748aea1cc488c3008b3b3a3fcf5ff5d00853ee2b86f7700200890ca1aa5addafb0081cfd94b05e7da9008569aea8b804e64007dcb3499a6ba3d60081233a6fce3d63c00773eaec50040d1a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,121689,0x8914ac2b348751b00832569d9f95a43b00871838aed09b5b300811a6fc83925b4c0083d8067dc78b070007d92a7f421a8de2008134e0a8de126c7007963e0c22a971e1007bcab54d28469ad006d8b88e5dfb9f130000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 72128690535582365636059348438370205813463208929878247815320627

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N29
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
