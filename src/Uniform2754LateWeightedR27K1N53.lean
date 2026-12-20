import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N53

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,53,27⟩
def factors := Factors.ofNum 4808 7882 5322

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d3ef17d3d22a03d00d3ef17d3d22a03d00d3ef17d3d22a03d00d5ef17d3d22a03d00d5ef17d3d22a03d00d5ef17d3d22a03d00d7ef17d3d22a03d00d7ef17d3d22a03d00d7ef17d3d22a03d00d1356ee4635a42600cfef17d3d22a03d00d3356ee4635a42600d1ef17d3d22a03d00d5356ee4635a42600d3ef17d3d22a03d00d7356ee4635a42600d5ef17d3d22a03d00d9356ee4635a42600d7ef17d3d22a03d00db356ee4635a42600d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨228,65538,0xd5cc7d65014e17f00d5cd3bc875ba3180000000000000000000d729a3b36cd7f0d00d72c37bf71cea9f0000000000000000000d749213fd05c29800d75cf1154d226ca00d90c46261d56b4d00d504bb0680b9d2a00d96614606e348d900d55c265e480985400d9dd5c64430036500d5cdbd7e52f054b00db3d3192f7c0f5c00d72dda97076c7e100db9d0d381b9724100d7691116793bfcc00dbb3d62dcc3bd7900d19619c7d8166ae0000000000000000000d7b54f85eb79f0e00d7b606b4fc6e3340000000000000000000d91a76c345827e200d91cf1d516092120000000000000000000d9375b36160f63e00d94a6b1e2eace6500d7199cc5557c82200d5ef83b08e91f3400d777d9b35dd8d7b00d74abf1a30784cf00d7f4d58b1c6c20100d7b6838247d55a000d94c570889cb38c00d91e84d3232d8c400d9addf3150e981600d95615a94f6b3ec00d9a7b5930175d5100d34ce8ba5f2fd13⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨295,65538,0xd72a6c9da603640000000000000000000000000000000000000d7090a53934d71b000000000000000000000000000000000000d3ef96ce398d66800db29d2461aa497f00d711ba13ccb1dca00db434f9fee77e1f00d7272eb33de5f1f00db510371935e20d00d72b5e3a63f340a00db44f5746f991f600d70d49e0d7fc7e900d9f704db92c428800d521fe3dfda171d00d5d5652d9d72abe00cdfca7e5360448e000000000000000000000000000000000000d91b5edbcb9561b000000000000000000000000000000000000d7f6c2062748721000000000000000000000000000000000000d5d17bce3a91d7500d93c68361623ba900d9041d6dc947c5400d957f695473939300d918701665c39b400d9671de3cc84fdc00d91c4753eb153ab00d95b240372c547100d7feeed15f93cc300d90c4307d2e744700d71157f17c8163200d3dbb61a501a9aa00cfd296f656884d1⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨344,69188,0xd949c7e2231598e00d900cf2a9bac5b100d9312d6710819a500d7d280556b6897200d9067945e8fbdb500d77b40bc078f4a100d790fcf518b4a3900d5fff643e693f3000d5cba81d71b67d900d38282fc2ad47f000d1199b90ac4490300cb69c044be45809⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨346,76555,0xd55e25bb0ca03dd00d564db8642717ff00d56943b8e75086e00d3581cf1db6eb8f00d37c4f74430430100d390ef6280de6af00cd0c5b2b8b5df6e00cf629fcf9e90aff00cfda458d06db0fe00db7bde91cf0b71800d7407f896dc15a900db3a2fa009c465000d703635cd60e2d300d9d967bf78ac58a00d56c445b1c848e900d934f6a75cae40700d39e05d6e4bb57400d722135d1c0423b00d111bf9a7218c5700cfa3248b805ee2f00c72c64132743ddb00d55decfc6b4a33b00d564a2c7a11b75e00d5690afa45fa7cd00d357d3f29fc02fb00d37c06750755a6d00d390a663452fe1a00cd0b4f692d94c6b00cf6219ee6fac17e00cfd9bfabd7f677c00d99a6583489e84900d74051d0b4002d500d954cdc741f948500d7033dab8a557a100d901991ef84dfa000d56c0b9c7b2e84800d751fb25398b37200d39dbcd7a90cce000d53efef5fc1b53e00d1117ca9daa679700cdb179c38b023c100c72af5c9292d8e3⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨505,81745,0xd3204ba48fca3cc00d3259fbc3d6eb940000000000000000000d107fbd61b1ed6e00d121d9cad047cf50000000000000000000c9b641d2894018f00cbd3a03ad7af60c00d97414679a3df8600d5324fd6bc5bc3200d91f970693f139a00d3cde8d9411215c00d7915fe59e8e67800d3294f77767d20e00d5e30ec69f524db00d132eda67385f1a00d39d565fcc6466d00cd4ebc4e71236d100cbae0de5e554d9800c373ca35720a90f0000000000000000000d31fba7ed3fa26f00d3250dee8aee83b0000000000000000000d1070d1be19349e00d120e82381afe870000000000000000000c9ac40bc5b2706000cbce76730790dfd00d793d01c17d67d600d531eb7bbd7a3c100d739837a5c26a2e00d3cd3bfbb6341ea00d5b6ef3e94a6c0500d328bd37554513300d5097794a7aa1c000d131fa23cdb4e5000d1c89362e4dc96e00cd4c1acc2262a4d00c9cedfa2409425900c3489317cddc03e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨531,85241,0xcfaf985f9ad95f3000000000000000000000000000000000000cd7c4555c55efdf000000000000000000000000000000000000c779d344497e22900d7372ac427648d000d1f826839272c4200d5cc4a77beb2c0500d16ab47c06f04c300d53063213f7932400cfb641043320de100d3566ee2694de2700cd9c4591731f09700d1079f850700deb00c95dc0dbc36460b00c907c329e42f52600bf7c876ce16b884000000000000000000000000000000000000cfad74f6e03deae000000000000000000000000000000000000cd78d939bdd99b2000000000000000000000000000000000000c768e5a6d410ace00d552b06feeb908700d1f6bd78007dba300d3f773968ac210300d169731c6a756b300d34e11d2eb0d98200cfb41b0f556103f00d179ff24fd8f4e000cd98cb3688eeb2700cf24ed473c9afa100c954ba1729c2bac00c71bfef9f24c0f400bf4b91ccfb5fd9b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨505,88134,0xd1fcecbb038aece00cf72d3e6fd91d5500d16cdbb49d76e2400cdffa153377872600cfccfcf6990c88a00cd219715e8bb64f00cde608da193b61b00c9e5763a9edfe1700cb4c2814d6a281b00c5239c816b2557300c33fe23b5e5821b00bb291521ef38d0e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨391,91057,0xc94847db4732c4000c952873479f33e500c95942252be56d000c59f958027a322400c5e43b36e9dd85300c705ac3d0c21ae468bdd920616f5db3600c1127788e85749e00c16cbcbf1b47e0100d13ba529a1385ee00cbf208def8f20f900cfb0f7653f7889200cb494a8d336dd3c00cf01a9d4bf2f9eb00c95dd7f90b6950800cbf1566d16a8f6500c712154460f7bca00c92362cfd1824dd00c1a3fbc6c2afded00c10062125d73cfe00b7a08809540f17f00c94af118605cfeb00c9553071931d78f00c95beb62450fa7b00c5a46f8286f6a9300c5e9153949310bf00c708193e3bcb71b68bdf4d2d7255141700c1172a5783bbe5300c1716f8db6ac7b500d106459d74be1e700cbf569d2a8f93c100cf6a0010fd7bc0500cb4b9071e69654b00cdb117fb6d6e62900c960813624938b300cba64d5f5c0c9c000c714824590a180000c7fa9b62c8e892a00c1a8ae955e147a200bfb90f131a8ca9f00b7ae633b2c4a310⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨470,93298,0xc58754bb1bccebf00c592d4eca6031c70000000000000000000c302592b486e00a00c329e74fc807b0c0000000000000000000bb819cb5ea2aa2500bd779e3bb88198000cd8924ff671060e00c93315e0732f10300cd0748e01b2216c00c78c3b7cf97903f00cb32633f8e6217600c59ad6b7c897bbc00c9270a5bb11a93100c344430641f7e1e00c578eaad376321c00bf089a8fd8e02a200bd55cf83d3705bb00b50b2cb8fd38ca70000000000000000000c597aadd248a15800c5a33acf9a45bc80000000000000000000c3110555423d1fb00c338c54308cfaf20000000000000000000bbcbd617266ce8200bd988c5288a3a7d00d11f6b74583111400c93e0102eeaec7600cf80f6be2dac47e00c79aa4c5f5ab1ac00cdbffcbddddfccb00c5ab475656cf01000cbaf655531642b200c353409134e6e9d00c9138e51328611200bf1982f9f670ca700bff3c7fb701839100b52803541a7569c⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1032,94149,0xc1dc3f5e2e0eb2e000000000000000000000000000000000000bf563dd1abad5d0000000000000000000000000000000000000b9462f6b99df90b00c9d713836af7c1500c56e91c765a1d1200c93932e0145365c00c3d616841e871a100c76b640a001287400c1e6fb43616cc1800c5603e6494dc80100bf7fc87bfcfd9eb00c1cb8d0c47da31800bb1c658fbdc193300b99efbee7fbe00c00b115142ff6e2f31000000000000000000000000000000000000c301bceffbb4292000000000000000000000000000000000000bf7c6551c5f6ff6000000000000000000000000000000000000b9a952aaa281da000cd5864dc0babb0b00c5877458085158800cbc9f23343b830800c3f7b703071900000cb09aadaef9d8bb00c3073ef563c0da200c901849d387453f00bfa6d2d132f199c00c54ff7d602679c400bb4f1ab3448d5a500bd2f62de9493c0400b18a03fb6038919⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1120,94401,0xc998808ae52acf900c1e15b4e575bd4b00c90ece04587ca1200c1360d867aa7c6f00c738986826ad01400bf4425bc0702d2600c52a91d344007d100bbfdc0ee2b5e88000c1732bbff3206e800b76d4f1206b972000b9407fe00dfb60800adaccca793207c0⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨615,106770,0xbd1254797c7c12400bd1b9b1df4e25f500bd21b2b6da2cf0300b93c2c5de3c2b2a00b96dd55c2d523e300b98a210cdad497168b1979d2bc41866300b39c96dd52f88ad00b510aa4b9adace000c5be0cbdfa5fe9400c11ea9b83871f9f00c50599fec5c262d00bf43ce796d085c900c30a49a71dd666b00bd25d941e6b903a00bfc133e6544d3c000b99c15a2e045b5400bbef37f9922e09e00b53948d84d6adf600b3d0b2b24d9e1c800ab343d23c9042df⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨279,105510,0xb947267a4de3e4900b9510867d145c840000000000000000000b593e63b121c03300b5ce5fc7dbecfcd0000000000000000000af2ddc9bca5a4ba00b114b533b54c86c00c1fbe5e1eff2f9f00bd433b36065598c00c12d985274a03de00bb724a5f9982e9500bf3900e5904e0a400b957ebcc223673e00bd11c91dd5c759200b5f54cd55e26b3400b948e3099bc320e00b1867b06538cf8100b11feb0179ddc2c00a765b95fa3abb75⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨330,104575,0xb5952a87f977be6000000000000000000000000000000000000b30e8f710327fee000000000000000000000000000000000000abe4f648ee5a57300bf2a5757f0c7aa200b97a9ac09beb11600bd65f427c405f0400b7b6d9e531c1bc000bb78d486e04cef000b59e3f01781d54300b94eaebf7b87c3400b32dd33ab6927bc00b594b6ef64a551100ad9cd812f65c92800ad4d8794c27ba0a00a37bb8524f8af3f⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨412,104358,0xbb690ef7a064d6f00b5c6f993809b76b00b9b188471045fee00b507ae047b4026700b7c6c14c38d48da00b1edc80fcb3144600b58c1356475015100af55ee0de2c3de200b1c1b3e52276dba00a981c4585b4418b00a9617d5d247e3dc009f652cb4d40986f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨289,105402,0xaf0ad89aeefc36b00af1395258e655fb00af19520b0e55bc500ab2b37d76dce7df00ab5b91b3656901600ab771e6fa408ac468a34748e130711a800a56b71951952d1400a5e2dc4ef0eb05d00b7b88b9dd93722400b311b70510f6ffd00b7050238b155eca00b13836d1578febb00b50bbd233360cb300af1d3acae2d69c200b1c115400f5988b00ab8899d95a8947200adda23cbda920cd00a715f8ec6cce13d00a58e48beb628bd6009bf16ab0c703efe⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨256,106354,0xab3d34415db093600ab46b531df3bdc60000000000000000000a778ca06dfbb90000a7b10809038e1f90000000000000000000a10a42673fe4d0100a1ee3908a8da73f00b505cde13aaa42700af41dbd75ec58db00b333ed6a7346bbd00ad6ccb85a1c2d3a00b13b4cee7a07cfb00ab4d543244a1f0100af0d65a84f5140300a7d67e2040d8c8a00ab3670c021eaf3500a35cbc38b17347e00a304e715184d6850099382e9a612a02d⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨291,106475,0xa7855d8d89fbcaa000000000000000000000000000000000000a3f6643af76c1a70000000000000000000000000000000000009db65c6ae04a44900b1379d7927c353800ab7c8e624cd736b00af6ec390cf56a7900a9b049b5d0ef2c800ad7998cefdd7e6d00a78e2362554c1f500ab464d902cdbf3900a518f832e3488aa00a77db28664616da009f74e129481c106009f3bca44797d8d700955a52413292dc5⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106610,0xad77a475c90b3bb00a7c74e5c1f752a500abb94528f66fceb00a701ff51b641aba00a9c41d519ef4b8600a3d75227a971dfa00a7800c92001ed1c00a13dcd1b86f5b5c00a3a9b4da04f1ce2009b60ea443c780ec009b51db58da51dad009131d8395bb0ce8⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,107347,0xa100617a066a72a00a1085d423d1f7e500a10db12d18e3817009d204de54fda508009d4ba60c9f79a52009d6426ef28ea3760095381a94a9c078c009767632c49955c50097cd4313b183c0a00a9c0e732e5eb6b800a50f4a835d394fc00a905212a93ee03f00a32fb9f0c782fb900a70735ed6486b0800a1113867ad9198000a3b23ec7e83adb3009d738d232c9e85d009fc6f8ee2dda7c4009906f0116cc624800975dd2204433c7e008dbce063782f1ea⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107672,0x9d263059f627962009d2f037f9e60e630000000000000000000995877003d21f2900998bfd0ac5da43f00000000000000000009171b075cfc3cf20093ace4403f29c7600a5fcd47451ebb3400a1329f2c485498600a5271b8228329f2009f56aa2bf01d70400a32a1eb462c9016009d351217662ae36009ff6480270ca5100099adc175f9ad4b2009d1c2b3cf6f6fa00095322f7e80d0bd600932bd709fa07553008568cb5918f23e5⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107483,0x994e43548926537000000000000000000000000000000000000959b580acd1efbd0000000000000000000000000000000000008d907699c804cf200a318569e3a7dac5009d51b56f6a647d800a145e9de14b6e7a009b7a9d53ba83890009f4a73e465595e80099562aec7f40d9a009d172e06f7e25530095d16ed2ce73e0400993545fe99d0999009102aa96b207a4d008b0ec57a662ef5b007db6385665065d2⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107755,0x9f341cdfee307d8009972c04789551cb009d6436ab1f225b100979c6a44e463b88009b63ac227518b1000956b5ed7edce54400991fd03ac6bfba00091bebc0cdeeb6d5009515fb1c61abbf50089d54a9491d5eb40081a6271add3a70a00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109589,0x913c9fb50f5f7ab00914d6cab862f269009156efe39a981bc008bfc070c6c96ac3008d4a1e3868b4692008d6f95eabb28663008121f01f753fd770085628cf3d62d3810085e55eccdcabd34009b48366275c1673009588217692335150099727f8ad6d3cff0093a7352858e84d6009760a82d286f73300915d6b32ac779bb0095039770dd10e3e008d87417d1d67064008f824bc60f5a8030087195ae448f50df0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,112211,0x8d27234f0803d1f008d35c75d258777c000000000000000000087ca1e5b474655700892d683ded0371d00000000000000000007bb4c98323f7eb400816d99fbc04b5910097464b583127412009181eb62f37beb1009566d103dad3da8008f946f69fd0bf9300934a6d25371ac09008d3f7cfd31c17ce008fdb1cddb39cce6008959fc940e927ee008b81a7a1d5c58240083221fe16c383980000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114098,0x8914890656fc9f900000000000000000000000000000000000083d80d75fa3273c00000000000000000000000000000000000077c266b9b00eaa1009333c6eab6e4887008d69672aceedc9200914ccfdc9973fa8008b7414158f1e8f4008f2d1437245911300891f99fc53acfad008bad10844b00b9c00852c889442db35400876b9fd2d16f8f6007db511755ed3fd10000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115377,0x8f18f9e1f808859008948556e94a84ac008d2c19e08f6ca0b00874d584db2f74f3008b0a97a0ac9dd640083f5875ee36de4500876f4571308b177007fd1c75375751c100831e4bbfd922bc100750d38e16b629280000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 13732208424959580663445098906743173953567890066588345505706879594

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N53
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
