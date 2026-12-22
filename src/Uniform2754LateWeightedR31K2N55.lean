import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N55

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,55,31⟩
def factors := Factors.ofNum 4294 5322 4478

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34e4a9da399cda00d34e4a9da399cda00d34e4a9da399cda00d54e4a9da399cda00d54e4a9da399cda00d54e4a9da399cda00d74e4a9da399cda00d74e4a9da399cda00d74e4a9da399cda00cfa1dd450c8040f00cf4e4a9da399cda00d1a1dd450c8040f00d14e4a9da399cda00d3a1dd450c8040f00d34e4a9da399cda00d5a1dd450c8040f00d54e4a9da399cda00d7a1dd450c8040f00d74e4a9da399cda00d9a1dd450c8040f00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨64,65538,0xd5ccda563a29e9c00d5cd98b9ae960350000000000000000000d729e8a5817c76000d72c7cb186732f20000000000000000000d749a19fdd203ea00d75d717559e681a00d90c825c9174b1d00d504f085f7e202800d96662891523a1400d55c6bb55a28f9900d9ddc4f25ef04a700d5ce1a6f8bcc26700db3d7e175958d1300d72e1f891c1103400db9d974626e95ad00d7699176860011d00dbb52c27f1541cc00d1a06c4f223a45b0000000000000000000d7275b508365a4c00d727d7007ff81f10000000000000000000d77d9658c09fdc800d780eff4de92eed0000000000000000000d7a4d62fca81c9500d7be941a8dc0e4200d57ca0c51a9c95500d54eac341f10f1200d5fbfcf4ff03e6600d5bec3dcd290a5600d7527514f26f87b00d7282b44f63e5ad00d7c138c60dcae3700d783102a3b5920800d922a2bbe988a7e00d7ce553013ad9b100d91f0a08e53605100d1cc0832ca5ac21⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨82,65538,0xd72b1ee1fa543c7000000000000000000000000000000000000d709eeee34c01ca000000000000000000000000000000000000d3f44abc75a7afb00db2a5cb23a13da700d71235cac299d2e00db43f22c315fccd00d727c11fb8cc87600db51c877c0a94f400d72c10ad93bf88b00db45f1e37d6c17800d70e2f5bf4307c200d9f9bf8807545bd00d524644eb130a0b00d5e36acd9cddc6500cf0921e16c0ff14000000000000000000000000000000000000d77f5c98bb15c8c000000000000000000000000000000000000d7546c30cd61cce000000000000000000000000000000000000d53d06534cbe49300d7ac0e002c85c6800d75fb42f80d465100d7d166a796b9f2f00d77b3f812455fe500d7e60e45c4eda4700d78096c3e54cd2b00d7d63090929cb0d00d759f267663f2f100d76c33b97f9fa3a00d573ea5a7c8897c00d34ad1ada18f3ea00cf4818a7db11330⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨200,69159,0xd7bd442cb66f20800d75ae5d9a2c3a6700d79c3f04e39edc800d73b432ad02a5f600d762dd86f04726c00d70092e92ec6fc100d70f8991f841d9700d55b2ce2b61148900d5388dc91125f3300d308060bd19caf400cf86ed220f8297100c9f079b05b5e29a⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨326,76500,0xd3d95fe9295a0ed00d3e2742b89fad7100d3e86aad560fe6200d1d1e8e0d256adf00d301804fa2bf43c00d30f7cc68d8e42d00cb61eed285c496600cdde231f1683b7700cf40cc89c27e2d700db0044dfe97fa4f00d5b071c98ca79c000d9a83777e5c17c500d55e462fb71c23600d93fed3b7bf0fac00d3ec7aad152133e00d7a23d667a1eed100d3185ccf5ba989a00d58981c0b008bc900cf72d1930dd18f800cf17b828ebd0b7500c57b62be6021ea400d3d6c9896de2c4c00d3dfddcbce838d000d3e5d44d9a989c300d1ce936cd6c240200d1ffab2b49ea19800d30dd20c8fc40be00cb55a9174541e5a00cdd8004176425f300cf3dbb1af25d81500d775dd299a98f6500d5ae5c8ef02a8eb00d736ae787f9886f00d55c8e83045996e00d5d6209f70f26ec00d3e9e44d59a9e9d00d534df2fcfbc37000d316b2155ddf52b00d324161f8477bd900cf6fc0243db0e3400cb853146a3da88d00c56a6f6779e5187⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨455,81716,0xd1846e0f0f9e3a400d18ba295300c6700000000000000000000cf62e0c055aa90000cf85eda5e827c160000000000000000000c917f0ff58ef6ee00cb34bd8485cb60300d7f537eb7fb559600d39c9b052f16d5b00d78388de8015f7700d33734484a2b46100d70e7c7f5c8266c00d1909eb5096b10d00d5456f458c71fbb00cf9d11d253dce5800d315ae77b27bcbc00cbbe0577b9ed1a400cb0d911ae1bc44000c1c9d3079ccbedd0000000000000000000d17f99a4fd8d0e200d186c6827f193040000000000000000000cf5ccdb47327a2700cf7fb8640a0a9ca0000000000000000000c902d7854389c9000cb293eda40c535900d56f4741cc8226400d3985f10fe237eb00d51d3e81e28bdb400d333d6fc6ad7a9900d38f6f995e111d500d18bbd6a967eaa200d1e30348a3f65f700cf96c6daf54668900cf9e33ed2d111d400cbb1f2bdce46dd200c78aa4af862a47500c1851e92b3a8224⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨469,85304,0xcf20ab2002e96fd000000000000000000000000000000000000cbf9672442df0cd000000000000000000000000000000000000c5da935cbb0ace700d5a1a1fd9b8d57b00d1523553bd2fcab00d534b26868dda2100cfe641cd88f0ae300d397b8d0abb099e00cf2528cdd12058d00d1c9534343c8a3200cd124f7f7a1cc5400cf5d244d35f4c2400c7c617a49ab903b00c743a6d3672141f00bdc69eeced36776000000000000000000000000000000000000cf1a3223329ff0c000000000000000000000000000000000000cbe99a7995a46f0000000000000000000000000000000000000c5a8e20a8b3939200d332efd8112e93900d14c50e75e0907f00d1c7fad3a50f38800cfdd0b01a8eba0200d12e2abd7c11f3200cf1ea48e3381fd900cf54e976b534c7e00cd0a35541f4e0e400cd060abf0b2e09900c7aa30e8a99c8c700c3de3bac7fc298700bd76af2bf5f4768⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨468,88338,0xcfca20a74f82e0400cde34148ec6b75b00cf47d307d21cb4a00cd4c1379e32dd9e00cd9cd43d02e409d00cb74e95f80a728400cbb094fc183ae2100c932f2ed14c152c00c9230db65fc456e00c3507f1fca8f64600c1019f575164fe900b920e2c2a520645⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨322,91453,0xc79c0da35b289a000c7a93fc8051b50700c7b1ea72fcd9acc00c3f6eaf7d7c44c500c526dd0854cfd9c00c53f983dc4193d66cbbf4a408b38d99800bf351c9f196f62d00bf9d46d5e78b4c000cf95a99c56a9d1a00cb3f618e10a297d00cf14a11a3d0319100c9a3793c775a31800cd46185183211e800c7b7d2034120d5900cb3534f7e6ffeb900c54f49cc9f53e4c00c759f79a32e10fe00bfdd06c7cfd558b00bf062c7b85e408f00b599703ba0e151c00c79d10d3a5e32d100c7aa42f84fd5e3a00c7b2eda347943fd00c3f8b8ff361902700c527c40c03fa34c00c5407f4173439876cbbfe9daa5f4cc3100bf36bb57b6568af00bf9ee58e847274200cf091c6016dee6200cb40093eedeca2300cd6be2470ffab8a00c9a45936b5a57e300cbaf47217cff1f700c7b8d5338bdb68b00c99d71d8913922b00c55030d04e7e3fd00c5db14d49161d6d00bfdea5806cbc80d00bd636b89725c07900b59daa588ef59e7⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨387,93914,0xc3dcc15a1dc5c9200c3eb516c64216df0000000000000000000c12ddbb93950b7700c15ef8d08327fc40000000000000000000b9aa54a2ae4f37500bb9f1e46cc2d5ba00cbeea4157aeb91900c781355916dcfaf00cb4886840e27fb600c5ec3b2fef80f2d00c979529bcceafbc00c3f575e8914074a00c763b33c328714500c17fba783b26a5500c3b41549064c8c600bd27752d149cfc200bb6ecd87d587f2100b311e56135f25a10000000000000000000c3e7c50a1ac767c00c3f65b1ac57301d0000000000000000000c137570072a77b400c168869cfe3ef230000000000000000000b9c87299fc4ac7100bbb25489db2fb6500cf1c5581f8f079600c788e0835c3251900cd79b125b18657300c5f62a91bcf7dbf00cbb1cac8be05e6600c50041d628c242300c998eeff24d6eb800c189540557ec94800c5f558b8840de1300bd3137657a3e18100bda5b2aa39acda700b312678b73a3536⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨817,94936,0xc11981a25d8e257000000000000000000000000000000000000bd85e55ed6c3f9b000000000000000000000000000000000000b760163bcc8be3100c9208dc996e97f700c3bf66e49f638b000c77bddf76354a3300c31b953f5a9a3c800c5b240d1043c7a800c120278bb01a27900c39c01c950b028d00bdb88379486818300c103ae817981f6f00b936108ad925ea200b7ad041c79106f000af15b1f6e700513000000000000000000000000000000000000c126ef870e0a5fd000000000000000000000000000000000000bd9f280278003b1000000000000000000000000000000000000b79758c7507598700cb4bbd01d24f51600c3d122917f75d8200c9b4b79f79623df00c3275cdfad8514300c7f33e244c2ec7c00c12dacd7624d9f300c5d9aacdc19386200bdd24ee4b6885a800c32a8b8f3a013a500b95575002dc849a00b9ed38c9fbeeb4a00af67b9c28167b34⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨931,95250,0xc77e1d0184e72b600c111c9c4f2bd71700c5f559e27cf093c00bf5b6e65119bd9300c51d1d7e85570ac00bd61fdc7fc5f00200c30ad74305ab94100bb0a26ff94d8fd000bf41a451f354e6400b55574333842b4d00b5fccab9274e8ac00ab680b143cba26f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨520,101060,0xb9b7ac204085de400b9c61ac1c10585200b9cf9548e40bdd700b70487f17e9a1f900b72de4a67b0eafb00b74575f37abb2ee6caf4c78f8c2e456600b155977ec15dac400b1c46697764555600c331f0e550ef2e600bd9e96a466b0d0000c17a195ccce05ea00bbed1fce8ae4c1600bf94948ad77f79300b9d60a76407d90700bd6339cfe2c91c300b7546a77a8d00fe00b98f1823f78be4c00b3041bbed28f45b00b17700606dc712500a9020d64f2c5e86⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨304,101960,0xb707a801a75773900b70f7e29a3b353e0000000000000000000b34b61a0463e64f00b37bdc2298bb7910000000000000000000abf2ce42a02f86700adcc56e9bff91d600bf6eca31e1c13d100b9e908428d7c76500bdc235ad9573acd00b9215e04bd7503a00bbe2070b5b0477700b714f3e18faedde00b9b06a1320a226f00b39c2375d31b31100b707ea9a126c7db00af44e0bdcfc554500add495f5eccef0400a532c2121128591⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨359,102004,0xb34674f15acdea9000000000000000000000000000000000000afbb6f4fb98bff2000000000000000000000000000000000000a9942ac959cfbd300bbb857b4bc6e17900b72359d26f730dd00bb0e9f45b7e337700b559d4ac18733d900b9237c9c46330bb00b34db943fbee4fa00b708229ce78ca7a00afef192f50cccb100b344ed0ebeca12c00ab58969e7383c5d00ab1104e326671d300a14688fe690c240⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨447,102202,0xb90c7b6069e064100b35ff0e9cc5b37b00b7490de5d4dcf9700b1a04b68c604e1d00b560192f20b793300af8d7620948686e00b3388682210c0ff00ad183fb33ee442500af698a51d83894c00a74241e8b6bbc5700a723c32b877708c009d31b44f6fffc43⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨314,103384,0xabad07f80497a1e00abbb188134f9edf00abc4553bd42bc9e00a7e9f019074b8f700a91c990dceda75c00a9332d8a16dafde6ca1127ef97181c1800a32ef0a2c3e72b100a392b2729e0093400b5485f09520afd100afa7d2d1a24544800b38c9dc8b79d62400adecbad0a5af48100b19e98fb3f15df600abcaa04ec76daef00af623b1b52be74f00a94181a0d2a078600ab7d03184776e9400a3cfbfcd18da6de00a346f417f5f0cfb0099a9eaa2d5b1c33⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨278,104383,0xa7fda10af27c3fd00a906753b44e703c0000000000000000000a5342799793ecba00a5623abc3e0022f00000000000000000009dbc7cc418d75b8009f9b22a0765ae0400b186a1b18405da000abf2627701159ff00afd4128d652193a00ab1fb924494285100ade838f3fb425a600a90bc8798af819b00aba8e0fb4d5346900a580eb4e3aae22d00a7f29d9c72bcce200a12265db0717914009faca653e99417e00970b2da8928bb12⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨329,104540,0xa5389dc633f6bcd000000000000000000000000000000000000a19a88aab9f22810000000000000000000000000000000000009b6cc537cc2262100add14aca0e204dd00a926a7367958bb700ad16dcce694812e00a754dd11f9beef200ab245d7013dca6600a53faacb429d9c300a9014027ed641ff00a1cb4a3d6dc2f2b00a53252ff2cb7302009d35e4c533b2dd5009d0019c30a360c300932525ddeff1deb⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨420,104721,0xab18f30fd64be2e00a560c652f68d36900a94ff5fb0fd98e900a396f793947d15f00a75e5f842b1d42a00a17a5a2ae9a48db00a52ee38f3918155009f0389a7309bd7600a1558ddc95ab1fd00992545d6dbb5f9600991371f0c85150a008f17d26794698cb⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨292,105803,0x9d97b6c245b99d5009da51a3006cfdea009dade53989d77f20099c8671115189ba009b08e6cbc748488009b1dd016a71e5c56c91ff500b7359cc0009516c7c8fec0e6400957190a973f85a400a754ffeb53dfc6100a1a614b031d4b5d00a59276739709dfb009fdf6b4343b3c1800a39b00be65f804e009db3e2d75f44bf900a1574adc4a9011c009b2b15188f1a5de009d6a617d47145410095a920459e2f10400953907856ad4f30008b897b3cca372a4⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨258,106654,0x99e574261a144040099f3fd554576cba00000000000000000009720c6274e20c8700974b8d05942f48100000000000000000008fa202a6aac612300917dd5d150ea47d00a394041e3c4614f009deeebfca27e70f00a1d9eaf298e9099009d17b9b88e6b44c009fe419ba32a24ca0099fe1df38f09742009d9d16f391562660097680a5f862f3920099dce7cc545422000930c68b641c60bd00919d3e463e1629f0087f200335d3cc2b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨303,106658,0x972b0d2158b4693000000000000000000000000000000000000938301a923a89f80000000000000000000000000000000000008d591492641bb4b009fe0f1dccbb7ccf009b24bef86a07607009f1a9c096ed962e00994c18e49a12db3009d22b377dd05996009731c33715a7aab0099f698929c60cd10093b068b01f12ed6009726f35c7b97e5d008f21bd6aaa9910f008df3a55376571ed008515262af0cce0f⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106716,0x9d22d68e91eb8b800975f68619291b2d009b5567d970eb50d00958e0d700f4bbe900995dd4aafd8bdfa00936be7566d6d7620097299fd8afcc68f008feca558ed03f9f00934bbb987dfb3be008b16b449dc42254008b0eb3c117d2fb4007feeeb4c7492ec1⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,107391,0x8f8ed79977c1f4c008f9b2b9472628e8008fa365b8f704a3f008bc3c190bc7de8a008d03793eafb25db008d1677438cde5400083f332aaf38d5d700871d60ade360cd800876dd482d494ff000995d39047bdc32c0093a4dff0cb1c10a00979644ed1390fbe0091d7519e9e38b4a009599f0bbad81c0e008fa8d879e4bb2de00935333140f758e2008d2266ce719a399008f669ab057830f30087a0db529dd4cc900871b0fe6760f098007d68f6d75ddc6c2⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107661,0x8bdf98b480710bf008bed4a1812ffca8000000000000000000089220cbc6798d2300894a2b578a66100000000000000000000081992f94df29e5800838dc48f1fb94cd009598d6e15b736f1008fec33de55b99180093db7a91ccb4381008f13f7d97acb1090091e3226258b880c008bf6afa75268af0008f9b6029ed615ec008964752a811da7a008bde84527c8650700850f795d03d718f00837f7f754e5ec700079d4d8905cfae33⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107069,0x89203a91e7101790000000000000000000000000000000000008574ef52b7c75d80000000000000000000000000000000000007f19c52419342ef0091d6c4d3d88727f008d1b94a499fa8a4009113477df6a3ba5008b4041432864860008f1a542f78110b80089268857af95bcc008be71bc16e0e0cd0085a0191fdd1ff3b00891cd90be58a88100810fa993da782e7007f3e8e580123dcb00718d53461e86d88⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106883,0x8f099560b318d4800893fd16775d4fdf008d3676e0f39973e0087689a43eb8e0c0008b3c28373d55989008546ad9f65ebba400890971d4500092e0081ad67b1bc83be0008518f45e66e78b7007b5b989920cde44007726e358d9f8dbd0069e59586f8de197⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108118,0x81312767c35845b00814042113aaae63008148cf624464b31007d172b201c744a2007d60520ed9c5454007d8455ad93d806c0071bec8861a13b98007708c4fb925c0a9007769aa5789e0b18008b261cdfd16fd9800856072c6b16a00b008951cd79a987388008384792bfe24fc500874b68b90871ca000814ea323c63192e0085026b4b813f6d8007d9b16309798f1a007fc7a9ebc508c750077a2f31c7be5695006dd6cb79d8c0d3d00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110063,0x7d342ec47f053aa007d41e15767382830000000000000000000791b09957fc21c2007963819733f073d00000000000000000006d50893f2f7028900731105a1be11ce10087349db7cc2a94700816f0cac2ed800c00855ba77f30506d6007f8bfed10c1b0f300834d5abc7beca1f007d4af950b16355b0081011e6ebcf2aaa00799034a97df0090007be873aaf177b3e0073b05cd8a3ec00d0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111329,0x793979931c5d6eb0000000000000000000000000000000000007538c94c6d40ad1000000000000000000000000000000000000695b06895e14aea008337b74d7b882e5007d70eeca81d89a300815b3cba3159bc6007b89793c1e6a535007f4945c4b1b2efe00794465f97fca13e007bf8e0485d3916d00757c3b89f87034b0077e49d83b675920006f46643b746016f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112295,0x7f33673a4dc008a00796a7b7c81ad3b8007d52e0ea466077500777ddc6e363fcaf007b3b95a038fe680007532272f9efcd630077d0a42307a707700713f35eaa122efe007389d76a014eddf00659edc6e55430170000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 14601850875327467175053682115462184998986724569117337276070321

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N55
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
