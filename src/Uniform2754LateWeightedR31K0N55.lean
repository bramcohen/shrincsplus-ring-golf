import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N55

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,55,31⟩
def factors := Factors.ofNum 4294 5322 4478

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34e4a9da399cda00d34e4a9da399cda00d34e4a9da399cda00d54e4a9da399cda00d54e4a9da399cda00d54e4a9da399cda00d74e4a9da399cda00d74e4a9da399cda00d74e4a9da399cda00cfa1dd450c8040f00cf4e4a9da399cda00d1a1dd450c8040f00d14e4a9da399cda00d3a1dd450c8040f00d34e4a9da399cda00d5a1dd450c8040f00d54e4a9da399cda00d7a1dd450c8040f00d74e4a9da399cda00d9a1dd450c8040f00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨64,65538,0xd5ccda563bab24000d5cd98b9b0173da0000000000000000000d729e8a5828237f00d72c7cb18778f110000000000000000000d749a19fde83d6e00d75d71755b4a19f00d90c825c92436b000d504f085f8b28e200d9666289163c75800d55c6bb55b4456e00d9ddc4f2606e47100d5ce1a6f8d4d60c00db3d7e175a5c91a00d72e1f891d16c5200db9d9746284a7b000d76991768763aa100dbb52c27f33400400d1a06c4f31518700000000000000000000d7275b50845fe8f00d727d70080f26350000000000000000000d77d9658c1f3f7800d780eff4dfe709d0000000000000000000d7a4d62fcc4fd1100d7be941a8f8eebe00d57ca0c51bc1af100d54eac34201fe8a00d5fbfcf50091fb000d5bec3dcd400d3a00d7527514f37e40400d7282b44f7389f000d7c138c60f3b11d00d783102a3cad3b800d922a2bbea82ec200d7ce5530157ba2d00d91f0a08e68a20200d1cc0832ddf6594⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨82,65538,0xd72b1ee1fcce590000000000000000000000000000000000000d709eeee37668e0000000000000000000000000000000000000d3f44abc7fad2b200db2a5cb23c29c4600d71235cac491aed00db43f22c33be7f800d727c11fbb07e0500db51c877c3525cc00d72c10ad963a67900db45f1e3805789200d70e2f5bf6da41c00d9f9bf880d6951800d524644eb654e2c00d5e36acdb11584700cf0921e17a7b1b4000000000000000000000000000000000000d77f5c98be47d10000000000000000000000000000000000000d7546c30d0cc689000000000000000000000000000000000000d53d06535330c4600d7ac0e002f8286400d75fb42f835ece800d7d166a79a1f33e00d77b3f81273759500d7e60e45c8bdbbb00d78096c3e87fd7500d7d6309096cc43900d759f26769ae1e100d76c33b983f931700d573ea5a83269f700d34ad1adaf7ebaa00cf4818a7ed35180⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨200,69159,0xd7bd442d11f3c0900d75ae5d9e2d94b200d79c3f053b239f200d73b432b0c9949200d762dd873fbab4d00d70092e96457c8700d70f89923a69ba700d55b2ce30b7848300d5388dc96f0243400d308060c3f064d000cf86ed237b53bf200c9f079b50cca485⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨326,76500,0xd3d95feb0dc509b00d3e2742d704b0fe00d3e86aaf3d9ed0600d1d1e8e36602e5a00d3018050f29f27b00d30f7cc7e0deeac00cb61eedc34b5faa00cdde23246acae0400cf40cc8c8e8055200db0044e0b8e4f2900d5b071caf80d0af00d9a837794dbc08000d55e4630ecfb2d300d93fed3ca1866f800d3ec7aaefd893da00d7a23d682e270a800d3185cd0b12918900d58981c2d01fa7000cf72d195ee8e2de00cf17b82f9355aba00c57b62bffecb27800d3d6c98b2febd6f00d3dfddcd9271dd200d3e5d44f5fc59d900d1ce936f3de8f1c00d1ffab2dbd245b800d30dd20dccd1f0e00cb55a9204e1736100cdd80046777b7df00cf3dbb1d94d8a3e00d775dd2ac8a22c500d5ae5c903fff03300d736ae79868a9c600d55c8e842374ea500d5d620a11f9203a00d3e9e44f1fb00ae00d534df31118548e00d316b2169d1c1e900d324162119caf5700cf6fc026f4e67cc00cb853150a09fc4b00c56a6f68ef898d8⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨455,81716,0xd1846e1365be24400d18ba2998c22bf00000000000000000000cf62e0c5bb93e5d00cf85edab6c89afc0000000000000000000c917f10fb094e9f00cb34bd8dab26be100d7f537efd877fc500d39c9b08e42642e00d78388e21086b5e00d337344b45bfde500d70e7c8217aece900d1909eb969956b500d5456f4953d65f100cf9d11d7ebcd75100d315ae7bdf7140600cbbe0581861624600cb0d91296138ed000c1c9d30d9d506920000000000000000000d17f99a8ef6b77000d186c68676884190000000000000000000cf5ccdb9573157100cf7fb8690ac40aa0000000000000000000c902d793b7137e700cb293ee2674827a00d56f4744f9c869f00d3985f145ceb4cf00d51d3e847fa5ea200d333d6ff21b946100d38f6f9d634b33f00d18bbd6e91bc67c00d1e3034e3ca0fa000cf96c6e0086c8d700cf9e33f36ca307700cbb1f2c693c370600c78aa4b2424b44900c1851ebd696330f⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨469,85304,0xcf20ab27a102707000000000000000000000000000000000000cbf96736005dccd000000000000000000000000000000000000c5da938f1c24a4600d5a1a20626ebdb300d152355ae7c05d600d534b26f23b9f6300cfe641d896bfad500d397b8da7df0dea00cf2528d579273bc00d1c9535009b370300cd124f8886f311300cf5d245a161e9bf00c7c617c06f24c6000c743a6f7c7c270100bdc69efc77d6f7e000000000000000000000000000000000000cf1a322a0ad4ff4000000000000000000000000000000000000cbe99a899a0ec05000000000000000000000000000000000000c5a8e23afb4a62b00d332efde53e88e700d14c50edcecd4ba00d1c7fadd8b1570500cfdd0b0b97d3e8a00d12e2ac4bc4714900cf1ea49514c689e00cf54e98032f086500cd0a355c4ba86c300cd060ac8b7ccff600c7aa3103497443900c3de3bb576ba87400bd76af858783c01⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨468,88338,0xcfca20bbe6f71c600cde3415da90ea1100cf47d3179649d2500cd4c13895d6092d00cd9cd453321107600cb74e9740721fb600cbb09517aa6a10900c932f304199676c00c9230dd0624ea9700c3507f624386f8500c1019f63d433d5600b920e35ba5b0b20⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨322,91453,0xc79c0dda25cacb100c7a93fff89acf3300c7b1eaaafb8943600c3f6eb61d1e30eb00c526dd409327b7400c53f9877dd3c3536cbbf4a46774345ad00bf351d1c37b47d500bf9d4767998967100cf95a9c1face42900cb3f61ace755fad00cf14a1361ab95be00c9a37968f666b0900cd461877234cd1500c7b7d23b9302fb700cb3535244b53f7800c54f4a07e5c04b500c759f7e9190d15d00bfdd076619b752300bf062cc39cc275400b59970965fcc2c800c79d110b56dc73600c7aa4330babe9b800c7b2eddc2c9aeba00c3f8b96ad749d9400c527c44515db1c800c5407f7c5fef9a86cbbfe9e0b2e8f55d00bf36bbd67b56d5200bf9ee621dd2bbef00cf091c78966f89600cb40095e564f55700cd6be26b7e5dda800c9a45963f8e92ef00cbaf4752e6d067200c7b8d56cc414a3c00c99d72134c93cb400c550310c6873b0a00c5db153e27e195c00bfdea6205d59aa100bd636be3b3e0fec00b59daab58afeb58⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨387,93914,0xc3dcc1e312b093600c3eb51f6e4584790000000000000000000c12ddc3cf8af6dc00c15ef95aade7f070000000000000000000b9aa5507b76ee3d00bb9f1f7c9d9053500cbeea478d219c8d00c78135a9aaf910000cb4886cbf13b9dd00c5ec3ba1782fd5000c97952fa73368c900c3f5767421e4ab300c763b3a90be39e700c17fbb069744f4200c3b416043c6c4f200bd2775df6406fe000bb6ecde54b4285d00b311e5b602faea10000000000000000000c3e7c5a5da1035e00c3f65bb8155b7b40000000000000000000c1375794eb4edcd00c1688737f33d0b60000000000000000000b9c8730bb7632af00bbb255e3d09faaf00cf1c55bb1385a2700c788e0e0b0386f000cd79b17856c5d9f00c5f62b13eae30ae00cbb1cb358e94a6500c50042255abdafa00c998ef7c487b1f300c18954a4890bfa200c5f5598fbeb744d00bd31382a0386bd200bda5b315ac15ea800b31267de7e1f9e9⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨817,94936,0xc11982633219eb6000000000000000000000000000000000000bd85e6d8db9d3f9000000000000000000000000000000000000b76018dc537b17000c9208e599ce687900c3bf67cd43c185300c77bdec418bf4fd00c31b95e0218773b00c5b241d9891559800c120284de75a48100c39c02f390301aa00bdb884fe9cf0bc800c103af7e7399a2000b93612722788f2500b7ad08f554728cc00af15b7d477de58a000000000000000000000000000000000000c126f07660f3d9b000000000000000000000000000000000000bd9f29d79ae9f2b000000000000000000000000000000000000b7975c3896f899500cb4bbda76631c7b00c3d123b5d97339a00c9b4b88ad1b371600c3275da833297e900c7f33f5467695b900c12dadc83edefc300c5d9ac24a3b44da00bdd250c60f1bfc700c32a8cb2104690100b955776143d6fc300b9ed3e5c8ba5f1700af67ba6001f19d0⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨930,95250,0xc77e1ec97d3fbdb00c111cb6a4651d9500c5f55c67778f78800bf5b70a69eaf64400c51d1f1d8a93c5400bd62007d87eef2700c30ad9167f4772100bb0a29b5a79fe2300bf41a77030651f000b5557a88db4fd2d00b5fcdd39264cb9900ab6850afb4a1acb⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨520,101059,0xb9b7b24a910708500b9c62108581a4ab00b9cf9ba20d37b1700b7048e355f46b6a00b72deb5639033a400b7457ce0ae5b74d6caf4c8499d0118cf00b155aa0c08a0a0d00b1c47b32fee1afa00c331f091922538f00bd9e99401d9eda500c17a1a11b85cde300bbed246c5a6ade400bf9496bfd4983d600b9d610dc109766900bd633d912979c8400b754718bdc764e300b98f20dfafc67d800b30426ada02893e00b17719669f7a09e00a9021b719188573⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨304,101958,0xb707b043cc1a68800b70f86836cf9d460000000000000000000b34b727bc829aaf00b37bedc6a4325190000000000000000000abf2ec904b480b600adcc81cf0ff9fcd00bf6ecd4c7f793f200b9e910748095cb100bdc23bbbe92043100b921646a5bc55f000bbe210b08a36d6e00b714fc4bb11bf2000b9b076c5e93527900b39c359d1385f7100b707f6fb5ff83bb00af44f918fd49c1000add4b70fe1bbbae00a532ea4eb6715da⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨359,102002,0xb34687f590b311a000000000000000000000000000000000000afbb952dae2146b000000000000000000000000000000000000a99469bef9ea55100bbb863a51cf5ae400b723646ccb3e82300bb0ea89e163dbb800b559e40e3c1c9f300b92389a01fcaac500b34dcc72e5012e000b70832372c307a000afef4078ca6624000b34508d8935b5db00ab58c72da447fa100ab112ca2e09695100a146d4e2c18a34d⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨446,102199,0xb90c8b62ac9af0800b360099d82da55e00b74924fdcd2117000b1a06d86648310000b56037410cdac5200af8d9ebcd049cb100b338a86ef43704f00ad18672e274165700af69c21e0e099fd00a742909e9ea3c1e00a7243266780b6c5009d325ee187f7180⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨313,103379,0xabad5949311732c00abbb6b424331d0500abc4a8ee7f9f43e00a7ea764d567f39700a91ce1bd246b86000a9337967c02318a6ca11331f1a0b79e700a32f7bacf17a13900a39355da575d72a00b54882ed82cc95a00afa809a07fa3dbd00b38cd03e90396af00aded0465600346700b19ed88e216838700abcaf4a60f12a0d00af627f8ec61b7b300a941cf833a0b8cc00ab7d6d5277cf32e00a3d0721e40520a300a347e348862531f0099ab953202f4c2c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨276,104374,0xa7fe518331d44fb00a906ceae4315a9b0000000000000000000a534c10a6079f1200a562dd47b24de9e00000000000000000009dbe9e95f76f7a3009f9c7f6872f9afd00b186f4e8a016f7e00abf2dc780beb11700afd4842f9d0f14a00ab20092355df19700ade8c4dc9d5651900a90c22c368cc01200aba976ab27b8e9900a58193d4f1f008200a7f38f7700764c300a1232f18c550636009faefdd3f470d9f00970d37d9827a366⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨324,104524,0xa5396746d422525000000000000000000000000000000000000a19bf9b445e0ca40000000000000000000000000000000000009b6fd5b46f5cc0500add20b9a9656d3e00a927317aacdf63a00ad175f0182f2f3400a755910fb8f68b200ab24fcf23d22e5d00a540762b3fd5e6000a901eb70a9be60c00a1ccc99e8a615c900a5336c108861bd0009d37b189e467988009d02ff53d3815ba009329b2233faec00⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨406,104691,0xab19d3cdae7d08e00a56206d69610a6400a9512537f6bfade00a3989867ffb8f7d00a75fd32199ab66600a17c31674e1c11f00a5307281cca9441009f05448184e7a5e00a1581877dcbdc2100992954cff817cbe009919d69d59f29dd008f2157dd85d9a40⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨274,105737,0x9d9bdca466f0456009da950bf00b2150009db226bc2bb61d60099cf786f050f5e8009b0cae1a0427263009b21bb1349fc1546c930a2e04e35dcef00951e729f1bc107d00957a7d1eaa14d9300a7570991dd7f97f00a1a903462f4071f00a595387fbbf9c60009fe339fed219cff00a39e61ebc90ce4e009db82bd01ddbbe800a15ae6d3f8aadf3009b2f16b98e8ff7f009d70337e9fce19a0095b2d19098347680095479f91c20d0f4008ba29a93efadb88⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨241,106522,0x99ed8a0af623e2e0099fc3224fa291d100000000000000000009727dd3d34d6cfb0097531668f1126d900000000000000000008fb913734d8493500918da9d746f032a00a397e620896af5e009df4815c80e895200a1df3b72da932a7009d1b634ab05600e009feaaea17061181009b03340d8b4b72a009da43ab9a0226c200976fde96af3cfe50099e8a65d39de203009315c12b30e0e1f0091b7c7c3466e9c200890d8514d96a770⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨289,106449,0x97325e8249166de000000000000000000000000000000000000939026792e014220000000000000000000000000000000000008d708ce6bf1d436009fe7f564968618f009b29b8094661830009f1f6b877010670009952a55f59793cc009d28a924aaaeed80097392b0a472afba009b01bf1230842060093be3be745d8d070097315cc6ba4da70008f30fc32ba2c31d008f0ca85d11d3e5200853011709a785a1⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106425,0x9d29051dba09466009767f6630413d1e009b5dcce75619e650095993a2e493f3cd00996814f064449850093785510e79d27f009734739b4c8cc1c0091017cfbe53d00600935c4ccc4cd602a008b2c55d3c79a0ab008b29fd2a5b9a29f0081189b269790b5a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,107017,0x8f9076f512c0e40008f9d36b9d17a408008fa5b8cd0750882008bbf339a64f5bb6008d02b81a8a298cd008d169281dabe2a30083633fdda10cc04008705da7c56c3dbb00875c8cd1334427300995e04345ba39140093a6895fe626c26009797f4bd42eac710091da17e78543b4e00959c3c3942c4e56008fab5b30be39e1c00935551b427702c2008d230c8d0052929008f65eba2dfd7f3500879389784d66ae00085892eadfa9bd2c00791dfbf2133c0e1⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107610,0x8bbba15bb95a117008bc985c6bdc8479000000000000000000087f852c56ef0b67008925252e5f7f45800000000000000000007f2f9ba6de83deb00830f07649eb30030095831bb85c253da008fd1a7e6a377fa70093c0ec7f46f9715008f0418f8245fcbe0091c49f2c820a74d008bd3100108fad9f008f7b0b072d1660f008940067d0b3748d008ba1486a8c5c3590083a334bafe4a393007da1b71bc52599500714a62bc7cf2337⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107809,0x87ee8dae0a6eb790000000000000000000000000000000000008522c86c3ca46790000000000000000000000000000000000007b2fb87a4d5c81b0091a84adbd11e175008bfdf3ff888054c008feaef1404c8ac3008b1c29c60d9c4f1008ded2466c57c9c60087fab56452c5553008b98941e8f8398000854cc2ad7e1c00c0087ae4bde722e16c007f3c72cc83a53c900753ea86b1a49fec00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,108582,0x8dcac207b375bdf008912dc2a2ef136d008d0698111aa9ae100872e25084d0a6be008b01d1008a76af30085040155f5e49740087945a04bfc1f8600812dcd20d02c2b80083688997122546a007760fa885635e1b0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110940,0x7fac707b195c96d007fc47b7b3ca3312007fd21876713c568007b2f4c0cf1d7259007b961ff8927bafe007bc8bfbb066a2aa006db427b7cb73e8e00730aad15ce1d5b800736d128ebfc62cd0089dac2bcd8af2f4008519dd19218c38f008907e1c85d94a9c00832aa3b11f8e7b30085e960e797d92b2007fdb5f0ee69128300835661061fe61de007be8bb1513ac15b007dab3f929b87cd40073a73e69851e89b0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,114208,0x7b7407a786a6bc2007b88568b4527853000000000000000000075dca02271b181b00774cba4f27ad8a50000000000000000000694887d20a85f0b006f12fcf2a4ed5560085c474a49afec05008109483b65554230083e6c6dfe44b4dd007f0ec3f08d3c6390081afeda2b8321e2007b95cb543493899007f21d251454b4f9007786da4305b56140079852f89788dd44006fb46f8f5fd90240000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116870,0x774093592441d6e00000000000000000000000000000000000071bbcef51a274500000000000000000000000000000000000006552c53b6f9be87008192cd92dd2817d007bd39a5f0a7bacb007fa6f267ab271dd0079d0b11d2ef18ad007d6c78d134749e700774f42dc2b1e3780079ddd1073e15caa00732ee293a4dcf8a00755428000420941006b48bdef5bcf7920000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118878,0x7d55b49c322f86c007789b3135a89a1c007b6025d33e852b300757f0cee4113a2b007927a1be8e0f9ce00730a1781fa7d43b007574a78cd235783006d9eaee22e69ba7006ffd2f7bb624035006194fe06297ad200000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 221635311097224381914385643992485358868574606241068910808308164

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N55
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
