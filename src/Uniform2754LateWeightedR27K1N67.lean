import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N67

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,67,27⟩
def factors := Factors.ofNum 4263 5128 4421

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d3421b108878dfe00d3421b108878dfe00d3421b108878dfe00d5421b108878dfe00d5421b108878dfe00d5421b108878dfe00d7421b108878dfe00d7421b108878dfe00d7421b108878dfe00cf92a1d4aa9717e00cf421b108878dfe00d192a1d4aa9717e00d1421b108878dfe00d392a1d4aa9717e00d3421b108878dfe00d592a1d4aa9717e00d5421b108878dfe00d792a1d4aa9717e00d7421b108878dfe00d992a1d4aa9717e00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨46,65538,0xd5d41a28edb515500d5d4d88c62212ef0000000000000000000d72f00f5c12485300d7319501c61b3e50000000000000000000d7517e17878ff1900d7654ded045634a00d9109f04f58ebdf00d508ec3c9931b5700d96be492e0b63d500d561c2f82f596a400d9e53d8edc48f0500d5d55a423f5752100db42bc07426929a00d73337d95bb912600dba5a51f2b0f0da00d7716dee306fc4d00dbc43efa5da4d2700d30b844bb73a4a40000000000000000000d7203ad17756f1000d720b1ff38f79c10000000000000000000d774dbbd29898da00d778161635c07060000000000000000000d79dbdac423554600d7b68b5f08eb8b500d5745ec45cd994200d546730065497fc00d5f0fe4e7357a7300d5b3d1811403b5200d74b38befd26eee00d721033150b0bf800d7b8017c64c961200d77a22751c9088800d91d8a92b4b503200d7c5b97080a18c400d91ede8f44cca0e00d31f5c69692528c⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨59,65538,0xd737f8944a24f43000000000000000000000000000000000000d718c3f5d18679b000000000000000000000000000000000000d51aff689aa791600db34c2f27237da100d71bdf6a76f7a5500db4ff0d3b2719ac00d732e8e1d2103fc00db5fb029c11fea100d738ee07831f0ed00db563f4135f4f1e00d71d14fa451d32800db1049b7a49a38400d545fc0830bb2f200d7447ecbff8b68800cf8b69df2abdd3b000000000000000000000000000000000000d78024080125401000000000000000000000000000000000000d75944a9c574f08000000000000000000000000000000000000d5585e7dbb340de00d7aaca62379844a00d75dd0f586fadd800d7d0f9167aebdad00d77a1f0e335516300d7e780bf28e541b00d7815752c1fa5e500d7db8148ad6d08400d75eac17d82b22c00d7799342ba5ab5600d58e2fc386979ce00d3ac7c3b446c2f900cfd6508b7bc333d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨167,68808,0xd7c7b8496c8d9db00d763422ffbdbc0500d7a8e3318b362e300d74583391c0c30800d7720dd4c89002d00d70cedaae17cf0a00d7214bb38c43a1900d5776ffdb48eb1a00d55e040e1be054b00d33ab6d1dae68f100d11f838aaa573ba00cba1d9c60a5ef73⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨347,75731,0xd508062e42accca00d50cc844e34795000d50fe8465323ab900d312381ab27bfa500d32cc3854c3af1a00d33be374cd2bd9400cd05237f0e23f4800cf3610e1af1cc2c00cf977ce9402a28300db116e60f0b562700d5cf1d8a09329f600d9ca59f0e8460de00d57c7fc81dcc73b00d960559b2719df700d51209502c0f57900d7daf2d35149a8200d3457c729ddf39900d5da3c10a6a046600cfd31c6ab2c232000cfc6389bca7073400c72fdbe8d23c01f00d5062c0dfa873a100d50aee249b2202800d50e0e260afe19000d30fc1e8aaa133400d32a4d5344602a900d3396d42c55112300cbf6e4bdf6ff26900cf313851a5ca92100cf92a45936d7f7a00d780171eefea35300d5cc370217442d900d7431f7ca52eac600d57a152bf6ad44f00d5f2337baa6504500d5102f2fe3e9c5100d55144a4f12380900d3430640960472600d351d4414cf935800cfce43daa97001800cd2e3a04e3ff37500c71ed2a499965dc⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨507,80667,0xd1cc211627fe76000d1d40ccaa381e420000000000000000000cfba8c607ff961900cfe23d680a166df0000000000000000000c9a89d7503b40aa00cba535d1671867a00d91a11932f1519a00d3d2b5c0f32ee5f00d7baeb883bd8c3800d3661422d757e3c00d73be303491d0a900d1d986a7363072100d587d452335791400cffc664610fd52100d35f4641dc8af9d00cd26ca299d7fd7100cbac1c3605fa0a600c37cf88393e7d5e0000000000000000000d1c4c2e3dfb05d800d1cca3a189e93c30000000000000000000cfb0e3ad010252c00cfd8622ea335e380000000000000000000c984265834494de00cb917c25b7788b000d58df371576a55b00d3cc8236baf2d6200d539bfecbd2130500d3611305da61fb400d3c0d2005d04a6f00d1d21605d87f98c00d317a3e32e7c73000cff26afd4587be100cff759c2980cdc300cd1c78660d9dd6300c92890cc771faa700c33839cfe6342f8⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨484,84206,0xcf686f32848721a000000000000000000000000000000000000cd4a378af8d46c7000000000000000000000000000000000000c77288dfe21b17300d5f097c6815313000d1943fd75334d8300d574aee63297a3b00d127863e80f276e00d3f6894d4a07cfe00cf6da1d9b6b0d7e00d321ed8b7e3dfc900cd63b8deaa94b9d00cfd0118f37d215900c94320d763c949900c90c4838c2882fd00bf91ff64134181b000000000000000000000000000000000000cf5deb264ce25bd000000000000000000000000000000000000cd3cd7cda141ce0000000000000000000000000000000000000c745388573fc05400d35f557e45eeb1500d18b1a3c384084800d308e644ee10caa00d1203e259714cbd00d1665e2ea45e7fb00cf630cc441a157700cf9fc5d46194ce700cd560818b097e0700cd4eaa34bc72e4800c929e929495e49400c576252b6fc3bd000bf3e7aeb7c22abb⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨420,87285,0xd1142bfda1da61e00cf2d86e366c43c500cf90fcb6030f76700cda4c9861f7f19d00cf01b35d4c59d5300cbe42d3938f7f0000cd16307a966d3e500c99f8e2581dc5a600c98c27bcaebea5900c507ee1b6ea2c9100c1b83d5f152124200bb146117cefc02e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨285,90355,0xc91ae10e87e673400c92372180dd728b00c929126b068249100c5705cf9087b31b00c5ab2011c4e2b9e00c5cc9b6baeeacce84bdbde3dbec0baea00bffbbb439bfeff800c14f9132ef5a11b00d10836580badfc300cba21bc35335ed300cf6d8a1b7df951f00cb1715f7462d23b00cdb835655dc9d9e00c92ce7b3842caca00cbafcdb1a0def8700c5e1da7e2649acd00c904e26bc7635f000c18191b33275c0200bfeaedc916f704d00b7a1a8d467480a000c91b948a94ae0cb00c92425941a9ec2200c929c5e71349e2900c571a8e1fb405c100c5ac6bfab7a7e4400c5cde754a1aff7484bdc5c26d975521300bffe57b900bc84600c150df6da1b8d4200cf51ee61222dae300cba2fcbcdb354f700cdd662962a3710d00cb17ae0e642863a00cd1cac391d7a67b00c92d9b2f90f446100cb1a09f785ef59a00c5e32667190ed7300c75c6a1ac4a19ed00c182dfede4d482900bf44aadea13e2ee00b7a5b15344fd34c⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨378,92655,0xc55ab7bc94987fe00c56486feaeeaa5b0000000000000000000c1d8030716dd8d600c30e5f0767ff0640000000000000000000bb8838723b61f2400bd66b5b580cd0a500cd52affcbb35fc000c909406e4e8684d00cbc941589e0dd3000c75954d54643a0f00cb0d1c256cf527200c56b5aa037e24b900c9075e6d3a4d01900c325414546384b800c55a0b9ec3d67b900bdf2bf622230fb600bd65806a328e6f000b524452022987360000000000000000000c563c01757e013300c56d937ffdc83850000000000000000000c1e815a355c774200c31675a3879f5930000000000000000000bba013c30ce7fc900bd782cb63e97f4b00cf7d5aa851cb89200c90f579ba1bd61a00cf016dea03fb88800c7615166d164ab700cd2f02f123ef09500c57469f56e6bd3200cb288c127ce535000c32d6052b945e7000c785a395840240900bf023ab21aed08800bf9289d7936ce0700b51ed253c5c09cf⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨801,93501,0xc1b1d312bb2fede000000000000000000000000000000000000bf4116467795e8b000000000000000000000000000000000000b952c4a0a6622fc00c9a152c91f8cc9500c5459b74386245c00c917b3676d7125b00c3a5604626aaddf00c74856a8f68897e00c1bb2f0d32335a900c54396da026874d00bf65c413a29e55400c1b263114ee4b5e00bb1798d1aa8ce0400b9c27584b618db600b1356a35d682e0e000000000000000000000000000000000000c1c969b689a8f5e000000000000000000000000000000000000bf584628b89441d000000000000000000000000000000000000b98820680472d7600cbd5e576f5c645f00c5548085aa2902100cb3aefc134faa6a00c3b97f7072bd7d900c971b393bf974d000c1d2ebc5617d95100c76c5a9af9361d700bf7d662cacdd3c800c3e91c0c3d1505e00bb36861ba67e87900bbfb34d2ae097d000b1945187f11a461⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨887,93721,0xc91ec0aec76e06b00c1aa5e9390766d500c77f6ce858d809400c11488fd4b3893300c5c02cda404f44600bf2435a8378733000c3b4147b93aca7a00bbd3182b6c0c2e600c118a2ccb22699200b757182d4c6f30600b914afe1d63752e00adbedf84f8e7737⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨533,98848,0xbb7ee8e346a03b000bb8a911f03aa5ae00bb9239148be9f9300b7eafb6d1d78b9c00b9194392379fec700b92da597ff290d800b16c1f3fbab2d4800b36a4cdc5c3902a00b3d8d678d1695e200c3e74e43d8db41700bf4e5ef57d33d7b00c334d921851a69500bd99200c73ffbbe00c1564df5d0d5ebf00bb9770632473e9800bf3bba67abc6f1100b93a94c385612dc00bb82a1f54cc023300b50e3e6c38ea4d100b3aecc57de025d900ab4e0b390ab1864⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨325,99766,0xb7ebd90b9f7147e00b7f92650b69e4870000000000000000000b54e2cdfeda76d600b579b839a8014e50000000000000000000af218d611b83a6200b10181ae7f582db00c1399f56b3a9c5a00bba7412de29c1a500bf8aa2c6e05c82700bb017dceed766a300bdb54064d1536bb00b9013423f46ef4500bb9addaab1c21fc00b596a98e7e3515600b90ddf577987a1200b1620371d5b75fa00b12199fd362b30500a7a1337ca8810d7⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨377,99881,0xb544b4da9335d19000000000000000000000000000000000000b1d84d1f998371f000000000000000000000000000000000000abf188e94dd9e2400bd942da58210f8f00b90e7889f48599000bbfccd5dfe5cb0d00b749acfcfa3e43d00bb1b09d7a50412400b54b3915f4f457d00b90ba836b8b495900b304484025aa9b900b55f6af109bd2fa00ad93400838bae7900ad6e2efe957095100a3de39826fc3e03⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨450,100197,0xbb0818a509a659700b55dcfb4da8ef8200b94b0c65f5471a700b3a83f9578fb07800b76d4849fd3f68b00b1a50ac96ddb11800b5520c56b2d7f7d00af3bb818c3d038000b1a2d24aab6f59700a99f602f9a4591500a9ab54acc53fcbb009ff1040c9c8b5a1⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨314,101416,0xade8a3e848b3f8500adf78a0e8cfcf5900af00a98a623e3fc00ab2c6b41ef3e45d00ab591049804c15a00ab728064694f51584a399544b269537400a5a239080a077f000a71167134b953b800b7599137676a89800b1c29161182bbe300b5aac36bd5079ef00b10c86458a0595a00b3cc4ac492acf6300af03fede62d20bd00b19b2cb9d1067ac00ab82a4bd99acdfe00addfb185be46bfe00a738bfd9d28369400a700e698e291749009d76dbae064296c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨290,102386,0xab36877388ecba200ab3f055979f73e60000000000000000000a795b6d2d319eb000a7cb94897096aa40000000000000000000a158c3de2c0af7100a32ed7a893c860500b3b79a83323b3c600af1b4faee00db6b00b30d585c80b8a0f00ad4f74fdac9013000b121f35e68ba7ca00ab44ee59ac3654000af07aa2a7afd34000a7ef65da28e012200ab4cee7d23c577400a39eccd3911cffc00a365bfa0cc376300099efbdc17973966⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨349,102519,0xa796f366fc6d5b7000000000000000000000000000000000000a51eea08915b83a0000000000000000000000000000000000009f2d4e005a2fd3c00b1185cc31aaccd400ab66a649d34033700af57b8563f70f6400a9a98121d3118e500ad73de29b1f9c2f00a79f3768b7aa5ae00ab55860b74495e200a53c921bacdfb2c00a7b3aa545e052cd009fe0fec34740d91009fcc30e8e5423e0009722b4cd99a8385⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102712,0xad6aebb02e54bde00a7cc0354271337000abbbcda81a52e7900a71014056479a0e00a9dd9a994cf51db00a5074d2b5bcfe2800a7af7b7a5cbfa1f00a181f9acfaec99e00a506490953b59db009bfbaa103f72604009d105048243f09800931d9c9da99910b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103406,0xa1353e9af3e6d6600a13e2a1b139bd7700a1441dffcb0aaad009d7ed77482da22a009db37bef1560ca0009dd13e7743ba4a00097013eb4b9dec93009912decee58523200995c24a0fc0dda200a9d0e0fd01cf29f00a525d459688180e00a919a6afd1369e700a357a6cde1d503600a72aa40f350008800a1480f2b4d29dfa00a507093d455f288009de3f257c1f85ff00a13255b8078af9800998a9db0bd2f5ec009934b3237d8bdb2008faf19668b9439f⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103661,0x9d7a5f30212c837009d84bdcb19f3729000000000000000000099e7c855af072c2009b146d0fa751d7b0000000000000000000934623ee800bd4600955746fe3a8f49300a718ef5f09282f300a16230ac5655a1e00a55386427363a85009f9da63d374525900a368d007b5df45c009d8bd8aa4d6e45e00a143f057e511e4c009b29b703e9b301b009d921a5778879a30095de35f0a476c9e00951d97c1971c22f0087cc6d57b47b56e⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103508,0x99c41b73a23bb4b000000000000000000000000000000000000972e8c8c0df443b0000000000000000000000000000000000008f6c75d89482a9600a3478cfda524b13009d9cbbc25f80f8b00a18c861b3bb85fa009be3225a9d72f54009fa621c800dd3430099cde12f3a4df60009d7a463c4ad109e009751f7c9e06667c0099c5731c65475af0091a531ce380b811008d48b2d7932afd700814d84524a14ba1⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103943,0x9f7b77e1e3a31ac0099dd4824f7a39a9009dc7b95dd465062009914613b4e1cc92009bdbe101d013d850097005d3909427ab0099961bf633df684009352067860216000095a568540425fe2008bad5e053819031008535a3e9ffe356800000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105964,0x91d1f7a20c8e4f80091e9ac70a5346520091f7189e4505162008d934744e8f8a72008f03395f3314dd7008f1f93016ae016e00830945a5c7c11f8008744634c3894f9b0087bc140f8cea258009ba6f84733a77dd009707dcc682a8e7b0099eeae735259d11009527ac2bd035af70097eb03456fc421c0093001efaed7617a00957c84619828e5f008f317c076295a39009134fcf9ea29a460089016b5777d3e0f0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108703,0x8dc17c945af853d008dd6a5811d5c9650000000000000000000897c4d278e613910089eb5d6dd658e4300000000000000000007d8fa0d9ec0ac3c00834e7fa77d903d60097b4f60abe97ff100930da87c337780b0095f0e407ec2a837009124d7cfde63cfb0093dc4364be29ef7008de4b038a4dc500009167fe41ed9e8af008b17e994a8a9cc6008d3d24227807b2e0085097157a4fab680000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110612,0x89b2fc50ca4ce8500000000000000000000000000000000000085930e7476e013f000000000000000000000000000000000000799c159105e21960093aab884f6738e4008f0560c15f826f20091dcdbf55417049008d16b577a981aa7008fc0d304ab676d00089c3631b0a475fd008d4fed26ae91cee0085f7990ba870c400089313dc6a672f99007f8fe2ad419b2210000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111890,0x8f92c072408a5640089eaf1eb20f2251008dbc571710b02dd008901fa4d6ee85a3008b9a455b0035e07008596281fb5b97f7008927fa61bc0a6ba0081933115e5977a80083e6cb3e84807e10075eca3230aafd420000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 37745326446242248280295661103544984533744459663845631264895508216

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N67
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
