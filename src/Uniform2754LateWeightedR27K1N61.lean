import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N61

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,61,27⟩
def factors := Factors.ofNum 4277 5216 4447

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d347a21e6545d4f00d347a21e6545d4f00d347a21e6545d4f00d547a21e6545d4f00d547a21e6545d4f00d547a21e6545d4f00d747a21e6545d4f00d747a21e6545d4f00d747a21e6545d4f00cf998aa5fe974a300cf47a21e6545d4f00d1998aa5fe974a300d147a21e6545d4f00d3998aa5fe974a300d347a21e6545d4f00d5998aa5fe974a300d547a21e6545d4f00d7998aa5fe974a300d747a21e6545d4f00d9998aa5fe974a300d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨54,65538,0xd5d079072bd860c00d5d1376aa0447a50000000000000000000d72c724904f7aed00d72f065509ee67f0000000000000000000d74d85b4a574bc600d761558a223aff800d90e90a9203a8d500d506ee580a9de0700d969234bd09560f00d55f1711b81f4e000d9e1800529aef8800d5d1b9207d7a9d700db401a7b06ec34900d730a92c9f8c3c100dba193c05c1023d00d76d758b4e548fa00dbbc8ba3a828d5f00d1da74f39c7f8950000000000000000000d723526b04d486800d723cba457f55ad0000000000000000000d7789c05066a33800d77be48c54bc6340000000000000000000d7a098ec3b16fc200d7b9d39617fb75700d577e7480c2873500d54a076773b380900d5f5b1e0eb4067b00d5b894a760db7c000d74e4ebd62bd0db00d7241e3b23ced3300d7bbe6cba53bfa700d77df9eadd435f600d91f9da813c2df000d7c94457962403000d91e7184f6d35f000d3020dce2e6a2fd⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨69,65538,0xd731771dc020468000000000000000000000000000000000000d71138a4415988d000000000000000000000000000000000000d50a25d4f2bd33900db2f85e7397605a00d71700fa90e18ce00db49e3743c247a200d72d47451599d3600db58a749cdb360600d7326abc8bd298900db4df6f8f2dba5200d71581552814aa500db065b048932ffd00d534c2a80016e2100d7199867d1f4fa200cf4665fc2c21575000000000000000000000000000000000000d77f22a2eab305c000000000000000000000000000000000000d75643e883810be000000000000000000000000000000000000d549fb8d54c22d300d7aac49765c402300d75e3777156e1b900d7d07739e7e236f00d77a1734a831e3000d7e6020856e03b500d78058df22181a400d7d8102033623a200d75bb879c95358a00d772306d2d56d2800d5803f4217c261400d379fbf17c15c0a00cf8b57f2f552990⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨182,68985,0xd7c1ba5e8d947f200d75e799efe29f2b00d7a1d18b7a3e52a00d73fcde5bb39d6900d769c086cf39ce400d7063801e8ae30100d717c52b2c2f3e100d56863fb36a99de00d54a2c1e060dc5c00d31ffa3720d302e00cfdcd6c1e3b07a600cb443eb8a4f545a⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨338,76118,0xd3f3086ad9520de00d3fc4fd01ca2f1100d50133f3d0699eb00d1f8b007be4b34d00d315d3151d13c7400d32457d6569a2ec00cbaebec76910d3300cf0fef055e6385800cf691441388104900db083b79d50b8e500d5beb3aafe089c800d9b822cbebf7fa300d56c648971611ee00d94f1ae22c0f41a00d503476478b660c00d7bcdc34e598c0400d32d8e5b480ac1c00d5af4ef8a747e3900cf9fa30a2f4b36a00cf6646c9889528800c5e1bf76041573500d3efea95ecc7a1000d3f931fb301884300d3ff4a12b448d0a00d1f49c1237d887000d313c91a59da70800d3224ddb9360d7e00cb9f371e331931200cf0c0d1b10e59d000cf653256eb031c000d779ac02505d3ae00d5bc39eb09f233700d73bc3982e956a700d56a576765de6c400d5e24c31e06a16500d501b87a02712a500d541a7611c7b5d700d32b846084d16ad00d3392234677563f00cf9bc11fe1cd4e100cbe6a58145959b300c5c95eef9fb3f57⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨482,81191,0xd1a5fa5ae2b459300d1ad8494be2199b0000000000000000000cf8bb4c0e4fd56e00cfb0ef24d19e1540000000000000000000c959a690fd8c4fc00cb68595219cc9d400d9095b4bdfa59df00d3b5f84a55a650800d79d7e1a726623800d34d2b7b89c2a0b00d723be08368597200d1b2bb859a259ff00d5646fc1bbaa7a100cfc97dd953f203000d337d436ead919500cd001885598142400cb54c2fc7e6241500c32889781b7825e0000000000000000000d19ff9064e8136b00d1a77a0696e3a5f0000000000000000000cf83fe71fcb312200cfa90efcfd6465d0000000000000000000c93db2f83f7524600cb592d612cfcf4600d57cf8cf823c35e00d3b0cf7e8683beb00d52a1c05196a2de00d34909fa6f2365d00d3a5ef6dbbf4c6200d1acaaae862740000d302fe4a76b5a0400cfc183237686b8e00cfc72c0e92d064800cbf049bd1e7978400c7e10b66327613b00c1ee596fca78309⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨478,84752,0xcf41fe63e71039e000000000000000000000000000000000000cd2079f8c4121ce000000000000000000000000000000000000c7295d1dc11e9f600d5c682d755248a700d171096e7aa491200d55287c3e0c00c500d10b8a2c9fccac600d3c3d0a94c059ff00cf46d0bec32017700d30109e9dc1921600cd37e7e380986b500cf91f63fed8702100c90ec2bb5739e9400c7a24e2dce5d6e000bf2f7a6b0adbb63000000000000000000000000000000000000cf39afd50974bbb000000000000000000000000000000000000cd161f687ea60e0000000000000000000000000000000000000c7078250d391b4400d3473b9c669961d00d169a551ac667fb00d1e9cb8813b082700d105b56c6fd42f400d147f300a1f79f400cf3e743e9f5a3e000cf774160debe7fa00cd2d4c154cc277a00cd27413b82ce87c00c7f7aecd61fa98000c52921d842e3a4c00bdea45895b9e886⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨442,87806,0xcff5502746bd9ad00cf0d6d1146b2d6d00cf6958746928e7000cd7527c5464351400cdcbc5c98305e8a00cba84020d2772e100cbe9187ddef64f400c964bf4927d491f00c952b94570802e500c3a68ddbf2e637600c151a94e1bab6d000b9923ee45a51738⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨302,90895,0xc7e2431eceb3a2300c7f14655777df8900c7fb22725212f2600c530505355392b200c562c2923f28ad200c57f80eeacaff3778bd4f8ee971aec1b00bf8d4bdac0efe3900c1080ceb5780ed700cfce383d2cd47e000cb6cd4409ce90fa00cf3d7e53846a43a00c9e32662bcc76d300cd7a5b9e6ce55fe00c900ed0dc77334900cb6d0ac312a5d9a00c591be48cd5aab800c7a91ab367e683400c13013c51093de300bf68c026b22195d00b7265e8941283a500c7e3740111e048000c7f27737baaa9e600c7fc5354953f98400c53165343ff4b9c00c563d77329e43bd00c58095cf976b82378bd55d6f9e123eb600bf8f5c0031a3f2800c10914fe0fdaf4f00cf2a8a7672d269500cb6d96671cb977400cd9cb14d3c1bb6a00c9e42b45817a5d400cbee629816f297400c901857ee90987900c9e1fe8d1814c6000c592d329b8163a300c71f86424fccee500c1311bd7c8ede5b00bde296fb527317a00b7294ed5b5c0e88⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨370,93271,0xc51f5262c06bba400c527c2f2df4fcbc0000000000000000000c179d8e1ee316ae00c1b3e548390bf760000000000000000000bb25d9d35cdbabb00bd11b6afbc18dc700cd2105effc2b9dd00c7c3760c762e87100cb831cdedcfa28b00c72335842cae92600c9c23cf8300154300c52da31b8f0aa6100c7b0b784d91fe9a00c1da94729557e9900c5130575090063f00bd80f3d5ba31c1a00bd046e259b0d01b00b3975daf6c414b00000000000000000000c526643ab9a6a1c00c52ed8514c9475b0000000000000000000c1863ad71d53a7c00c1c05d6ff6cbcf00000000000000000000bb37ab6bb67571200bd1ebd0be40b0e900cf4889bfcba594600c7cd25ab2ad5b8900cdb809d155305c600c729857845401ff00cbffcb4e1e9182b00c534bae0d22a36100c9ebe09c02cf46a00c1e71ab04583f3500c7389f34093b71a00bd8e2bf99a2800300bf280934bf3fc8f00b393eabd89e68fc⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨814,94197,0xc15d856bffa45f0000000000000000000000000000000000000bdf547855048dbb000000000000000000000000000000000000b7eeb4ca0fb32ad00c95ab45c5569cfa00c50dab11dec0d1400c7ccacd75629d3800c35981a7245714d00c70af1cb5a532bb00c1656687d8f627d00c5025147756061300bf1916b85e1a6f000c150852406e31c100b9a21a1d4e5d4b600b93acd1d25c41e000afa31079734b2b7000000000000000000000000000000000000c16f61ca05ced1b000000000000000000000000000000000000bf0bd45e9df4d6f000000000000000000000000000000000000b91d611b8e08faa00cb8a1b04f51747200c5193188761e1a500cb05d43c6378c5c00c368f30a76dff6c00c92f70da27ac8ad00c17760cfe7cd53100c725a2643a6c8e700bf2a9fee4c9259c00c37e8757f3d428d00b9ce737cf7480e600bb65d72821edee200b11109b7088a222⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨908,94458,0xc7d39968b23790600c155a997f8cbdfd00c735c64d4311caa00bfb685ff3fae04d00c5655d36d20564e00bdc75c65f8bc47600c3554ed4f5766fc00bb618953080a7bd00bfa9dd7bcc4d19700b5e87d5e755f6b300b77ac1e6691a7bd00ad200aecd41f3ce⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨527,99887,0xbb229d84064833b00bb2bc9b840b5fe100bb31cff3f5ec83e00b76742f56a838ad00b79dc50a121f28000b7bcd3e256f85d378aff16e6ab4194c900b1f60d8b016c3fd00b349f9a96e8bbe500c381aeee52289cd00bf071fedc1dc6ce00c1e310021091a5b00bd3dadb73fc4cee00c1074b859b825af00bb35eaaa8870d9200bddaa106f695f6a00b7d089348469bca00bb174efabf8d4f900b37a4ae51afd0df00b31fc65abd4755b00a9a59ed2f0c3200⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨315,100787,0xb769595d254eccd00b773919d4b91c8a0000000000000000000b3d9b11236abbfe00b50d6d6c7a8de120000000000000000000ad7ea33fdb5dd2e00af5bb67bdf24cb800bfdfcbd59daa88a00bb41fc5d2cf040300bf2a60b0f89b7ca00b982b89f32d51a500bd455bb478a2efb00b77aaf5fe9fd06700bb2b379b77587cc00b52319f36ebbe4b00b77bff1d95704f800afe41c117fa740600af758c92b5e037400a70155b2eb86743⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨368,100861,0xb3cedccdef1c306000000000000000000000000000000000000b1462fc11cab00c000000000000000000000000000000000000ab4074cbd872e7700bd2aedc4219528f00b78e0e889f45a7d00bb74295d95970ea00b5df432b03963b500b997e2f8a757e7100b3d89d808f144d300b77a2dddff9d8fa00b169a0a8f9984ff00b3e1be563457f7100ad0a7d15f33fbda00abc43694255555200a31d113dbca08a9⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨445,101118,0xb97a2236bede2aa00b3f291209371ffb00b7d51817f0b253100b32adc2712690ec00b5fe4e065e964c500b1235861f9b2e6d00b3cf351c75d7d6700ada8b17d7b9db8d00b115e74ce76b2ea00a9062ba1798292200a7fddc786f1c3fa009f1a6b190fe5361⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨299,102317,0xad46f141e123ea600ad5140812f36b3300ad5805e3025bb8c00a98477a6b58542b00a9c0858ba9fe64c00a9e2bd617dab29a78a1eaa55b6e9be9500a5003ffcd048c1f00a551681b372050700b5df6f5de95934200b137324a701d2a800b52507fe0bb7e3a00af6eb0e2cc8d67d00b33784db6141d3800ad5ca2d41152a7400b110952c2e4d71700a9f8740ee406c4800ad3231116f7263300a58313438ef955800a52cb0d7b1b4e4a009ba1607bfc35526⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨277,103288,0xa992a5c2949101c00a99e2418a3b622e0000000000000000000a5fbfa414d8606500a72197482d3e16d00000000000000000009f95e58700ae42700a169261003c46a100b3275aea372630200ad7b2efbc71ecc700b166429da090b5200abbbdb1e812261d00af7c248881e9ae100a9a624e3ff0dc8400ad52cc795a6483d00a739488361007db00a99ddb70aa6162100a1f50575519c46600a197a0cee23605b00990dc4e5e4fb5c7⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨340,103414,0xa5ffe8ea6bde405000000000000000000000000000000000000a35dc9938db541e0000000000000000000000000000000000009d5824e024ecd1b00af6cbb4c0b4883300a9d0e45309b944b00adbab07c509d5b900a910afe9326ee3500abd842de38cdb5e00a70568db95087b800a9a98908806f04c00a38444e8db859d300a707596abddace0009f18729d32d85c8009df4e71f18f08ba0095318c2d9add7bb⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103578,0xabc931bb0f5841100a720ce07f9a16b100ab14d746e2f95e100a551ed67e63845300a925e153a57d1ef00a3415cad80aefb000a7047aed8d05beb009fc9dd8dc50896a00a332b2cf74154c4009b1b7de4eab8cc6009b1e375b1febf8a00911eb43d1b137ac⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104272,0x9f6ce0d9791b0c0009f77c3e26e1b17c009f7f07cfc078535009bb539ee1f04371009bf3ac7b5037078009d0b7d013bca68e00950de75192e9bbd00972a49d0f924ffa00977c1f705cbcd3500a91bc02c0fbcde600a365857c607abdc00a7547c50b1f261000a19d8bcd50707a100a5640065472a559009f83d78372b0d3b00a3334f283769a43009d1694d409d9d24009f59373851440cb0097b006a409bc506009738182b495d350008da96f430b95e09⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104533,0x9bb2414eab46f14009bbea16403e4a340000000000000000000990f03ceda5d2fd009934f6d1b5c24ac0000000000000000000914c1ae86ef67f100936cd517532d07700a54d4ef6e6763b9009fa2d8dbd2f40a700a38ef149d550dce009de3d8c29b19eb100a1a23228fb201ea009bc71dbc1ef8ad5009f70650b72fabe000994dd00bf037bb8009bbb6c5dbe6e14c009500fa7b993b4b00093174058d062277008592c149c845407⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104349,0x97fbdf2c717c7bf000000000000000000000000000000000000954ab5bd5251d460000000000000000000000000000000000008d6dc7f8212ccd300a17b392208f20d6009bdc565794aa4e8009fc6d9062b57b32009b13ea91fdfafea009dde1b1cc828912009903a39afa795b2009ba53b82bc30f8a00957360c27ca738e0097ec3ab66ef5c18008fbbfada0ea2ff9008b2100d884c24c3007f0e518f8490d39⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104707,0x9dad8ad4227c3b300990d5ddab86f032009bffa81e2c87fd600973520e13dfcdd3009b0835f9c2b218000951acd66d07b11e0097bc63ed6cd01af00916cd8e6df52c4e0093c29d56ca2ef460089adcd8e5aeca7d0081f5cb59a35153e00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106638,0x8ff8b1848b96cf90091096c17c76c1ad009110d35d403ae40008ba9e0cef7a19fa008d1317e28e3688b008d31b167c0e011e0081098a8e80f8c27008544b7902d08d390085bc876afb4a9850099d596bc71d5cd70095243a253e5167f009910a7bf72129a4009344d67c30cc2c600970bf57da8bcad0009115dec383a789c0093997527218f02c008d45063efc11ced008f427c191c54e04008701ae35fab4b800000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109316,0x8bdf76eace53f9e008bf69026455450300000000000000000008789b6c47978efa00890066f2b5a3cd900000000000000000007b9008a9675951b00814ed68bd101e090095dd20615841c80009125cd204bd6dd800950d8ca02525e3c008f3cbae08362ef50091ffef8ee1cfe03008d02f18e68fbb11008f7da43f083884c008925199430236dc008b46fc9327eef78008309b64bb7ebdc00000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111210,0x87c95b7b4b18f61000000000000000000000000000000000000839c316c8161a85000000000000000000000000000000000000779c809cd45565b0091cae28984246d7008d187c84054ccd2008ffd9f491b032a5008b28f0cb32b7f2f008ddb450c66169fb0087db0ff5642bd38008b5efb6906bc04f008503a0f09ee333f008737ebd048a4980007d904a8dd657c3c0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112480,0x8daac4353eded620089039240fc3d736008bd4021fb870a4400870ee7f3a2acbe60089ac5e7d04002820083a5911adb6227a008731592ff1cf08d007f99e85520bad400081eebe2d87e604d0073ed231ba9c97f10000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 15752424157091258393339321704707565559894675157578894493333099340

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N61
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
