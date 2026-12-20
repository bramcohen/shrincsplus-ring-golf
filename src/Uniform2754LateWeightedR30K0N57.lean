import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N57

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,57,30⟩
def factors := Factors.ofNum 4288 5284 4467

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34be791d5b5a9900d34be791d5b5a990000000000000000000d54be791d5b5a9900d54be791d5b5a990000000000000000000d74be791d5b5a9900d74be791d5b5a9900cf9ee1764b2314000cf4be791d5b5a9900d19ee1764b2314000d14be791d5b5a9900d39ee1764b2314000d34be791d5b5a9900d59ee1764b2314000d54be791d5b5a9900d79ee1764b2314000d74be791d5b5a9900d99ee1764b2314000d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨60,65538,0xd5cecd60fbb3324000000000000000000000000000000000000d72d54b2d50a62a000000000000000000000000000000000000d75ebb40ff4c45b00d90d31cdd82ec2c00d5059a7897e1adf00d9674d6b7034ba800d55d4f74c60143a00d9df030f2bf3fd700d5cf4f16d8e955700db3e5c55617dbfa00d72ef78a6aa836c00db9ee92316060d300d76adb422b65d5d00dbb798089ae38d800d1b37c73b6f04e4000000000000000000000000000000000000d72659d5214a18a000000000000000000000000000000000000d77f125452946fd000000000000000000000000000000000000d7bcc70b3cc91e800d57adff93db8c6f00d54cf744591db2f00d5f9a6f95064dcf00d5bc7dc98a17c6600d750ea436554c0700d726ad7f8f99a4100d7bf3c69cb574e400d7812ea6ef574aa00d9217d39be22c3b00d7cc6b54bfed18a00d91eb18abc4d98500d1de69ed7e65835⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨165,65538,0xd7a18addbd8e95600d758c5a7e32133e00d7c5ed46a71b61b00d773ccea152e59800d7da19b854aa84c00d77915eeb90bf2f00d7cadf1879cac6f00d7535f40b1c729000d763edb784fa63f00d56cd522ce3188700d345be8ec88056100cf4655a2a65793e⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69151,0xd5e6519037f7f1f00d5ecfd8a800e30500d5f15f4ab97eed300d522ca40400bde600d53ac8e2543f42100d54874df65d655a00cf404441c60d66500d17037022cf395100d1e126c0d7c24d700db845fd685bd54e00d753a89111c197f00db6604f09600e2d00d734409a34920e100db326f351f47cfd00d5f45b88833756200d9d0160832569fa00d55121d70232fc600d9083ea265728ca00d313227da93a47a00d33b6399de1d6e000c944aa54951505c00d5e39805d7b7d9800d5ea44001fce17d00d5eea5c0593ed4a00d520bdb560ac82b00d538bc5774dfe6600d54668548676f9d00cf36ec79e5baf4300d16b8b1e3cca5c000d1dc7adce79914600d917573636e05fc00d751efef955d01d00d9024a7caaba55100d732a9b31d894b200d7bb6af8abb80cf00d5f1a1fe22f73da00d751215455e4fba00d54f154c22d3a0b00d5808986c7a186a00d310cc8bb125ab200cfa83b3c5011e9600c931dca2d76d276⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨596,76474,0xd3d80a80bec3b8f00d3deefc9df0d3870000000000000000000d1e9bd91aed47b200d308879e75165cd0000000000000000000cbca8acb3c0d80f00cdda24a87510f6800d9f3a7f85f1c78200d5a5aa71a38b9ce00d99e34d3a2f281300d55647a3f0848b800d939b14ce16cbdf00d3e3b0c495dfd2900d79dfabb2e3447600d31571d5aa3e52b00d58a9a1a903064500cf4f7d437a631bb00cdb432f03a130f500c57bbcd350d47860000000000000000000d3d1fae3457f4f000d3d8d81baf294ac0000000000000000000d1e14e5eebf8d0e00d3043afe50cebbc0000000000000000000cba8f85872bef7100cdc7eb144bbb99300d769d9c2db27d4b00d5a11e6ed43db6100d72d242f5dbcebf00d552673b6a67c9b00d5c97f14209087500d3dd9397b9156d000d52f3e1d29222a300d31117ddd0eba8d00d321f8cc83c420500cf45efc194f3d8400cb355cacc41313300c537680d89a5c1c⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨482,81741,0xd181154fc8f9555000000000000000000000000000000000000cf6bc47ddf8c875000000000000000000000000000000000000c97aecfe6c11fb800d7eb9360eb0701500d394bb7b64b868d00d77be765ae1341500d330f28e1a6955b00d708396238bced500d1862bdd36b453300d539b7ff5bcc5b000cf8656e44a45fb700d1ff5415e98c02100cb5d36e64a71d1000cb031a48bb6e90000c170d829291dab8000000000000000000000000000000000000d1780008425ca36000000000000000000000000000000000000cf5fe2ee9b4cc4a000000000000000000000000000000000000c951ea645abd2a100d565a12f7c1c05400d38d497252075c200d515a6c73c6f76600d32ad8d754f402300d3838b5fa31d5ab00d17d08c291e6ae400d1cebc4fcdf128900cf7a2f503ef218400cf7b3f5a3e65ac400cb4650c359bfe5800c77328831985a8600c12c75bd2481718⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨453,85991,0xd327ae0e1bda61000d13d8f67ac99ee300d1b330003b853c100cfc192d15c8f12f00d11b43201779d6700cf063de1a42633600cf340408c9c9d5600cbc45433ca5ce3900cbb133c4b2929d400c709c28c168981700c397861fc1b9f7300bbdcb9fbfeab571⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨314,89868,0xcb2d7e069c5843900cb36c5a115b79df00cb3cdddb8c7ba6900c77d426d948879500c7bd38bb0cdd6a900c7e1aa95bc5ecca70bf8ebd681566e9d00c1e99700d46a73c00c3471013d55716800d318b93ba97047e00cdbd3153546cb8d00d185fd5a41b5c7f00cd2a3668805b89e00cfd62e34ed36bcb00cb4104d4ac5363100cdc9c1b4eac264700c7f8caf9d1805ef00cb09fb1b996e5c000c37969533ead4d400c1a809ba128972800b95282dee49307d00cb2e3b47ac0ab9300cb3782e2256a13b00cb3d9b1c9c2e1c400c77e9dab59ff17000c7be93f8d25408300c7e305d381d56a470bf96a1ba3a091ec00c1ec292598e21f600c34859263792ec500d16cfc9ee3646c700cdbe1c302c636f400cffe34e67baa1c100cd2ad647f9675a800cf3532a407e25a200cb41c215bc05d8e00cd303d84b0035b300c7fa263796f6fc900c96a9019fd4ba0700c37ab265a0e923100c11d8cfd3f7227e00b955ffc4eade452⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨428,92790,0xc76607d9a86931d00c7708af1e92142a0000000000000000000c3d36f59c23587600c50e5589888a4f20000000000000000000bd4a0642d10f49900bf4ac66f5b99d0e00cf64bb398ff867b00cb17336749e007a00cde00441c5765dc00c969d07a989ca6900cd182f415f29d6c00c777dc27a6535ed00cb0d6aa2e034bef00c526bde6bf6179100c753d929a22043a00bfd5bdfa24eeb0a00bf204cdee79303e00b5b6d661ff855390000000000000000000c767994431dba7b00c77220bcd41a6450000000000000000000c3d5a2d5b861f0100c50f7d32d7a11100000000000000000000bd49e6df62cfe1000bf4bfca0c5ae68d00cdd0dc13a37b84600cb185df859dd87c00cd3abe7ca64a70e00c96b53e457231b500cb7123690468c8f00c77974ede0288c500c965e579ebcd23c00c527ee65377eea400c5c9d675a69800d00bfd7323400d321f00bd86e6fd9ad234600b5aa120cf09a656⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨455,94084,0xc3af89fa2efa4a5000000000000000000000000000000000000c131e9d9459e814000000000000000000000000000000000000bb1615194ea491000cbacefbcff1611d00c74dca16fc4d56700cb1d1f7db6017ce00c5abb88fbb8104600c94a182eb1495ff00c3b95b05be1e50f00c73e0b4d6aa3b6c00c15817a24a0c4f300c39921f4c00e9a500bbf0371249b341d00bb5ec8335859fd000b1f1bfcc32945a7000000000000000000000000000000000000c3ba0e275194862000000000000000000000000000000000000c13af14412af5a4000000000000000000000000000000000000bb26b08ac77afde00cdeb2401479425000c7553a70ccbd26200cd4678aed10674200c5b54b38f91e54300cb79f6f076bf24100c3c3e742f37e5a200c96c2ab104bab4900c1613760a9ea6fe00c5d477015e68b8800bd011f9fa2513aa00bd91a6fbca8a09d00b1ecd6ce8cb0bf1⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨994,94580,0xcb21a3cda14a14c00c399632c299009800c97ef580bb4359000c30538a73097a4e00c7b7edd6c1e5a8900c10bfaf39162b2e00c5a0c390fd196a000bd94ed1060b8bef00c1fe55e6766724a00b7fa60b3224602a00b9b3c28988a2a5d00af16cce69856caf⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨585,100584,0xbd4c759aba7d01c00bd5756d2fdc392100bd5e7c13adbf9a300b98951910fb286d00b9c8124f95fc97900b9ebd3c8716ce5070b1f6c9d3a8e308b00b502302f55e816300b5543d0fd5fe2e800c5c814c53ad5a3a00c136c72bfb68b4000c51b204e97cd28300bf73547d30714bc00c3303eb27ab55e700bd635a55a00764900c10bb0ef6cca97b00bb01421fc33bc5a00bd2b3c42429c9f000b5867438abb9c7400b51c7707c99c9bf00ab97045412f5b31⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨308,101716,0xb98ef195f78be0300b99ac844eed43f40000000000000000000b5f51018fb0f95700b71f3a68f9a1a820000000000000000000af7fc8107b3ea6300b15ff12f668f64100c313b6085bfa0a000bd70c0875412c5800c15327ed0ee341400bbb545116d3ca6b00bf6bb809bee858500b9a307b2de50b7e00bd466908fa2cd9600b737aa1c216abf900b98e3cb4b3b20c400b1ed30389795e0900b16db1115363f2000a7e3d535ff8d551⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨365,101866,0xb5eee10ee569b13000000000000000000000000000000000000b351085a40f2095000000000000000000000000000000000000ad3a47aa3fe4d0b00bf4c0228ac34b5300b9b87d41be1474a00bd98a0e554b84de00b905c22b397320200bbb8b27b302cd8800b5f9de03d81dbac00b98ff42a50103fc00b3781fd53e1996e00b5ee08f58fa948900af098484d7c1daa00adabacd0cefe28000a505c324bfec12e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨448,102055,0xbb95fdcc034e21b00b70ac34eef7ab9c00b9f269c024f3f9200b53c1b243297e2a00b90b449c64bf9ed00b32eb05abe9380400b5dc4453bf85f4200afad8facbcec62700b315fdabaf7c0e500a9f921693bd223100a9d31cf7e2fb27d009ff25ad269dae99⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨310,103160,0xaf497994866143400af542f966b31b8b00af5b3875a89b9f700ab7c8063c29a8a900abb93e80960268800abdbdabe8a97b5370a3bb4d99b48991700a5e00702a3d40ef00a73e327239fbf6300b7f2cc00bb405eb00b342ca1cc3a058100b72e02504d196d600b1785b86fb7e13000b53ce4453c2ef6800af600361b44bd3f00b31064a3c5902e000abf1d122dc06ead00af28d45772e53a700a76e0bc1b67c86500a709ee38bd204c1009d61af9b50c45e6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨273,104071,0xab8b3325b08017a00ab96e7ad79fe0100000000000000000000a7e430d332d8a2500a9159b99175bb140000000000000000000a16af9c4c775adc00a34972f1cfd616800b52ab51d1e084d300af7e55fbf25c8ad00b3672e7768320b800adbb2fcf5c0cdf400b1787f4774ec9af00ab9f0f1d7a2f99900af4a019ec52234400a92d417bad9792500ab8827e1ce5dfc000a3cee7fcaf2ce8e00a36201675e20a050099c288d94fb3bfb⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨334,104159,0xa7ea09000edebbc000000000000000000000000000000000000a545f0a378751810000000000000000000000000000000000009f2ccee7b350da300b16700f5a520f8e00abc857db3a68c1000afb02037139fcd800ab092e0205e5a3200adc7a07ce279c7a00a7f4e94a37b799d00ab94069d7a7f0a700a56bc0962931b7000a7e733fbccad029009ff5f62136774c3009fa904367bb8c040095f3dc1bded4cf6⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨407,104301,0xadb687f719d3fee00a91457267ab0e6a00ad0768c4d5c790600a7406a83b2f683000ab146e53a812f6300a52c3dd008c9cd000a7e21c38bcf25ef00a1a15885bd3d29600a513fe9722497ed009be8f4d32db09d9009bd79dc24e0298b0091eef49629f689a⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨272,105321,0xa149470f717ba2200a153e6e599c0ef100a15ae1352dd9d04009d780c1d23298b1009db3100713b2136009dd4b04f9279dc17095c101542e69cef0097db9d0e49b71010099397c9856347bf00ab0dadde791b4d400a54f3ddfeda9c6a00a93fff8336bb80100a37f110c443de0d00a7494357d2c3da100a15fa2359811c8e00a5161ae20b9a322009dea06d1939a34d00a12c24546d8f2f9009967cdaf76fe43b0099169c914149cae008f6b3e754cfba1f⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨238,106072,0x9d8f582f4742ac3009d9b0316c24c302000000000000000000099e62ed052c7b60009b15d964ee17b2500000000000000000009377f0612d4164800954d68aa5b6138600a7443966e0e45f300a18f3bb436e331200a57ec393e6d88c2009fc6850a8943b7500a38a7e65786d7de009da32398ca65a0c00a154ea53248743d009b2cfc946c03502009d92448869c41cf0095cfa01f2186c3800957b304fe15f56b008bd9ad835e52e57⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨299,105976,0x99f58c07614cf22000000000000000000000000000000000000974c16052daff10000000000000000000000000000000000000913c373b9b3f0fd00a38863be6ee20f9009de093eb545ac0d00a1d09253d4f8dc3009d12d4a2c812672009fe2b4035cbacb1009b003c9b041583c009da70f52e830cd6009771683bfdaaa0f0099fbe73388769f9009301df6d3d2dd5c0091cf363955087fd00890c35d69df4dce⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105959,0x9fe3ad31db94c82009b261586d664b7a009f1e362efbfcd190099502325c92f557009d288a486f2d9cc0097379a9cbb9cd09009b00383e711161c0093afb79f3bdd078009725594caece434008f0330e94335833008f05ee91b61ec700083f812e17bb2ca2⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106550,0x934f93361ba439700935a219e6a0e8c50093612d11d657f39008f7c418604a1bc0008fb72319f514128008fd86c81a82e66b008739a7336939cc20089c77f5ab2000cf008b2e91834bfaec6009d2026fa37eac6c00975d093f551bf29009b51805ed2e2d03009589c20e93a72670099574f239cad135009365d75f0f6184e00971ee5dcd002378008fed57cb95f9081009331e40e094349c008b5e05bec31ed0c0089615cda1ecc0ce007d0bbcb4c91cd7a⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107140,0x8f775611de13815008f82eda1388165200000000000000000008bb0d418c304f50008bf5f3b84fb56b20000000000000000000830e6e83dad708a0085d9043b07e8799009941d3ac778521800938472c2cacbb8c0097770e04ab60cfd0091b44f174babf5e00957ca091eb1dc15008f8ae2ec79b4bed0093418ee607b049c008d11a37c4157470008f66d320c29056f00876cb4c0f94367a008185400d2406bb700753ee9bc412b96a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107353,0x8ba5c3d85ccefd000000000000000000000000000000000000087f5bb8ba671ba80000000000000000000000000000000000007f0ef67beb069c20095641d4eaefc980008fad71908e02c9000939df75ee63aeca008de10b5624106920091a2508545563ac008baffbe547b9ee9008f5d2d0270ca0c200891e725c121c2b6008b737b4de49f7bd00831446e7d7403c4007932fc0e1b76cce00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,108171,0x91844df18bfa004008bd2c526fa92753008fbe598bea357d1008b01b0b9b42e064008db874842e3d5430087be3463f330aaa008b5b869b2c61bc100850538a7ef65b4900873861442a07599007b3ae87b3bd9d0f0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110580,0x8371adbcdd9f75a0083864f269634866008391fd80fec235e007f07ce8f7994ca7007f60cefc966f3f7007f8ca02fd8516750071851d17175c9fd0075dbd3d87b9de2b007745b295ab031f4008d9497e11fcf0c40087e1d4002c4de8e008bc3545c0601c8100870037c253c7db00089a451adcc99b96008399f311e2b2811008727a74a831388f007fa84eac71671930081748151d4a37720077799847382c57c0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113889,0x7f424975a882d56007f53c42652702da000000000000000000079a124a8e9139eb007b22664b0a2098b00000000000000000006d2518cd7da64fc0071eaa891d66a3cd0089839e080d9ade60083c7ca2609be5980087a244808b3bdbf0081d2b9c8ed6c0b70085748ace35df577007f5f59564016f5c0081f670ffcf23a26007b54c6f4cae3a23007d54cb78ea519cc0073855d2f0c0b9bc0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116570,0x7b16d09de0df6b6000000000000000000000000000000000000758668b53648b5f000000000000000000000000000000000000692e3b7b666d6ba00855a933539e4549007f936833740a51b00836ced4d8c984c7007d9222cd1e4e84400813ba3638a2e552007b237de782de59f007d9ff2a10d743ff0077097f1d7c2d8a000792b05893df3f08006f254914a8a3cd30000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118573,0x812736c20845dce007b550bf13dec4a8007f311955ddf13f400794cdfdc1465d47007d011ee731400540075d0cd43e378919007945e0a26b286e900716dde23795481c0073c0d87aa09ad1f0065694fd49cb6e390000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 857237233991956032429067711781870820013941111175293616919524815

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N57
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
