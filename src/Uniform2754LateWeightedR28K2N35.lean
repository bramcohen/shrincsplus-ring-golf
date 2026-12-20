import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N35

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,35,28⟩
def factors := Factors.ofNum 5247 9686 5916

private def p28 : Recipe := ⟨0,65537,0xd17c4146005c46500d13034380049d1d00d37c4146005c46500d33034380049d1d00d57c4146005c46500d53034380049d1d00d77c4146005c46500d73034380049d1d00d97c4146005c46500d93034380049d1d00db7c4146005c46500d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨436,65538,0xd7b8f08c90f97b200d7ba490400ad96c00d7bb2b405c8382e00d7ee21f444c224b00d7f8e2ffdf06af400d7ff03a5ac7201c00d729eb55ffae47a00d780ab9cf0ba74100d7afc12e3757ca100db2200e7e49727300d717cb92bff99b300db74ba6044c018500d76642e6e3bf5ac00dbd3e5f392b66e800d7bbc562638172f00dd1969287bb90e100d901738701219bc00dd2fca5525f7e7200d7cc92106c1239600dba58afa69ac9bc00cffd01bb761a87f00d7ba50916abce1100d7bba908da70fcb00d7bc8b453646e8c00d7efd40f56e5ba000d7fa951af12a44800d9005ae05f4acb900d72bd8d12f7c45500d7829918208871d00d7b1aea96725c7c00d976b6bd2a85c7e00d7189a7b28dbe2800d9e1ffeb05d6e1700d7675440516b40800db2ed64b81a23d500d7bd25673d44d8e00db6c94fcba06e0c00d9024c948a3366500db876c3159b502300d7ce7f8b9be037100d9f6e345830fc0200d10d0d37dd9761c⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨589,65538,0xd7aeb9a247251a500d7b16713346df230000000000000000000d74b0ddc27843a500d756c055195ae910000000000000000000d33f2ada12308aa00d3ec751be9476c600dbf91c943b3c08a00d7c92ba3517109300dd03577f85adbce00d7d0a9910d4b96200dbf82fbdccdb5c600d7b33b80f1d8e7000dbbc2073633ebd200d75e45bdb596b0800db2c765ce6e860c00d5350c33b10afb000d5218543e98cfc900cd03834e052d55b0000000000000000000d7b1b1b25ca2ba600d7b4612c466ec970000000000000000000d74d95b4d061a4000d75950e11dd19920000000000000000000d343d2260e5857000d3f1b4680c83e8100db4ac8306b390d800d7cc04ded17a36b00db5460fe7cc97ee00d7d3ac7e5e29b8100db4b9b4c48db3f900d7b636fcf5a66db00db25091cf1e7d2b00d760dbcf20cf36900d98c4405cab3b3b00d537da5d0a812c700d36b9e51924cfd100cbac76f1a385cee⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨347,71943,0xd5e918d348c9669000000000000000000000000000000000000d52164e59255e2c000000000000000000000000000000000000cfd486ebc20e55d00dbb09e6aaf6b3e200d77598278ad7be000db7df2cc43d1b1100d743b4a9738cada00db35ae33af091fa00d5ed05941c766fd00d9b4b15144f2b0e00d52e0396958dfcc00d7b6d706c60b20300d16a1b25b38da2800d13092615dfd5ce00c77b824ab601872000000000000000000000000000000000000d5eda77314c7e90000000000000000000000000000000000000d5237e0318bef8d000000000000000000000000000000000000cfcafd1b01f0daa00db1df64b01b240100d7792e795361c5500d9fac0b102be49700d746d1b78f474d100d99c3c7a829f95300d5f19a98258206300d924157a36e9b6700d530304e4efd78400d726473125bf0b200d1661c4623c26e400cf86670bc63680d00c75a59355d7d1b4⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨452,79263,0xd940b907a79381100d5958f5a48db99e00d90086a307b856c00d53a716acbfa71300d770bb06ba5051500d39d3646dee594b00d5c24579975b81800d1a0f34f257cdeb00d3710ececc9c6c300cd4e97f848d498f00cb50460f1705c0e00c3242897c45ca1d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨493,84976,0xd10cf4cb19264a300d1144466f92082800d119119f15936c200cd83653dda993e100cdbe5ad7dfe8ba700cddff2f8b80aa2c44c581d0ece3aaab000c918926cda5d6e500c98025d653fd71200d7a13f592ee0e1300d3526d679c933a800d733b444877100400d1e3b9c7e213b3c00d58fc010c4e0c0000d11c57148953d1600d3ab92827608df500cdf5444df990e6900d1202060647cf0f00c9bf897d73c35ae00c7a661eb5c4c57b00bf40fad29da604700d10d8f0f6b4e46700d114deab4b487ed00d119abe367bb68600cd84a58c8db9b8b00cdbf9b26930935000cde133476b2b1d544c58b3573b71015600c91a1538785b2c900c981a8a1f1fb2f600d716ff8b0d376bd00d3530e7c50c4ab300d59dc81f75af1c800d1e4a71ce9fb82600d50e0b86445d4cc00d11cf158db7bcd900d32364cf65f1c9300cdf6849cacb161300cf8fb92df5742a500c9c10c4911c119400c71fc57bb136ddf00bf450f1e21418fc⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨585,89064,0xcd57816ff30abfc00cd6083a6a0855e30000000000000000000c9eb96b091545ad00cb18fd02e66ee610000000000000000000c3207a9f398c8c900c55afa217bfabe300d52af01b06a69be00cfdbf89c11c955c00d3a44f32ae49cef00cf4388a43c212ad00d303417fdbb513100cd66c63409b332400d10a8b741d3711200cb3066cd5878eaf00cd6deba6b62947700c7025d6363b952d00c3ea997e2add07c00bb68608590fd7680000000000000000000cd5907302e4466300cd620cf81d89e1f0000000000000000000c9ee4383fdaba0f00cb1a60438c9cca90000000000000000000c325b3a191657e300c55d865e29d921300d3911a5266bc39400cfddd3fd537849100d31b9d56ff9a09900cf44d5f3b09a72b00d15f56b14d93e8c00cd6851f3b8dcd2600cf6bd074a800b0600cb31d233c47627100cbf8dd0ddc5225600c703c7f6c59c1cf00c352d60541067b300bb68b176e7d6c5d⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨626,91331,0xc9ad0e0c48efe5a000000000000000000000000000000000000c73d7899665bf93000000000000000000000000000000000000bfcfadfb809869c00d185bd6e4db0e8e00cd331f74cbff68f00d10b423fd1862c500cb96fb8bb537b8d00cf410e5262094cb00c9b60b9e54a5e2e00cd416d824155e6d00c7633e31c031af900c9a878a49df399400c1e7c63a29053b700c1120fed3f85ee100b757ee647be51da000000000000000000000000000000000000c9afd748c64d49b000000000000000000000000000000000000c73fc9c46a561d4000000000000000000000000000000000000bfd68a15071334800d105ef2cf99ef5a00cd34f76868bb39300cf6956d375a775700cb997b2165480d500cdb3c85084e1dd400c9b8dc6990f23db00cbb743d9517feec00c765aa000e5d4a100c9250437814256500c1eb9ff11d4a0c500bf7cf6d21e4575400b75322a2c437515⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨677,92877,0xcd4420c659d171200c97c097f63d6e3a00cbb6e75bbf64b7500c7ed1fb209504a200cb019bd9eb27ba600c5fff6da3213c7000c7f01f6a92a0e6b00c37c90ba386955e00c52a768ddb5a5da00bd6b81a8415297000bb73e57c477afcf00b1ff18caed057f9⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨494,94774,0xc3017de3d14b58b00c30a8cc9ebb1a1100c3107fc6728540c00bf21df73351511e00bf57afe9742973900bf76598d4debfe344b5e7c2a77b073a900b93d16afeb1320300b9ad9d580c252ae00cb1dcc6bae1d4d800c5bb99ef192ab3700c9772e2e99fce7e00c51771d4185ff7700c7a56cd9ba5c1bd00c3148d602a0449000c5792a3b4e2547000bf89cea6edbd00c00c184372a2bbcb9a00b9f27b41f31593a00b7df072fe78b63a00af52c1edf8d73c800c3063551a4ba86200c30f4437bf20ce800c315373445f46e200bf29daf9e7593a300bf5fab70266d9be00bf7e5514003026944b71c0eeb44ff25400b94a05d514e80b100b9ba8c7d35fa15a00cd5d4b361a6c0ff00c5c21fa86a26a8c00cbca88913472f7a00c51bad829b3091300cb0186b44cd1a9400c31944cdfd7376700c7ccf57d3b21cf300bf91ca2da00129000c3da76ebaa3447800b9ff6a671cea7e600bb24b9f4560e3d900af6f004dc46e8c7⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨833,96392,0xbf164d25fa84fc800bf1fb620ed527500000000000000000000bb457849dafd36c00bb809b7883d6a1b0000000000000000000b3693ec5b2fdb3900b5919396009c08b00c73cafa358499df00c1e811e539ca86a00c598eadfd24a76700c12e48d10c0969300c3c4953af762f9700bf26462faa069a200c1973da04e874b800bba81b240684f3000bdd00a687b671b900b72627cf762a13200b51a6b3bbfcd1fc00ab908f64f2f09dc0000000000000000000bf215709962900100bf2adbf07dec1570000000000000000000bb588a136c29c7e00bb945116aecfc070000000000000000000b3d822b401ae62500b5bac0aff42bc5300c9830b28c286f8e00c1f76519820b12400c7f3c40e4c22c1600c1385741ccfc23000c71490f1388c8b400bf317f05158af6600c3f1b7714bf99aa00bbbc38b831d549500c11b915c38e8d1e00b73bf6738c2fd4f00b75929cea609d2400abf1d246d78f5ae⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨941,96948,0xbb34eecf05754ce000000000000000000000000000000000000b78db8526c8a006000000000000000000000000000000000000b11efc8db05465600c35632c7c0af49500bf070d3eca2aae900c1b813bb2d36aaf00bd44e628015d20500bfe742ecc2b9c2c00bb3d0e37cbac1b800bdbb2c4a495498b00b7c8bc40ec2048000bb05022e473f3ea00b31d2a94583c88700b13ee0f51743d8c00a78597fbb5ca921000000000000000000000000000000000000bb49409b15c9da5000000000000000000000000000000000000b7b288e667fba6b000000000000000000000000000000000000b17c1914a35859d00c5a2394fe19e3ac00bf14a8ed1dc4c2800c50cec8eb17118000bd5703526d1736000c329c1f58e3e63e00bb5197a0d6af63f00c10ed0e0a52fa2000b7eeface620980300bd3eff0a4f536b800b348e5f79ef829900b385b92f8acf0b900a905c64f701af2f⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1126,97058,0xc1c1e940f8fd03300bb30c6af5991f5f00c120e6a5c94f50400b97a5ba0ca2579800bf3ebe4d1a8425800b773e86ea70607100bd1dccacfc9263500b5076bc974ed97c00b93f7b45a9a38fb00af29812683942da00af798a126179db900a3dc14082eafc16⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨649,116665,0xb55eca6dad9f25900b56c9f782a1cd2d00b575b51fb24ac0f00b14cee22dfa8f0100b18a0e38483062500b1ace248cfa6c9844a90820ac503d4fe00ab4a1c3a786e9c200abc015823da385e00bf8ae23a8818f5200b9d39683c1de2ce00bda5b5dae5d185200b7ddd7db579d2e600bb7f08564ab842500b57be5939bc80cc00b9192ed58f0676c00b1c2fc196a3735500b3f7f5d30f9800100ad042478ca93cb300ab1aab6c2d08e5a00a12098b9490fcab⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨294,113984,0xb16eb9add38b1ac00b17c1d38932c9b40000000000000000000ad7681d7012ffd200adb9f93a7faad870000000000000000000a56c3ac2fd04a2200a79508a44ac536300bb7f2e6f325bca300b5c35615a1feff700b9a2deaf51e983300b3d8ef1cf95161b00b788682f078001000b18577af7cedf6400b52ee58e5d67d5600ade7068330f8a9f00b13007699bb3f4700a92c2f4cd5ed94100a7355c5c3e70dde009d42a8b8660b4bf⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨319,112301,0xad934f8a5ab0ad3000000000000000000000000000000000000a9c70fae1380670000000000000000000000000000000000000a314c7062659fa800b78645ba9e22f0100b1cb67715ec7e2100b5b1b5d36856ca800afea74642bc9f1e00b39f90fc290a0a300ad9e6833c43627c00b1495e73d1ac2cd00ab05468887da3d300ad54217cdf2a7b900a5194f9d928f4a000a354cfab8386d4d00992df3992610f4c⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨349,111549,0xb39dee41b3ca17f00ade4f15c3d4edbc00b1ceaabd8df62d800ad044882674d13c00afbc7a95143487800a9b72bc27354e8800ad5b4fa7d89675700a705dd235d5b30100a94ff99a1e40762009fa0b5537baae67009f4510a0df627af0093d5debcd3f1cb7⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨313,112316,0xa5a0b623dd32b0900a5b04083eaedda200a5ba7565fa4562600a1871a5a1dc869900a1d12949b2bb9db00a1fb5bd4b51062e449909b12a99033bf009b662a4705998b7009be728ffc672fa700afbd256afcc634000ab01d8b13c812a100adec42ddf26231f00a910f2536ec49b700abceb6f36726f7900a5c16989bef57d800a959de574eece3500a30b115e606342800a52ab0b4d8ca34f009d1b0d96fe33d03009b270ea233bf659009130691479476a4⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨267,113303,0xa1b638a37b4622b00a1c5c944ae8a56300000000000000000009daf385b680962f009dfffa3fc1849660000000000000000000958cef4eea8797f0097bd35b722157b900abd53960912cc6e00a70cc356d641f5800ab017fc88cab94e00a51a99aed348f8600a7e2e027d78dbc800a1d0a698dc2367200a56fe5e10fa1c1f009f1af7fd238bd4600a1620d9f68f944a0099492275e0f5b8a00976058cf83d58c1008d62f46d37691f2⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨290,113507,0x9dde2fffe8a69540000000000000000000000000000000000009b03c9d46bdced20000000000000000000000000000000000009333c5e9a3baa2700a7ee928ff4eb2b800a31942846b4801100a70f713c8eced0000a128465e34f8cf200a3ffe7e701f34ea009deb46524ca556100a18bec32064b638009b2bbf3c94f8ebf009d8a7d07feaa8be009537ca33aeb85fb00938aa604108015a0089516542decf682⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113607,0xa507c5965cb2c65009f29d2902f5cd6600a32131784ea153b009d3950f9b492b1500a10fd2a07b8b89f009b02168c30093aa009d9e1c6c1b4afbc00972aaa16a65c8dd0099861fb2cf5d24f008fd32629c375818008f6ba82a8ea8d400083f5b58d0d0d82e⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114351,0x95ec82b25177d420095fdff455c98c6c009704d55b16fed050091d025647e1a4cb009310ceae62d87fe009327d5d6293f4bb00894f5972963d2d0008bb4d3c33f69079008d1dd6b1ab3192500a1176d3a3868ec2009b3aa46ad7dcd75009f2f62825b1856c009946d1ac9a36f47009d18101cb99b381009708b28b51d911300999b2ebdc2128430093364ea7b487e38009560795be20bc12008d489a48fe1bec1008b43c50497d8aec00815f929d0072062⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114764,0x9303aa176d953f800930c8e986cf576400000000000000000008f02faacbfedcd6008f306f90a4cb9e6000000000000000000085eaf69172923f4008916b5b1858ff6f009d200504768be72009743d164782ecbf009b3838a8d0d907d009550543f7b41b3c009921cda2d8c2fb7009312addee3bdc5c0095b635736f10f74008f4e4e851d793ef0091a70dd4c30312500898c9f84dc545070087956667c69e6b1007daa95fc6b179cd⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114237,0x8f168ae58f56ef60000000000000000000000000000000000008b2f6853617f73c0000000000000000000000000000000000008339fbc453b9f1c009925f3c1dd676dd00934a9fcf34d1dc6009740574aaa46d5a009159da02f54cdb700952c8877a01fc4a008f1df695af4c3170091cf5396affb216008b5cf96b0b0247b008dcdbc2bd3563610085687bca60c1f4a008326f6856680e550073a7b7362c7cc90⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,113865,0x9529e7bdc9af41b008f4f2053f18611600934541889873f34008d5f0a63d64bc540091306e9e9cb513f008b1fc6ed4903a9e008dcc6339c21a0b700874774d697a699e0089a4faf0aa9ef4f007f792b4b947ae780079536c70b301a0d006b6c27cc3b4afaf⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,114816,0x85e89a9d5289bfd0087019b85ff4e4dc0087092422520b1ad008180e85875106390081f079f970f8f1d008313b3b32bcea030075d8b26c935797c007b1dc890747a89d007b86ec5505a938300912aeee9a3eb1b0008b4f1341e1f9535008f41ea99012788e00895889b78668648008d23a61c03d8df900870e46400ef245300899b3412b4ac2500083250d5d8f023f00085328bf934bcb5c007bc514c2ef44773006f740ebef5cde0e00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,116458,0x81c9b1832d10af40081e08bf022e81d900000000000000000007d664e1b9e85c88007dd16a111b3e052000000000000000000071640e2e8801ab1007726b0e3652dd8b008d1f8e85fb07f1a0087405b53c43f6e4008b30f3a798a2b53008543dbdc501229800890f6af506bfb3a0081efb23ce7abf2700857d19a7f7b43bc007f09b6f4ba1e4d4008138361efcd4e3f0077d356f521e419c0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,117502,0x7db3ba0eb56e6790000000000000000000000000000000000007978c7bbf2245050000000000000000000000000000000000006d6f273844a2cf500890ca98025a92de00832a269e577162200871a809a4f665b800812ad5e207b11360083f319d73afcfc0007dc4f275a48282d00815e9ab7b4a63260079d94b901e8a24b007d2ace34dc5f6b10073604bd998bdd7c0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118240,0x83ed7ac56aca703007f1113bb2ea19c800830185162826844007d0f4cad203e8a4007fc10d84b0dc92a007992684f085de29007d31ce8bd12b7df0075779293d1288770077db0f53e7fc1230069b6ec587099b8d0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 27779289771533186855828392466486392551189032025313498132121116

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N35
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
