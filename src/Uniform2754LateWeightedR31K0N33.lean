import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N33

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,33,31⟩
def factors := Factors.ofNum 5314 9934 5998

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d537fe28a024ce100d537fe28a024ce100d537fe28a024ce100d737fe28a024ce100d737fe28a024ce100d737fe28a024ce100d937fe28a024ce100d937fe28a024ce100d937fe28a024ce100d185fdb2c82e01900d137fe28a024ce100d385fdb2c82e01900d337fe28a024ce100d585fdb2c82e01900d537fe28a024ce100d785fdb2c82e01900d737fe28a024ce100d985fdb2c82e01900d937fe28a024ce100db85fdb2c82e01900d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨550,65538,0xd5c08f52d1ecd4700d5c14db64658ee00000000000000000000d72164506b19c2e00d723f85c70107c00000000000000000000d73ce588fcbef3400d750b55e798536400d9056c673aa876700d3fc38bb837353500d95cee62a459a0500d5534d367b86b3900d9d108efa7b844600d5c1cf6c238f11200db34b02144a30cb00d7259b3405ae50200db907f1550c7dc600d75cd55fa59ec6700db9e13901db8c0200cfd5924bfc10d5e0000000000000000000d90dcc00be92b7f00d90e3f709bd1a310000000000000000000d95beecd57e524600d95f0f34ab2a1470000000000000000000d97c288d656aa9000d9942ee4d7e955000d759dd01f6aef9f00d731dcc7e7541ae00d7cd98c9f43028a00d7984c716a14a4d00d933752c89e460a00d90e8e161889ce400d9979bff5b2ace400d9610b1cf8a8a8600db069678867468600d9a2e2f443d394b00d9f93b3fc010e6f00d1deaba807d57b2⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨699,65538,0xd716a5e5c56dda3000000000000000000000000000000000000d5e5cb56050bfe9000000000000000000000000000000000000d392c8a306eb4ed00db194419efcbeeb00d70264f167305db00db306d6ee8a3a2b00d715b1004a8c2f100db3b7eb064c8cb700d717917ec961a3300db2c6a4f0db01d300d5ee14bba9835c500d9bf34278707a2a00d3e4dff598ec6b200d3f5db57d70149800cbaf39870edfc3f000000000000000000000000000000000000d94f2b3b10c4b81000000000000000000000000000000000000d923e7fe193eb27000000000000000000000000000000000000d5e059766c0efdd00d978a8f6927ca1e00d93705a3644c77d00d99847323e5cfe800d94e2a3f35c7e1100d9a7db9f476e0fa00d95048ed6e7fa8200d994bbc5e45403000d928ee3eb20ef2500d92cf28245c7f8300d721f2cf4e7e1b400d33fa974c604a8400cdf637f63c2959d⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨512,69716,0xd978e02a2efee7100d92558acccf306000d95925eb0afe3bc00d9072fbc80852be00d923a8ef240172500d7a231d5237cfcf00d7af28d157c224800d70ca8d3f34e15600d5c8563c8b8acc200d35676b687d64e900cf2bf5d164266a500c9412bd1eb05473⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨376,77733,0xd55e4d3cb376bde00d565b36a19059e800d56a8f74b84dd2b00d33ab2902c9b58300d360b008b83bdef00d3765579850e8cb40cb5530fb3f40ace00cf1517f8ceb630800cf7f1b0fda4bcbf00db97481434f09b600d755c22916b61ac00db4a7db2b55db0c00d70ea36b38c290a00d9e3745646ff01b00d56ddf0358d978f00d92c7b6d64fa88e00d38411dfcb95fe200d5feed1f349d1c100cfbffc692fc2cd100cd9acf7ec10a98c00c5320d952b00be100d55f26abcd84f9400d5668cd93313d9d00d56b68e3d25c0e100d33bbe921f47b0400d361bc0aaae837000d377617b77bae4c40cb60adbbfb8b13a00cf16d0d7354017f00cf80d3ee40d5b3600db159431cfd65d700d756760162b9d2e00d9c4830582af13100d70f36a082aa79900d94c41a938a5ddb00d56eb87272e7b4500d79fa9dbcc92e5900d3851de1be4256500d5648bdc79f8f7300cfc1b547964cb4800cd124f4e1a4a67a00c5354a0f35dee5d⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨606,83409,0xd3061ae1f4e28af00d30b91137b57ee20000000000000000000cfb7c0d5238acb100cfea53311d6b4410000000000000000000c7fe6de36b28c2a00cb4e02ea025228700d96f3106793827200d52bffc28790c7200d91516efb048c5100d3b85eb26b7d9a300d7759da471b160400d30f598465d32de00d5abcfb92692b0500d105e774b9aca0700d350e89963acd5d00cbf9db61f82346e00c9bfe50b9d524ea00c15480a81cb58610000000000000000000d3076b11470122500d30ce3c667b7aea0000000000000000000cfba7a04b9f108e00cfed21dd31e0c340000000000000000000c905b9cc1d551f200cb512f07669acff00d7f6f93ac67c30100d52d4f0884b538000d77d6ef006f9d7200d3ba5e2ecec74e900d7021477cd7242d00d310adedcd9e96000d52941e3ecde54c00d107559bf90e52a00d1d785aaf55d6a800cbfd5a9aef733ea00c93a9341aa3929a00c15553a4be0faa0⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨645,87044,0xcf6833b04441211000000000000000000000000000000000000cd253abb9154fcd000000000000000000000000000000000000c59c444ea35586300d7197290fd7f16200d1c441b62f6949800d5963e7b68e9aa900d13c9cf9f2224e600d503a6e9abf45ec00cf6e803ecec3c5e00d3169c1a0f541c600cd4291b85edcbaa00cf8bbc76d49b00700c7cf11c63730b2100c5f354321bcaa7000bd3672226929035000000000000000000000000000000000000cf6af2b2a45bd18000000000000000000000000000000000000cd27cf48fdc1d3c000000000000000000000000000000000000c5a578f4d85bf5a00d582ae0509fb2f200d1c75b1caba28d700d5188d49da1933700d13edbd1105ff0700d367fa16b6e80dd00cf71458cc3f47c200d184bf7ff8e595200cd453fb840c1a2200cf167b84c6cb98900c7d43129668727800c56257858228eb000bd37283e4d39902⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨706,89915,0xd30b00b5d787dc200cf3672e3502ff4c00d175d1bf460195000cda1977cdb46bb200cfc8579f7c075b600cbc5aac6c05590500cdc93eaf0e4562f00c961af163e88e3100cb1ab94d2830d8100c3457f8189f32d200c151344d34da6bf00b7b9b03c99ed53d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨585,92918,0xc7d427345a77c3000c7e434e5e1618c100c7eec006ef6f4d900c5089f5ff8b06ba00c53aa2bae4a95fd00c55721e83b00b3140bb9c6dbbf07fb2c00bf19af0d68d80bd00bf7e71ac02f5e3e00cfec304c880cb4100cb8121853dfee1200cf49913adeb128400c9ef805752375be00cd7a512ad9c996c00c7f5eeecf999c8a00cb58843d3464f9500c569372a39c219e00c7601823a4d992c00bfbc1c319a054a000bd914cc6db5214100b51d4558771b38e00c7d82a71f0b9e2f00c7e8382377a3ac000c7f2c34485b16d800c50c1469be91f0400c53e17c4aa8ae4800c55a96f200e237a40bbbd4ccc2f2ff8300bf1f2050616a63200bf83e2eefb883b400cfdfb9a4d01e85600cb83c72969b8cc300cf4364143a68f1800c9f304c56b5461c00cd75601b23692cc00c7f9f22a8fdbe8900cb58204fad4cd3700c56cac33ffa39e800c76b319a58f09ba00bfc18d749297a1600bd97fb397fc5e4000b524ba8cb47c10b⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨558,95448,0xc3fa19965ed01aa00c505866c6fa70260000000000000000000c124de78181309d00c15b7249bde2b480000000000000000000b93a6d180a8c8db00bb614a6bcb245af00cd19fd025bcf8a400c7b4676b9a7105000cb6f7970f7752dc00c710c3833ac731000c99a06c1b5e615a00c50b6efdbc7a4a700c771d69dec8d70800c17fe987336e48e00c3a06a20b0d468c00bd0409bbedf03eb00b9f329679feeb6700b15107f6b6d188b0000000000000000000c506ba86e6a24c800c50f4008c6357250000000000000000000c1352e4ab40caf800c16c09108eef8660000000000000000040b992ca12061b4f000bb80be5ee45dc8d00cfe2f240ba1d41800c7c1f87d99a302300cf3aad4634675fb00c71996371ae090700cd5f1d7930fb9ec00c51530b1a14897300cb3cb3800be8be400c190ad545f4407c00c76495e12e6c64100bd144707b18c88e00bdab719cb47c32600b184d26b905776f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1246,96642,0xc116bc6e8fc9227000000000000000000000000000000000000bd6215038e64362000000000000000000000000000000000000b5ee1fc4714edc800c93435c9f13a1db00c3da7dd80d4c16100c78d4a8474d747700c3258f47ef9a4d200c5b80de1f73a7ec00c11e16ea6e9df1f00c38e96a08648c9700bd982a4264bb2ed00bfcf9c6cc9484f500b7f1ed8d4d4b78f00b70ca630630349900ad448f292133e2d000000000000000000000000000000000000c12b3d52b43c6fe000000000000000000000000000000000000bd86cdff9da7279000000000000000000000000000000000000b751c8a591ddc5b00cd07ed6f85897c300c3f67b8f8e138b600cb5435a79cedb9300c337ff915d9384700c978d42357ed1f000c132c38fbe7127800c755520c45fda4400bdbdea9f870b81800c38d003b47fce3c00b9234ef486e52dd00b9cc19df7e92f1500adc8d48bd83b0eb⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1412,97111,0xc91b928ad233d7500c1163f9adce5a4b00c76bb3e2fe476ef00bf58feb26c4bebf00c58fedc07a71d7100bd521f99b9c56e800c3642180afb242600b9dc194ee22aca000bf88c45e1cbbc2a00b50d95070c3ee2500b5b869a2b67a5dc00a9a7c3ac8a5222f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨825,117843,0xbb47a12cbd4f63b00bb54b173a49c02c00bb5d45e08f64f0400b7335d15a26ea0a00b76c0573dad228f00b78c4dd7f59ebc840ade675dbc34edfd00b12e2fb46e1e12f00b19a73e35b4283800c57df64c8183afb00bfbf3d7054e50ef00c393c7b156c2ae800bdc43ce2a49303800c16a9f0f94130d100bb631e49821f7df00bf07258e7c7fcd000b7a0ca213a2d38b00b9d2fbc8efab31b00b1dcb66c477338400b1007a96174009c00a5fadcf43340f74⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨289,115042,0xb754bfbaf15396700b7614f186d546170000000000000000000b358123a137aa7700b39681f38a6ef8e0000000000000000000ab444e800201b3f00ad6e5cf1d072a4200c170f88849f3da300bbac1f0bf2cd12b00bf8f8e67feada3e00b9bc50b2860d1dc00bd729a9cfb2c63800b76a15b5c2b775700bb1b3fe910d504f00b3c03436d7367f400b7196c5d71d654600af10bdbb8f457aa00ad0f2e45974b0cc00a3149cc04fdff2d⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨318,113264,0xb374e056819b06d000000000000000000000000000000000000af9f9e4881361e7000000000000000000000000000000000000a7e63645d3f50c200bd751d40547806400b7b0d855da21a7700bb9b0ce7af7fcea00b5ca0724d0f847f00b9863d95a7e15f100b37f3bf1de1080800b7324f1715c685d00afddf2cee6d3ac600b3388d9d52cf71b00a9f81414fc2763b00a925e1ce63d4290009dfcc47e080ef4a⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨350,112479,0xb9894637100ddf900b3c61febdd475a300b7b3d3f98a536ff00b1e33797fcab24200b59ec752390429800af937a87144d7dd00b3409e93da0234b00abda8374db8e79500af3146126242f2300a56ab4af4d5b39500a513c671a106175009979c7b15947825⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨316,113287,0xab7b119dca8c0fa00ab8958a934eaa2700ab92b93090be5a800a75c857c35d6ee700a79f9edea12d0cf00a7c5da4f17f85ea409db97470891344000a13374bd450a87600a1a3bbf2065326d00b5a413615d98df800afdf940d22aff6500b3cc583856634b900adf6e2303ca809300b1ac322086d79e300ab991ca763b3b2200af3bd7db598f38c00a7de1d1125f5a3000ab0a56a21338b4b00a1e87306d8bd0df009fe48ccc37238720095e8e8b2a60bcd2⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨265,114362,0xa78a1f122131bb800a7985582751bfab0000000000000000000a37a849bb746e4200a3c33824d3a5f4100000000000000000009b46efaf455448d009d79c65c870b67000b1b731da240f1b900abefa317fdd367c00afdd4997424434300ab01de04fce558a00adba46639052da400a7a24190e14514100ab4bf7966c3841600a3f3cfe23a93b7000a73804403349f21009f1934f9fea78c7009d1fdef6940a07900931b42477ea1130⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨286,114650,0xa3a8f01be693e0c0000000000000000000000000000000000009fc2dbf76a4bd4c00000000000000000000000000000000000097f89d7a283ed1c00adca3fab6ded99b00a900a9ff3e3258400abf1abde94d546d00a70b5389a85884a00a9cf563a626fd1100a3b4cb0b0c24ba200a760c47d234127500a10527df516b50b00a357afaddfa3685009b0675c41a478ed00994071ad7e79844008f0b16a2d8398ae⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨309,114804,0xa9e34641a99bf7f00a50cb16d3fa6a1800a906008a179915f00a3175ef2fca4c4200a5e61763c35bb7b009fc54da5372af2400a36c5a798265a31009d009d8d2a32b41009f4f7e5cf53a1b200957e432b714874a00953225897f426a500899576763ff89f7⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨260,115855,0x9ba607a969092e5009bb6120f47827ac009bc09b063e6a5bb00977ad506a4f6c060097c367fa92810760097ecc2033daa412408dea5c034602d4b00914a7989264221c0091c0ce88e06317000a5ff02d7554d9bc00a118f53cf96c7a700a511a33887661e2009f1faf1e90a8f4a00a1f078a17ef2335009bc7c872c911cb7009f64ad13f962bea0099037fc3dbf5d7e009b261061ecca1a70093049d0d12daca300911463cf2d63a660087132670aa1959e⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨212,116793,0x97b62b3860d85e80097c60c2c9ac4cbd0000000000000000000939e0101da087fd0093ecc9949364fcc00000000000000000008b7296b6ad57325008d9cfb8cc80117f00a30830df07e2cd1009d1fb7021ba36de00a119229292ce8e5009b25122615ed6c4009dfdf21164a4acd0097d1225f1c101d4009b76f528c4768e5009510b85ceac4f5500975ab9982e54956008f30654a7350283008d4f7b37511d55f008343fb8c0369676⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨237,116809,0x93d99716866d70f0000000000000000000000000000000000008ff0cc04de8ce6900000000000000000000000000000000000089206b9468cefdd009f119f7cb6b6b1c0099287581b89604f009d23c2afb25917600972f2cb07e689a5009b0ace77c5568570093e6cd1b53eb65400978fc65d59d45ca00911f35e965495fc009381556b824fbe5008b221f638f878b50089788edcd30a7d0007f3655e232853b6⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116692,0x9b1f9897a692212009535f7d6e8773ff009932eef0eba325000933d4ed0522af510097188e0c1af91dc008ffbdcd7a5e097d00939f8c7b0029833008d1d6ac005da8e5008f7d2820e6e81510085b6992429f853b00855e5e3c7a4c57c0079d1fbd0dd14cde⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117273,0x8bd54fa47fb2488008be6841e1e42881008bf1ff71611527f0087a55bb5f5024550087f3369a6ae4a5f00890f9cf96a39e9b007d8e2d89c0c17d50081603f4258ea95b0081dedb04894d251009728fd74454357500913ee8b13af6bb3009539d980fac9423008f4238c7d8567e400931969410a36fe0008bf999f4c45c3fd008f903ef1bd7b21c00891d7176b1cf9f9008b482239604e838008317940368301a5007f5e5b4116ede4a00711214b4e699974⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117867,0x87d03411f64a5b00087e15c593bafafa000000000000000000083a7751521942740083fca51c39d541f0000000000000000000793680118d1b73d007d61f8a6456734300932430002b50e32008d38a9112f1930b0091336836ef2acc6008b3ac4f34eb26d7008f137ce2bb6f2ce0087ed2e892fcb178008b8ea569bf682f600851a56214398b36008762eb738c1d2f3007f1a7390e1ca04e0075d0263df43ee640067a7ef80bf0fc3e⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117896,0x83d5c0d554d268b0000000000000000000000000000000000007fc8e966ff1ba9d00000000000000000000000000000000000075329a1f03ebac4008f1de973897d79c008931e685cb30ddf008d2cf088f4287f70087344ec271db0ca008b0e4744b7e7f000083e3869a712c58b00878851fdb19c71500810dab83868c11c00835c7e0f3a1ce3a00799bdf5b3f8fc21006bc3a1a88deb16300000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,118205,0x8b16e9fbf6d183d00852a139366387590089242ca42378e4200832a6ab91179eaa008702fe5d539f5f3007fc9578d63cee2b00836967627bb8fc6007bc7f97586b08dd007f1827bcf245cd400716453cef8c1b400000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,120036,0x7b5f57ad565c65b007b747cea45704b2007b8075e876080400075b3a7d24f313a2007727819203a678000774dbfa747b75130067b84b00fd3db45006d0d34c24aade89006d708934abc9c6200870902f7648cdba008119578966ffe5f00850f78944836de6007f119716d5e4b480081cac3977a18522007b889e55018d675007f20c495498d357007765e88e6888688007936f5a97719bbd006dab4257263ed3a0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,122816,0x7723424ab268e0e0077347480104b4720000000000000000000713fc93f00e68cd0071cc8b5cbc9799e0000000000000000000634ba5b833626d700691598cf0d06d690081d8abd59ddcf5c007bf0cc75e3691bd007fd7ce200e9ed350079d4e958482d046007d80c79a080ebc100773fd6357a3f8100079d494675e5960900731195a584f06d700750daeef9aed1e60069b893870d17c950000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,125212,0x71e0510674d92bd0000000000000000000000000000000000006d186333c76059b0000000000000000000000000000000000005f55fc00318e9c3007d8f2e71988078a00779ffc3f7d4f5b7007b863f12de3aea200757f9a2fabea129007935ee881af445a0071f857791a82e0a0075706333a42bdd0006d8f3df99f55f17006fc212b6643326600654bdc58f2181140000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,127257,0x7942dc5165bc0e500734e063cfea24aa007735e6a23573ee500712d88ac288e7cc0073df0412e3dfbed006d7c5581b5f9060007110c39eefb3f550067f9171a7f8591c006b457f1643fa738005b98d5a00199b530000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 10420109436672439997096649071666480819850119814450136648017569

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N33
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
