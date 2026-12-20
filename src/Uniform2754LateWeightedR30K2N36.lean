import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N36

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,36,30⟩
def factors := Factors.ofNum 5217 9570 5878

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d52c8f91c6088d600d52c8f91c6088d60000000000000000000d72c8f91c6088d600d72c8f91c6088d60000000000000000000d92c8f91c6088d600d92c8f91c6088d600d177b376378ab0c00d12c8f91c6088d600d377b376378ab0c00d32c8f91c6088d600d577b376378ab0c00d52c8f91c6088d600d777b376378ab0c00d72c8f91c6088d600d977b376378ab0c00d92c8f91c6088d600db77b376378ab0c00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨474,65538,0xd5c31b102b3b4a8000000000000000000000000000000000000d72534b516c3fd7000000000000000000000000000000000000d75280dfc7da71d00d90676afb46eca900d3fe3afc7dd9c5700d95e518943ca6fb00d554a473ac2461100d9d2e5f737bfe9900d5c39cc608716da00db35f69eaf0835700d726d78cac61d1900db9256f5ac2a19600d75ea0e0f3f401f00dba121a2694dd3d00d102d90dc22ddb2000000000000000000000000000000000000d9053042b7e5a67000000000000000000000000000000000000d9535c2ff506b69000000000000000000000000000000000000d98718f43005c6c00d74e841ca675e5200d72797b85b6ccd800d7be737b9466ff500d78a96fa5e9697a00d929611786f559e00d9057c067a43ada00d98a4c941e5070800d955457bee3f67300d9fc47ff7cda53900d99543178e9a63b00d9ea9cb44f1884500d1fd670ba33cb85⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨718,65538,0xd96a2e895032ddd00d92b86f2d58f0b000d9889b4f67b09de00d941e356abd233700d997bdc4dcc65fa00d9441fc3e72a07c00d985cd846c8dace00d91eae82ca0c91400d922fdcd33b785a00d71a4c1a98023f100d34983030c1541500cf0cc37e3cc1d14⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨451,69668,0xd789a18ed01ac3c00d78f5da685d28e300d79321da0a42c6d00d5be4a48bd6cb2f00d5e6d4289112a1a00d5fded54654197a00cf4e3934b574dd300d1e9208e53c432c00d34bf3619b8c91b00dd45a0f73487c7a00d91c29e39b549a800dd29496db567c9100d7fe16946c1ddd200dbf4e515596030d00d795b2c16cc471400db70a26b1e57dfe00d7064acedbbc76400d9894593c1c2a2700d3816eaec45347100d3141aa5abc0b0e00c9384caff8a11d000d78a6be451c4d0400d79027fc077c9ab00d793ec2f8becd3600d5bf7435e04a25d00d5e7fe15b3f014800d5ff1741881f0a800cf53302e552195700d1eb9c0b239a8ee00d34d31200377bfa00dba866cdd5f624b00d91caa4198101c500db84be567d611d100d7ff04074340b5800db488f5c264fe7700d7967d16ee6e7dd00d9e5f132b16b15a00d706dfc56d2b2fb00d90437c805a839f00d382ac6d2c3e75100d1547e78d0c1ffa00c93f7c8f4a409fe⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨565,77419,0xd5640102dcc3a0500d569a62f98169210000000000000000000d35bf1c418a111c00d37b5aed54c36490000000000000000000cbdc874bd3a528c00cf282db92ee356300db8cc8dabb95d6700d74d708f940c36700db43fe633a6dab600d70a18789f55b5700d9dfe4304dc1c9d00d56d8b112ef17ab00d93208d284e28e500d39007ba0acb07400d71299a9dcd2c4400cfb8e0bd2555e5b00cdad61e2ee352da00c5644c882d2abf20000000000000000000d56581188b357da00d56b289c2ea97b50000000000000000000d35db218998eb7700d37d273319f167c0000000000000000000cbe46379850f25d00cf2a86a3732fc2d00db0471411e2da5600d74eb0721ed54c800d9ab218ad91676100d70b20e030cf1d100d93d636a546f3a300d56f0f15cd7e86c00d796e3f79ff360000d391db93d81a7a900d56ecd14828c35e00cfbb758d2f7640000cd1fef7981c053a00c5472355e3a05ef⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨579,82856,0xd310295e415e6ef000000000000000000000000000000000000cfe698a0d70cf1c000000000000000000000000000000000000c980d8d15ec5a9000d96ef01bfaa0e0f00d52c8d7afc0ec7200d916def9cedf1a300d3bc8a6c9530ac000d77ae363633951600d31416563435fd100d5b2f721f843aac00d1076c9f5adfb7300d34df66627d3fb900cb9ea36b8a78c7600c9eb4d1215ab71000c13d0d3043585b9000000000000000000000000000000000000d311de94c260f0c000000000000000000000000000000000000cfe9d0ac23546ec000000000000000000000000000000000000c9823f6068ed3e600d7e3fb81704e5e800d52e4f14b3d746d00d7719ecc754ee2200d3bf347f20a3c4200d5f80b90e7ebb4600d315cf0a37a696d00d5231abaae32bdf00d1091855e99d10e00d1c2306f04f13e100cba023f3ee8b9ef00c94cf5c33dd94e500c12cb9c3301f0d3⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨651,87086,0xd5785330737217c00d1cc5007b2222c000d510520b94bf9dc00d140b6d85bf92e900d359ec0ad763ac600cf6cd3ab7919fa400d16a729b8cd7d1c00cd2d22b34f5ba3700cdd8aae04f669a700c72b3164f8300ca00c53dd8c0ca73eb600bbc1ea7ef782357⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨538,90998,0xcb8aa9a0e8edaaa00cb9792887b738a900cba00d19953c20e00c7d0f02b38fd9f600c9130d3043fa07e00c92b507d2b54de046bf8a6ce8cdca43f00c3060a82ca92a2000c362a889dbebad700d38400a3598d9d800cf32361c8be567800d30997931a03bca00cd936ef483accc300d139359d36712c400cba5d3e47e9909600cf264739d1679ab00c93ab5f51b9859d00cb3a1dacf9afa9400c39b5745d21e98d00c18b6ede1a77fc000b91cd5f8f4f1f5900cb8e0e1b6d8f07600cb9af7030014e7400cba3719419dd7d800c7d6f8edfd58c3b00c9161191a62799f00c92e54de8d8270146bfa8dd020dff50700c30b16cf15d3e5c00c367b4d6272cf1200d36fd1b6eb2d63b00cf3459aea038fff00d1fad7d0dc8345400cd96558c12e7f5c00d12c8e8f4a34eec00cba9385f033a66100cf1db370aebd25100c93dba567dc5ebf00cb3a6a5807697a000c3a063921d5fdc800c18601be996fd8b00b9261dd94128ce2⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨591,94097,0xc7b7d9798447cd100c7c5e6a7692baca0000000000000000000c50852e80fcd8f800c5375ddfe078a520000000000000000000bd296c3fd5ff3a500bf4cacacc9752cf00cfd3084c1fc8d5e00cb6b89f6ac7b9e900cf34fc418da60eb00c9ce0e72107d5f800cd5f7cae8efa69300c7cfb0bc8dc7c7500cb449263d594a0400c556c76b907951b00c77a95fd56d957700bfe691cceda053b00bddf686f1b441de00b5531a9b17a088d0000000000000000000c7bfb26d909048400c7cdd3b0d5e9bc60000000000000000000c50ede7f4bcfa5700c53e27632bb461f0000000000000000000bd44be07ac6b84000bf597c9c4da8b5b00cfbbca476689f2400cb70e8630aed78800cf27965dbe3dc0d00c9d531b929cbfed00cd51f35d4350df500c7d7ab74c3a153e00cb3af9d00dc159e00c55db83a01b9f8300c775dda3169d55600bff455588b4206e00bdd8e01dea5c61000b561735ce902950⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨642,95616,0xc3f0d4eac8ffdfc000000000000000000000000000000000000c145b669e919446000000000000000000000000000000000000b9dc863ffc81d7500cd088d6c6bc254400c7991b24d1d82aa00cb59055bcc3f2e400c70063f8162f5b500c984142135085c300c3fd57e4d94ef5700c7666178731b1f400c174ef156e5dd6c00c3acbb3cef39fb100bbd9db5de8678e900bb0d883ee12ed8000b14dda90e6c5ecf000000000000000000000000000000000000c504910aa908a68000000000000000000000000000000000000c15aec9594722fd000000000000000000000000000000000000bb19e5670d468bb00cfb9546cae83dea00c7a9e47881f13ff00cf1fc8c039b512e00c70b5debb39f51d00cd43b2ea52c421000c50ae6582e429ef00cb2aed7cffc2b7600c18aa6f43b6057c00c7659b8d2b6a54b00bd038e06fed75e300bdc1a319658735200b18e031f29ac3cb⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1495,96270,0xcbe825375298b7d00c3e37ac41cdc2c500cb3c1372804e10c00c32e180eb64aa3c00c9601b529e4a17900c12b5334a3d0f5700c73ee00b1c9078600bdaaadc17988e6300c3687019f6c114a00b7d59bfe732f9a100b9b6cb99f4f445c00ad8e128cbac13a9⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨872,115138,0xbf15380c5f1955500bf202966bf5260800bf27593ff994cc200bb091c00350eaa200bb3a0c902eb4dd200bb55ef2aca0ea5d46b1c8565b723a8a500b509e9f6c9bc65300b5667df6ac74b0a00c9280b8c01dc58d00c3682e8b9f5476c00c7405fe46788ace00c174f5a7dcc822d00c526c67aa572f9800bf2c3eb9f4ee64300c1b5ae58f5db49c00bb67a111b89325100bd89bac2b95e2f300b59f268f7f9ff5100b3dc8d5aeb3ee5400a9ef67f0f440662⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨300,112701,0xbb219b6398c774700bb2c31346906a710000000000000000000b729c3d7e15a1ec00b75faa589b13fe30000000000000000000af31706909fb10e00b147f5ac6ed34ba00c5223087f75246a00bf5d0e5f23bfb4b00c340c15d9dcb32200bd71c8001d7fe1800c12fabc1f2fb28d00bb33964c9dacc7400bdd91914c38b29100b783a98905af5db00b9de338edb05c5f00b1e28a61eb59f2b00affe6550abc8e9800a70b6e6af14d427⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨330,111161,0xb73e49eaab2dbb8000000000000000000000000000000000000b36a67343e74f3b000000000000000000000000000000000000abcbd9afa402aad00c128029e165bb5000bb639cf1f32afc900bf4c47bac2fa15500b97f6f037036c4300bd417ca6979915e00b7470e6de3c3b4000bb0133f79d2386200b3a03fc7e2920a300b70c62c145f9eba00adc86ef9e3329fc00ad14fface51972900a1f6bf7a93c662c⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨360,110450,0xbd3a2009e43d8a500b7776f85daa68a600bb629b1a988919c00b59706a6e18f65800b9581961216a4de00b35ae55cc6042fd00b70fc4f87d46f5900afa29fef437824b00b30ab9ddd4bc88f00a9590d3cf3900b900a90986e6b9f678d009d908efb3976384⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨330,111179,0xaf4a3b7e74e38b200af5681f735eac3900af5e91d9e7d644500ab3b604edabe12c00ab7692851ce4f0700ab984d2ee5cdbf846a1b876bd88e2b5100a52847ee888ba2b00a593181c727b8eb00b95230871af492e00b38f9e5ac4599d700b779def666d38a900b1ab7cb5821665a00b5671ffd44d02b500af640ff66bb1d6000b30fea561bd0ffe00abadb46e4c26d0d00addf6207355f68700a5d476f9f93bb7900a3e70bc245f4883009b0019ee0a7533c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨284,112099,0xab5d2607b2f7b5800ab6977d13fc84380000000000000000000a75e161c42286a700a79edbc6f30eb5700000000000000000009f48a43f3612f4700a170314e2a4b08b00b565a603794270400afa1d26b15e0c1a00b38cdf5e900620c00adbc522849b225000b178a01ecd0c9e200ab72111983d3b0600af22fd89a05f40b00a7ca2149e39531600ab1d57b1e0f7f6f00a310478f590506e00a1224b70a5a16e600972a48ea5135800⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨306,112259,0xa77f263fbbc2a16000000000000000000000000000000000000a3a78414484a1930000000000000000000000000000000000009bfe13eeeba350000b17af77bae1d1d200abb7754274061c600afa4bcbd37d416200a9d45cee328d24100ad91ae4d6c1cbd100a7898b45a7867e500ab3afd723652e3800a3e7d43c24f5f1f00a73ef1c24eb7ddd009f0204f346962f9009d45d709dc270a500931bfd14b8dda4d⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨335,112363,0xad96cf26507f37800a7d41f753a4300200abc3104d0a6d40000a5f230a0c0750bd00a9ad2025f83b96600a39fb41a34b333e00a74b22b7723f960009fe82c66165772900a33c50b492403e3009983cc9c083ea6700993a144e1710faa008dc3b59350bfbf2⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨300,113412,0x9f89f5efd26fcf3009f98abb986803bb009fa254fc8ad2e91009b6ee679f87559a009bb3ee59ab5cf8c009bdb438afa574584691fe367088f4821009550ae94493cae80095c8ba5b50fe54100a9b5fd3d53cd99e00a3f20662275213d00a7df8b890f4578000a304e8fc0d6d8b800a5be068c47bb1f4009fa8ea00d093cf800a349dfc9418972e009bf43917692b1d7009f1b31e4c74af42009709193aea7204e009520bb498ff05c6008b256542cbf6080⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨255,114401,0x9b9f60cd4b78dc2009bae19a5ce024a60000000000000000000979726faac69abd0097e29d93e81ff9700000000000000000008f801848b9e38790091a5e9b0721323100a5cd5398c71bf6a00a1037172fff7e5000a3f5867a1e246f1009f0e37bc9ee140200a1d1ebac108f7fe009bb860677084a4c009f6023333c6da1d00990a840ef1ea44a009b518db375d893500933669aaaf6845d00915a478a13ae29e0087587972a987257⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨278,114508,0x97c74bdc9ba145400000000000000000000000000000000000093ed85dd6d2ff670000000000000000000000000000000000008d2b1138618546300a1e6a0bd964dfce009d0fe57ce1b3e8200a108d21439487d1009b1c0a6fae11656009def8dbab749c1b0097d3b0553c55eb1009b7cdf547053de800951c35195dd550b00977a84ff9d1611f008f294f946840e71008d8674527ac5c1200834b34c48df5875⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114508,0x9f0442aba9ff008009920e7682e00ec0009d1b32dbc03df9c00972dbbf9bf4f5ff009b0872aa1b027030093ee558361a9355009790f3b6cb1d74800911d9a84e7c97e9009379b707a47d5190089c7c9ed3e322df00896b9126f615585007df882cce9daa2a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115177,0x8fdba89286ce301008fec67b82d732ee008ff794bef178067008bc174145287e01008d07ae00446fe01008d1db35b5bb3e3200834cdcd839ce9980085ad09da38bfbe90087184dfbf8e13ef009b1521e794e54c9009532e4308f8d79e00992adf5bb82152b00933cc0bd97a37630097126a7c9c905e9008ffefb683d0a094009391bdca610f5c0008d2b8a2931ee265008f5a403712e1bed008742075912405310085495c1e188de4b007b62e1eee1640c7⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115520,0x8bfa2f13c9019dd008d05a720eb2ea5a000000000000000000087fb30cf5df5987008929471e5c0da7600000000000000000007febd903aa641770083138ae71f921a500971fa565929833a00913e20e06414f48009535efc193932e9008f4895ad78c1fa500931e6507590a129008d0b8ba51255fde008fb032279a152ff008945fa0d1730ce7008ba3107e8146234008386d85af9ba91a00819f261d8618a000077b0dcacd254abd⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114933,0x8911d0bdd895805000000000000000000000000000000000000852b4d65cd31b3a0000000000000000000000000000000000007d3c5ba3917cf4e009327da230b8afbf008d47667b55731ba0091409d62a58136b008b54bd3d71f0a42008f2b92dc53777ba008919015f6694453008bccf54de89f75d008557512c340d16a0087cc7c224359555007f65c5e63960872007d3153fa042584e006dc1eb44f066211⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114540,0x8f2e265066950ec00894e71d87e11c76008d481607ca0378e00875c91ecb6a4516008b31d1a9ba6097e00851cf5958fcac160087cd697c0161f47008144a612a8fb8660083a663c6f8634be00797cae3ce359e3e00736dd29194166a700658eccbed8812d1⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,115508,0x7fe789f475e6d15008100f1d789655110081086791998cfba007b808e68ca2b54c007bef2b251faa9ab007d12d000a0f8268006fddbb71c68c91900752085ff9cf68b400758aa45b0f15ed9008b317d8ccd04cf1008550ea41fe12d2200894720445d2184b008358a0d9a95091a008727142a54214b800810d7cd15ef6f5500839ef62a6a6dfe4007d240395946ffce007f36370bdd8540f0075c960ee8f3e85400699e97ae077a0a300000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117189,0x7bcb6b65e546410007be22563a8f09920000000000000000000776883536e8bfc90077d2f34eb404d6e00000000000000000006b67d9206307aca007129842f7056ac2008727e2eca1345fe0081444d24d8f605c008537edc87d441e3007f4608965c0f8f90083144e79ff6e80f007bf136a5aa952e4007f82be30254924500790a4710afd6fdc007b3d52c17dfbc8c0071d7c9147343be10000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,118261,0x77b7b69c2e17d30000000000000000000000000000000000000737cc1d3fb64d320000000000000000000000000000000000006773106d7cfb00300831629ff3869e58007d2fad1bf84082b008122b48d681af5e007b2ea00ace8e99a007dff058da4410790077c8e9fbb4da070007b65b2891729b280073dce6f08b1a200007730aa5623ec20f006d63ac88f5b9b330000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119022,0x7f00f0592ec0c51007917b91f6ee8907007d0a797853e526d0077143eb2a5ed8350079ce316b41192c0007397ff5c5b0ed800077396db46e088c6006f7c576017cd79e0071e5559b434887c0063bb99443a6f5c20000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 3744100763963638424356664864500402093801265842780313363007750

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N36
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
