import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N68

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,68,28⟩
def factors := Factors.ofNum 4261 5115 4417

private def p28 : Recipe := ⟨0,65537,0xcf919c87328b6d800cf414a05c20924700d1919c87328b6d800d1414a05c20924700d3919c87328b6d800d3414a05c20924700d5919c87328b6d800d5414a05c20924700d7919c87328b6d800d7414a05c20924700d9919c87328b6d800d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨36,65538,0xd713b6281ae275800d7146c102b818ed00d714e388be3760400d7532306add37cf00d758d0dbefefb3900d75c0d3bbd98e3700d7303267de0221000d75e023124879b300d776df76103aafa00d94e6914c35f1c900d5442c919ba2db500d9b8dc810622a0d00d5aaff5c6b90fb000db2053358b89ada00d71534edcece71a00db73e2fbeb5a7b800d75e1ae3d3722bf00dbcc4ca1e0d1ab900d786170f15a959600dbbc768f27498b800d1bde0e03dd159800d710436c7795e5000d710f9548834fe400d71170cd1aeacfc00d74e9d6ceebbcd100d7544b4230d803b00d75787a1fe8133900d72a5fa80acc79b00d7582f715151f3f00d7710cb63d0508500d5c7db21c34317b00d5404881a1cb7d600d72c8a624ffaa7000d5a5cc5f077c1e600d7891a8420a44bd00d711c2322b81e1200d7faa459fae409500d759954a145a7c100d937871976897a400d780444f4273b2200d918e31751046b200d183aa0df30a056⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨57,65538,0xd7541b9982325b500d755c50010b6a010000000000000000000d722549c2d9a77300d72a13251062ccd0000000000000000000d3aa5633eebffd600d5198b1e78fa46100db61cec3756a06100d743c8278c300d700db7aa264f11067d00d757fd3e75c991600db8476a03c7130700d756e7959ef2ced00db708e3a1d836da00d72f0a82aca922d00db1a83029ea220d00d5488f6b6d27e6800d724a53b8b6b61000cf83b3455c68c8c0000000000000000000d749a94f40c210600d74b4d9b5e7ad900000000000000000000d71684d41fc8e7c00d71e2c297702c4f0000000000000000000d3756185f6102b600d3fc5661e2a452700d7e849361f74df300d73b7d2afb1e3dc00d905ab1b33c718700d74ea6ad74c43e200d90ce9f4de8dcb000d74c6cb6dafdb0f00d7ff8e6a9c0304800d72314ce0d8f64b00d78794e81fad64700d52ca2fb62e322100d384dab875ee46500cd898680e9d06e8⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨45,69846,0xd5d35de2bd31b7d000000000000000000000000000000000000d5387e314656e98000000000000000000000000000000000000d1a25143ffbf75600db6d6696ee86f8500d73f3ed708c62d100db4fc255c11f9e300d720ebf8d8d4d7600db1fa7cb2b0932e00d5d6603f93c9a2c00d9b8d23a1986c6200d542a870dd0cdb300d905a8e8bf5237c00d30bd2e41a76fe500d3c90be73f2851400cb8547965851908000000000000000000000000000000000000d5b18904539b185000000000000000000000000000000000000d516a68e67515e7000000000000000000000000000000000000d12fd1a6ff24d6700d7fd02edfe8e84a00d72f50605fb5ca700d7d51b8e1ba2b4200d7105c28faa502600d792fb9e4815ca000d5b4754ca55168300d735e3f05f4a01d00d5207b8fa326b8800d56fbdde273454800d19f255a22daaa700d1316b82858bf7500c9a42467f0b23d5⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨171,77141,0xd74ec502917684500d56ee4d6dc44d8500d7184d7b5875e0200d526849cbd3962e00d5af061f80a9fb700d398d4eaf0fb6a000d524ae13a216fbc00d1c59917847118000d328adc4eff78dc00cdec81971c06b5100cd5a74597f6678400c5c9a477505c243⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨389,82513,0xd1336d52d48f68500d13aa9179aa269500d13f6947e8231ac00cf011960a3fd36100cf212b7fe00875a00cf337183d8a81e600c7860f9cc7e235500c9dbee33f8919df00cb3a31d377637d800d7a588adc48742200d359b44da93078e00d741dd845fb0d9d00d300f41704baa8700d5b831bb24f932800d142a5dcb1ed7ae00d3febb2d6fe661300cf3f0a04138358d00d19846cddec2cfc00cb68d8fff76924200cb2294674c5040300c1cfe0803ab836e00d1312ebbd1315c500d1386a8097445d300d13d2ab0e4c50ec00cdfd27353c9b51500cf1ea5b9da58e8200cf30ebbdd2f890f00c776f6151de075500c9d461702390bdf00cb366b718ce30d800d529131f4155d8200d357807cf49168300d3c7db2fd22296100d1fe9700181f76c00d338ebc4b59d02d00d1406745ae8f6ec00d16d7e184f051d100cf3c843e0dd3cb500cf27068736a565d00cb65129e0ce8b4200c78b9ba52c0f57600c1bdba891c00619⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨446,86165,0xcdc480a6484f57e00cdce5f0a73ca8740000000000000000000cb787a56432867500cba27bb74fba4bf0000000000000000000c5513cdfa37078d00c74aa546fc27cc200d556f9d0716c29100d1149b02dc0c03100d3f596c2b287df600cf892b485c0f34100d347a80a4bdc8d700cdd537443be2f6a00d16e53a47e71f1900cbbe50506c1b84400cf21ddc4594258100c7cd8315153968f00c752b8f9e420bc200bf23cfa130996730000000000000000000cdbcf938e80d81100cdc6ca5383d70790000000000000000000cb6fabd62bcfe3f00cb997971985b4880000000000000000000c534994bfaa7c7200c73b29d39fdbb0300d1e4e1ce1ee9d6800d110dd434b7a60300d164559774ae88d00cf838ebdbbe02b800cfd31c77946a9cf00cdcd997fd5efa0b00cf0691f7605005900cbb52d306e46c0b00cba22845cbaf2a800c7bd5175c053b7800c3d750f0a6084c300bde6274527bf8c9⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨483,88270,0xcb41f39779ac5ac000000000000000000000000000000000000c90fc8825f3c9eb000000000000000000000000000000000000c329564699ba82c00d1feafdac1963ce00cd98122cfbc50f000d16cbd1df5f0b3200cd1b010d1c1ab5300cfcff05fcee4ccc00cb4779ea23af2f700cdf68ff38446e8f00c928703ce3564f300cb78e7de04e9a3100c3ffef24d48cf5400c3a89c4bd2842a100bb3f6f27b9a18fc000000000000000000000000000000000000cb385fba7dbdad1000000000000000000000000000000000000c904766edeeac35000000000000000000000000000000000000c305b387a13d33a00cf69956791dc73200cd8eb6febe3ada800cf039102bea3dd200cd13eeb518c051500cd4b43e57d6fa4000cb3dd43aa3a7f8c00cb68e09e4b9fa1d00c91cd23adb9c0dc00c91078f808a51a600c3d84984c09fb2400c128cd310c0c90d00b9fa64e9eeca4d8⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨420,89960,0xcbfde8a371bb20c00cb1313862cb8d6d00cb66f0d5409c05a00c973885d70df21e00c9bd596ef643b6a00c79abda4618b2d300c7cfdbf67c1ace100c5522c9caa470aa00c5407779be9588000bfaab08d5cbc57d00bd63b3191d3571600b5c1f45d6698e9a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨297,91982,0xc3d31800aa1d72800c3e1a0d57bbf49200c3eb2c91cb4b31500c12bf25ea62b4de00c15bc4466a3963900c177038bb350d2986b9689ab7573e76e00bb9cbb0c2dbd63700bd106860f8e637b00cbca587c72ee7fe00c768078edf668f500cb3765ca971af3800c5d7a654cf627c800c96fa6105a911c500c3f1ad785ee6d0800c7623107452d1e100c1884dcd65d6add00c3a8098d27064ac00bd38d383c838b7100bb8dce88f56b5f900b35284f2e408c2f00c3dd2cf40c6608900c3ebb5c8de07df300c3f541852d93c7300c13519c6a21539d00c164ebae66234f900c1802af3af3abe986b99efd1113dd32200bbaf12831b8019300bd19941c6fc792900cddc4e44134f68a00c76e99dc70cc9f000cd43997faf56b9b00c5e05d8de941b0a00cb7e0e0a2e9d9c000c3fbc26bc12f66800c9701203161b0a900c191753561c099b00c5b8a72cf6f5c1f00bd41ff3f3f1a11f00bd9d6508c3493ca00b36e921b7e3dfd6⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,93543,0xc11bf549ce291a300c124219bf14cab80000000000000000000bd80b244153e4ff00bdb8a48971763380000000000000000000b737967c813067a00b924c6c05f660f300c91c2bd0ced643500c3bb5d6d2ca7bd100c77c18ce46d508d00c31dddebfff5cbd00c5bb248680fb26700c129d24019a68c600c3ae6b1fdd4a11f00bddde595bbd575c00c119bb3823d6b0e00b996313345569a500b91a7fe2315c45300afbb764d4e6e06b0000000000000000000c1295f999dd17ce00c131a9c357ebda20000000000000000000bd9a698e124282800bdd317b2a9b5e930000000000000000000b77b252d693a2ef00b946958e66edad100cb274e68557118700c3cc6a40c75412f00c98afda71c0b91c00c329677c0d4c80400c7cc81cce638fd900c1376ebc4d67a9e00c5bf48c274ede1100bdf8cff6767104b00c324c5562efe32700b9b9ba92db8711200bb2591b5065b6ad00b1198b264fe0f5b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨705,93929,0xbd628f962b14b72000000000000000000000000000000000000bb06008e8c7f031000000000000000000000000000000000000b50fb66c2981a2400c558b0e14316b6500c10c6e0dc372db700c3cc0c7164829a700bf59e1b032855e600c30ce77471939da00bd6a480529544ff00c1083b4364c456900bb23def149e132f00bd6214afe394ef900b5c7a29f65e321600b565049887f15d300abf89e6194e9218000000000000000000000000000000000000bd7eb5ab3ebf060000000000000000000000000000000000000bb22531f77a09fc000000000000000000000000000000000000b5590302817c98900c766328f96bfb2400c11d68baab0ddaf00c5de134e35fad8700bf715ee8b6fb6d600c51770e639a6ee700bd86b0106ea89ce00c31295d5e0cf28100bb411c681c6c19900bf6ff48f67f7dd800b70baadd363c26b00b77301eea2050a600ad5b33fb48b88c2⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨784,93906,0xc3b264543bcb4e700bd6484a470a6e3b00c321e5c5d04e88a00bbcef99a269384400c1524ef07cb276500b9eabf187ba6e7d00bf48da1394ac23700b78b44bc6fd878a00bba6e8040c169cb00b327e0cb82bb35500b3a37af75cb84f200a9807b15cf90c68⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨478,98735,0xb7442f370c44a2d00b74df5998ec866f00b754611837b545200b3a30429e192db200b3df80e69c7064d00b500fbf248a083086ad38c0cf030713f00af3729421f0730300af96712139fb41300bf9a57e75ed03c800bb192f3d96165c100bf047c37e9bef4000b958c1ab357c4e100bd218eaa245f3be00b758c0cbec6bee300bb0c5bc5d7a226e00b50beb52d75998200b74b7050af9c23e00afd0c1287ce6a9100af7517d8153f6cd00a72068d0d50a993⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨323,99597,0xb3a3696cb7c7abf00b3aea338dfff4690000000000000000000b11ee6379c310b200b143ded4394ac160000000000000000000a9f5faa6ab0700500abbc9e24ee44fa800bd0994d4ffc7d5b00b7668059389aacc00bb4edf5da3b64c300b5b53ba1f4b79cc00b97429fb1a3ac7800b3b673078d5fddd00b75f25311aa6e7500b15c707aa39a33600b3d0005cbe64f9100ad316383f753b7700abf80d22790e23600a36eca6021132c0⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨373,99717,0xb116a3a39f1bbbb000000000000000000000000000000000000ad977f70ee0413a000000000000000000000000000000000000a7b2aa0196c2e8900b958ca7548579c100b3cd943128271a500b7b2de171a8929500b319e89d4dc888c00b5e5180099d769400b11c2c3ba86de5500b3cc4644fa1937300adc0a2ff34a25fa00b12f9ffd87a3f4800a95e38d677af8d800a943175dcb91acf009fa92a175b77d4b⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨442,100053,0xb5c5d310e3f64a400b12ca5cf10a446b00b51cebc2b29f73800af6d512085bcdaa00b33b23a9712f27900ad6baf4849726cd00b1249b040d5a2b000ab1216dbbe1d54100ad6c9d4456306a600a56da8391cf8d6e00a57e315805fc849009bc28dfc69c3e68⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨304,101268,0xa9aa0a27d50866800a9b6e8b6b752d8800a9bf5c7c3be9eac00a7083118035d25a00a72ef31fa5d506f00a745088f9413480869f72778d95c59d700a175c3b27aaaf5500a1e6f4c916529a300b32b342dc38b6cc00ad86548b2a6909700b17230c8c816f3f00abd23c0f1a17fed00af90677bd5b5d4800a9c51ea5fac12c800ad673ff693867a800a7530c078677fbd00a9a700b5c9c38c500a3161d809a4d0a400a1d494f2324b9c500995bcb383194703⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨283,102197,0xa711785d9eb021100a718d9db8c68b6d0000000000000000000a3691035e069b9800a3981920a810dda00000000000000000009d3b45c1f5a21de009f12af96abcd97000af7fb822e44c32b00a9ef0f5456519ff00add74ea7d0c7d2300a925df9fde5c94500abfd2a49779ba8d00a71dfcbe4df871000a9d17d73630374800a3b75d7d76fac1000a728d03fe49211f009f75c54accd11ec009f4ad72145cdc2b0095d296ebb294d65⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨338,102278,0xa36a50e4c35f750000000000000000000000000000000000000a102476d5e12a920000000000000000000000000000000000009b17a797378dd0f00abee029fdaf4b0c00a73c655d8527b7a00ab2fb3ea893fd4200a5789c874353a6600a949fb12ccd753100a3718e743f4cdd800a730f518eea91e000a11c58f8f5e149000a38960a07ffb699009bb96f54718642a009bb34699e46c246009316f795ad4efcb⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102414,0xa9430d48b0fe3d500a39a384a310f49100a78c6fe4d58ecc600a1e72ee6213208f00a5acd15570021f2009fda9c8ceef8fba00a3865f5cef8b388009d5ffadc01c9bbe009fe14a81a4446e80097dc7f6ba88fbd90099064368ac21165008f1a7ed7918f674⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103048,0x9d0d5098dd96ab1009d155aa5f2760e8009d1ab8168bc1b1400994825b05f541130099782734b37707e0099934ab946c0ea40091429b1c503c1620093b3d77e26adc7300951eb1fc35efce200a594ee98824852d00a100088c5ebc42800a3eb7f61055c576009f2bfb31a48948e00a304e3c4097e51a009d1e459f79870a2009fcba931d9acaf40099a458e6a39fe7b009d091a7108b026700954a50a947567bb0093836f5807684fa00876ce358fd84bf7⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103684,0x993937f2ec1a14f0099425aaa35b7cc0000000000000000000095838190e9db0c30095bd3eaf3038c1b00000000000000000008d231461bc5f323008fccf1603c5db9400a1d7f0bc5cf9f28009d29490d52449fa00a11cc37908f9f9d009b5a7aa41c3b5cb009f2d2b77a80940b0099489e54d51d6d2009d0b5b60e52c0210095e31135ba19a8500993f2762e708abe00915ddd1e8f7e122008bfa504aa5ccce2007ff1a4c4dabe198⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104006,0x956b648d6c79cef00000000000000000000000000000000000091caed1e1f957d0000000000000000000000000000000000000892639304459a55009f0faa627ad5023009955c894fb320c8009d4679582d6027500978c791eacd7018009b56caae18968f3009573b447a453b8800992b0645cd17a3f009303ce3c65c284e0095501cf91434817008d0e03099db1f770083cdb62d78202d500000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105011,0x9b32895ad8eaac40095801c39d3b220700996b6009b8db7e30093b5f6c345171e00097733d66c9c061a00918a24c68d0ca8a0095309f103c1527c008de4e1d51079b3900911f76f49fc90d4008555f0ee93d08970000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107575,0x8d4e4c26eef383a008d60855afb1815a008d6ad6cf0327e050087f60535d1d954500894d9cf801e4f1600897647b857f7ba0007ba68449b0660d10081025656811fdae008161a8254060aea0097484e5db0a9e7c0091973969348262d009578d17144673f5008fbe292a6bb0bea00936a61f9413bd6f008d71dea42c31a9d0091088fec721d3a100898ff8bb3209030008b61d23949009cb00819a025672d80550000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110968,0x8928df250ced315008938838a571a0b1000000000000000000083992883f3061fa0085190a412236a300000000000000000000773e41ed638ab23007d0a63a9c3651e80093417ae88bddcf9008d897ce1e29909e0091645c8064c4d72008b9e69c2114893d008f47427e618c01c008942e20d97091b8008bc9de3ea1f6c360085481f287162ed700874a910ddb431ca007da6c9e22bdae9a0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113638,0x8505cb5c9db57f40000000000000000000000000000000000007f885438c84ad9c00000000000000000000000000000000000073482d5e558a0c7008f24f7269d938a7008962e578a3befd2008d3ccb6a481e33600876bd15b2fc0c2a008b1a9d2d7746e350085114a1230789c3008782f9e60d1dd640081065b9dbdb0dad0083276bee211134300793e765984c38200000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115553,0x89fcb180e1a36fb008531db1db11ab7f00890e150d9b00d2400833336ad5865c400085d5fe1d33fea97007fbd5d422b1f22e008335d964c37151d007b74be691e0b8c5007dc12486927da59006f88540da50b7460000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 41889497188718988790162656402397264239493960692131598907838384127

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N68
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
