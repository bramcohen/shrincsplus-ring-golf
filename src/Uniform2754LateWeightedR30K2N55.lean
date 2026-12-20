import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N55

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,55,30⟩
def factors := Factors.ofNum 4294 5322 4478

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34e4a9da399cda00d34e4a9da399cda0000000000000000000d54e4a9da399cda00d54e4a9da399cda0000000000000000000d74e4a9da399cda00d74e4a9da399cda00cfa1dd450c8040f00cf4e4a9da399cda00d1a1dd450c8040f00d14e4a9da399cda00d3a1dd450c8040f00d34e4a9da399cda00d5a1dd450c8040f00d54e4a9da399cda00d7a1dd450c8040f00d74e4a9da399cda00d9a1dd450c8040f00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨64,65538,0xd5cd98b9ae96035000000000000000000000000000000000000d72c7cb186732f2000000000000000000000000000000000000d75d717559e681a00d90c825c9174b1d00d504f085f7e202800d96662891523a1400d55c6bb55a28f9900d9ddc4f25ef04a700d5ce1a6f8bcc26700db3d7e175958d1300d72e1f891c1103400db9d974626e95ad00d7699176860011d00dbb52c27f1541cc00d1a06c4f223a45b000000000000000000000000000000000000d727d7007ff81f1000000000000000000000000000000000000d780eff4de92eed000000000000000000000000000000000000d7be941a8dc0e4200d57ca0c51a9c95500d54eac341f10f1200d5fbfcf4ff03e6600d5bec3dcd290a5600d7527514f26f87b00d7282b44f63e5ad00d7c138c60dcae3700d783102a3b5920800d922a2bbe988a7e00d7ce553013ad9b100d91f0a08e53605100d1cc0832ca5ac21⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨172,65538,0xd7a289950b7c83500d759a7de627e03400d7c6db9e8c6121f00d7749b982eba14500d7dac622061dbe400d7799aef8229a9100d7cae84e99f2a0300d75333fc969135c00d7628404e71655200d5695cfae113c5300d337680eb0fd88300cf32749497011ae⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69207,0xd5e3a2664daa30300d5ea50bb02d890100d5eeb406e44a3a400d51f87621f2e6f200d53782f515e89b600d5452d33f22b5fc00cf30d65ea18b11400d1668581bcb4d0800d1d662510d81c7b00db83bebaea78e2400d753038c58a0eaa00db650e3a5d885d500d7334a5c8f8f01800db3113f39c2b75a00d5f1b1523cd94ad00d9cc9b611245bd200d54dd91068b1edd00d904730b524493a00d30d6c242ae485700d328a66bd4a709d00c93041dec89d3cd00d5e10cb866b825100d5e7bb0d1be685100d5ec1e58fd582f100d51d97300490a2400d53592c2fb4ace900d5433d01d78d92e00cf28106ca591fe100d1622288beb846d00d1d1ff580f853e200d918e8c5b0b0f3700d75160e08399fb800d903784e1ebe34900d731c7e9bc32d8700d7bcaf59787483b00d5ef1ba455e73fc00d75113e7fdb697800d54be8de4e1420f00d57de682730524800d30b3aa7abe640a00cf921e31c97749b00c91f29f36aa7cf0⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨586,76579,0xd3d19b5e5aaa54f00d3d87928643cf310000000000000000000d1dfe365ab6753e00d303780bfd40af10000000000000000000cbb21774ad04e3600cdc9aea037ec0a800d9efb312516f18c00d5a21d5f4315dfb00d99a3ba1055fefc00d552c10ddacebe500d935e966b65407200d3dd350cb01c6fd00d797722ceb483c200d3104c529f3118100d581c302f02173600cf45bd40e422f9300cd9934769dc622700c561dcceac7034b0000000000000000000d3cbe7bd9575d0b00d3d2bde10e868aa0000000000000000000d1d7fed9cc88e1600d1fee3c45d42b590000000000000000000cb930cd8a49eb9c00cdb8cf6d2b9ed0f00d7699a0919110f200d59dd18c71139fd00d72c6fe3ae5d95b00d54f18d0295432100d5c74f559a002b800d3d7748eff0a94000d52cac7ade077e000d30c3989b208ebb00d31d9f7dc7a6b8400cf3ce3cefeb63e800cb24765af091ce600c523c9caa9b6e77⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨479,81871,0xd178dfec3eed6e2000000000000000000000000000000000000cf61b90be207d2e000000000000000000000000000000000000c964eef7314be2d00d7e425fb2aba1fe00d38e5e025efbcbe00d7757215e45914a00d32b82b7cb2b2a600d703076f16735d900d17de802dac934900d5325820d500cb400cf7bf28814bfc4600d1efc05b98f75ac00cb4ead2b5808ee500c9e2fe0def8848a00c153d806d909110000000000000000000000000000000000000d1706879e6965d1000000000000000000000000000000000000cf56b617cc45eee000000000000000000000000000000000000c93f558fe13ca9800d562ccd4c20aeee00d38762e40b5058800d512ef83cf44ffc00d325cdb9ae2124f00d37eb9d708b10b500d175638bfa743f700d1c73797b5e75c700cf70ade6eee9bfc00cf727c811dd890000cb39a6d553f516c00c75c956aefb50a200c116c81d572af9f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨463,86131,0xd3232c26aa4f22700d136aee85823ce200d1abaff1e24d90300cfb6e5161992bb500d1158e1ac6c4b0d00cdfe348d42d1f2a00cf2c703fa6dc44300cbb527d987db44f00cba29aa1d00c8f400c5f43ab14825e3900c379b8736d342cc00bbb0e7b417b69ca⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨321,90030,0xcb2298ab9b5342500cb2b9f9a1c99c6600cb318d5b16b2d7a00c76b63a9ac3385900c7a934b19d6007b00c7cc6d94a1649156cbf6ef362154d7b800c1c92c6facf2c6600c33202f4a5746bf00d310d465193d4c000cdb05a6fa8a7b7b00d17a31d4ca62d1600cd20e27e89a990600cfc66d38424b2f900cb3597642ddfb5300cdb7f3070a049c100c7e2c75fa4b8d1400c9f862d4354b02300c361656977869cc00c182af2e393981a00b93026bfb6606fe00cb234ecb4cbd6e800cb2c55b9ce03f2900cb32437ac81d03d00c76cafd0348ede200c7aa80d825bb60300c7cdb9bb29bfe9d6cbf765f638fed2ca00c1cb951506f75bb00c33337475276b6b00d16434fa86bf60b00cdb13d8322e8d7700cff0de8e64ccd0000cd217ccd876552b00cf2c1eefdcf7e2d00cb364d83df49e1700cd25b619145366d00c7e413862d1429d00c959997015ba71100c36299bc2488e7700c105a15bd7c75a000b93352332815caa⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨437,92992,0xc755b46e36c744c00c75fde599e49a3d0000000000000000000c3b874336acafec00c3fed2c2163a4570000000000000000000bd2c7f730b829bd00bf3238f2aba55f300cf57e9738c225a200cb0cec13f06ace300cdcd8983118caf000c95b6c46bb7052f00cd0c4b608e9503100c766f1b8f26a1b800cb00542b89947c100c516df0ebd7a36300c73f6819e5c54df00bfb4ab6eaa219bb00bf03df89fbc25dd00b58575bd3cff52a0000000000000000000c757371cb91ab8800c761653e4bfe74b0000000000000000000c3ba97ed10c7fdc00c500888e563ea410000000000000000000bd2d4f5d157c55200bf337a50895b64600cdc20a8395b4e1b00cb0e0b41829273900cd2feb7fc8c103500c95ce0e94b6946000cb63021a4d481b700c7687b7c2cd35cd00c9560b609843da800c51806aeed0f17e00c5b07746f7850ac00bfb626ebabafc2000bd61f0dc122050000b57e2f8dae435e6⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨452,94325,0xc397c594e1397c0000000000000000000000000000000000000c11dadd629c1830000000000000000000000000000000000000b9f75d84a71c0dd00cb99c2876ce155c00c73e85a859edf8c00cb0f8a79c383f4900c596b8d3d1dd58800c938f0d5509c42d00c3a1315b34dcba700c72b86f131aacb100c14224bd361242d00c37d10e5792f62800bbc7fcba0f235a400bb3be551a5593f200b1b7a50bc251126000000000000000000000000000000000000c3a18e3f0e72124000000000000000000000000000000000000c1260f294046bb4000000000000000000000000000000000000bb0b8083f8b1a7b00cdd71574515cceb00c74578604da18cf00cd382de31c96a4600c59fa65a2bb033f00cb67c6603d3ca5800c3ab01c942ad33300c9585a932a69aaa00c14a9d8e1290c9300c5b6187cd0e249f00bbd8d760d170b4d00bd6b2c136d682a800b1b59d18f28f6d1⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1007,94844,0xcb1315bc5a266aa00c38273da9c44c0300c96a870b052e6e300c1eb5b5e8f4c51e00c79e7c89dc1062200bff4f9da272ca6e00c585fe9b0afb03000bd768ecc898dbef00c1d7fe509bfb98c00b7c8856cd88834300b982f57344bb10700ade47f953ae82b0⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨582,100975,0xbd341fc0ad1a97c00bd3e561cc1591ea00bd450b2624200e800b96760a9b70151200b9a19637032e45b00b9c2c0ea77d9b276cb1becb5e56f8adc00b3cd63a1957015700b530c51bb61557300c5ad78275d5156300c123edd35170bf100c5096d46c1ca1ae00bf5b1661aa8fede00c31b7a76d8be4b100bd499cf45e8d93d00bfee83a2e80062200b9d7cccf6ea9ae500bd1008b235c942100b55e1acd19d137a00b3f55a3b1dcb29f00ab5ea35524ad7de⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨304,102110,0xb96d5cfc6a328e100b978626c62d248b0000000000000000000b5c44099ee8cff400b703f265941d25d0000000000000000000af5200d1cabcafb00b137a1f50361bc700c30087acec53c4000bd564940302934000c13a2b32a023f3200bb93e1dcea0101900bf4edc2a326482900b980106ef43505b00bd29fb7d7fe309200b71a7993123b12f00b96694002cb70e000b1b6b2b9b0795bf00b13dd2ef775071400a79d651bfc442d9⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨361,102258,0xb5c01ed7a17f126000000000000000000000000000000000000b32d48bb3da505e000000000000000000000000000000000000ad11e58a7e8037400bf312c3f71909f300b993f8ccf615b0700bd75f6f4f5f4de500b7ddc9e154e7e4700bb90eaebebc604500b5ca413d400284f00b968fbb4bb99cef00b35111c48d5ab2900b5b8874162b6fcf00add2aea7492d6d600ad709c80b32ac6e00a3b9b4bf6fa0d6d⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨447,102431,0xbb70afc40b890f800b5e37cb3c21f77100b9c2bad60552ea400b51d21d49cbdaf700b7e0a756a7654f000b30f140791bc42a00b5a8f96166c77f000af7c59353dcbcc200b1e9ff3bd708a2100a9b4cd8b24708c300a98aa9dad83fbb9009f9df6b9e7b3f4a⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨315,103529,0xaf236a97d302d7300af2d023eb73fca000af334f0c036d96600ab4c363e987a56900ab81fedb09d924f00aba0a405bafec166ca373fe916b1bf7f00a59a94e97f7d31300a710e60807502c400b7bfa99b91c9bb200b3211c1a29e993d00b70df0da4f9b3c500b14f8b92a25442900b519a16ff0344e200af3799d68d0e44700b1e04ffe49a20e500abb41648ad994d500af0201b7b14f9d900a73a466957ca51000a5ba623247a9dae009d207758ea240ff⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨279,104442,0xab598da8ae1059800ab63f3a45e0bfba0000000000000000000a7a1a21ca5e892000a7e0250229cfcfa0000000000000000000a12d07fdc0e753200a3169230d1f1c1200b50908843fa012e00af52806ee35eb5300b33d63da3f3330b00ad86962a8715e4500b14acf2522b402c00ab6b325beae337800af1fb64a6c8419e00a904e43c84d2f3900ab5183f302d12e700a3898ce8ffc59ac00a321efcff96afc6009969f02ad6be721⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨330,104537,0xa7a789ed3f927ef000000000000000000000000000000000000a51614a454c30e50000000000000000000000000000000000009dee10484e94e4900b13ad7eb2e7563700ab8f45e6f4d2f0100af7966408154c6a00a9cde3d549336a200ad8ba8097b153ae00a7b11d155f3513200ab5c24ca0716d3e00a53724ce8ef963b00a79e956af9dc685009fa3e3274e91678009f5a6789bf3dc9100958d0a4d68b8266⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨421,104682,0xad7ba60c708dbd000a7dd60839a13f6200abc6267c1bcf02e00a71373372c8218800a9d9c820644c8d100a50025b4d9243fc00a799b45d9b571e900a15f80aafb4a75900a3ce22936cd2d8f009b8d2f03bad5029009b748e736a7ddc900917ada95e3c9d58⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨293,105747,0xa113e48a15c3ffd00a11cf4ef32b05cc00a122e8e7464b8b0009d34f05e1cdec76009d66a4c245a270e009d82f6f1836c8446c955a063207c32f70097797b5fd57254c0097f46ed5540a08500a9cc68a70ce8b2600a51d5add59b2bfe00a90fd6ef01fd10100a34448ad3c076ea00a715bd8ab76d27000a126f72c5ee2ca800a3d02c1d8a754e2009d94efa689b1fbf009fea20f061b864600991fd709bf7f46b0097a730c04515760008f0a5916a34a2d6⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨259,106589,0x9d486215d340384009d523891d7e912e00000000000000000009986d2794cd00620099c0bf26c2803b10000000000000000000931ac1e32d2f5c00095027644454011200a7109b2d1c9cee300a14e6e581287f7100a53ff6457a90631009f7a412f5cee7e600a3470463ad5090e009d591341bcd387800a1173090d2c7cad0099e7533ab58aeb1009d427233c27939400956b6718c7e40cb0095174476897a3f0008b5102496eb24c1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨304,106590,0x999477df34bba2a0000000000000000000000000000000000009705d3751d5f78e0000000000000000000000000000000000008fd2dac79de5c4f00a34465b4396de11009d8b7c59269e92600a17d7a6aebe8d74009bc0ebf93225b17009f88a1580970ae900999d8cc5e637c9e009d53988953959dc0097248f8523f1f4000998ec433724ddd50091882e48fb3a2d800915194e8210b3c5008776fda57aa5bdc⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106647,0x9f883bd9092ff020099da98a700e5fed009dccb92290ea63a00990cf6cd28d8b3d009bd86046ba1fadd0095ec0ec1f275d440099921b041a8365a00934d3a0b70001040095c062c35adf198008d7906c364e977e008d6dc9c9b16792c00834eb37b572517f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,107321,0x930d92345366ce7009315e7e828149b400931b77d52672e8a008f31744eae440c8008f5ee70cae47f29008f789868e3cce3500875186c18ce67c8008981fd9ad774c1f0089eed34c9ee2f0d009bd6d80810e8b6600971c215b512cb83009b120dbb08bbe9b00953e624dbb0cc1c009914b1fe3f75d1500931f26cd049d71d0095ca23844dca89d008f88bdf5f8384070091e48278eeda49b008b19ed39b8cc26000897e5e9ca83c007007fe834e112de131⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107591,0x8f440f088bfb9f1008f4d50832b5b12000000000000000000008b881ea8bd421a0008bbe628b42173ed000000000000000000085149c238f0d88a00870cf52fdfea1d900991389230fd926400934c3117d2aca9f009740a68c41f3406009174bcf9fb92474009546019e1bd6936008f53aa91aa5c622009315bbbdb8ccba6008be1f14635fbe3c008f433155062abf900876f26996d00f00008702fc3d0fb6cab007d3d052dad64d2c⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106999,0x8b85694bca8c7f800000000000000000000000000000000000087f813b357d7d8d000000000000000000000000000000000000817ce5b12cd9db400953d30440b0b505008f7eae2fd7d4ca10093732f13b48754f008db070b1c310e5800917ceac9d319329008b8dee7cd7ec519008f48c8bfca04605008919398b706aa90008b80b523894657500836f5647d9225950081ae2519d08212a00750c69738de9802⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106813,0x9165cc7b7377ab4008baf7b363c84cfd008fa28848e9f95a70089e6d05cf1061b6008daa77c7516f3360087b945f76e869e7008b66447328cd3310085222a123a9b48f00877b63f30e93c63007dd5da578d8f6ea00798ddd85dde4012006d47d753b9e0a6d⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108047,0x839c1ecfc65b75f0083b085db10bd5fd0083bc1329056d3ab007f7936ee3b23658007fdc13d87d091dd0081065ff314d9dac00752df13bc2b546d007965e3a33b3f9f40079e8dd8f7630104008d8c26f5ba6fe520087db687bae948d9008bc74c3d66049c10087062b7769a75770089bef5da20bbf2d0083c3f235217ce3100875cb9f3cd133dd008115bfc7c052139008333984db842df8007b1b261e2c4276000713d64303e7e28000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109989,0x7fa0268675f3411007fb2a6a4d79df8400000000000000000007b7e62649b35a39007be051530d4e81500000000000000000006fc6df1b490da230075710b4ed9fe36500899f9d51dca2e660083ef04b41815d970087d47fb4f7e1b4300830b3411979685d0085c184053aacd25007fbeeee39e9f77e00835aecc4b7de5c1007d0e5ca8168e8bb007f49b305dbb638c00772436b692466190000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111253,0x7ba73ebb7ec707e00000000000000000000000000000000000077a68a4b211292e0000000000000000000000000000000000006bd50c9e4d528600085a3b9b33c09b9f007ff17be625f12640083d3de7ee69736f007f0976da2fcfc220081bbf39bd60b73f007bb5ff3ca1418c4007f5491b25c27c8d007900d71828835fd007b47171809d59a90071b92f0fd34654e0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112218,0x819ddce9e4003c1007be8b8d8ef2d6fd007fc88c9d93bf329007b01992aa6a86fb007da972b505269a900779d5195d543118007b39663b85a51670073af33c317f0ce1007709d01b9ac4e120069185e6b98eaf100000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 39425701142092455001656256760641066949348698910612884184021046

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N55
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
