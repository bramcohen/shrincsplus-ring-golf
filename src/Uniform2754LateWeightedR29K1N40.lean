import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K1N40

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,40,29⟩
def factors := Factors.ofNum 5109 9152 5740

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d51f6ed0d9a1c76000000000000000000000000000000000000d71f6ed0d9a1c76000000000000000000000000000000000000d91f6ed0d9a1c7600d1674a85100a39400d11f6ed0d9a1c7600d3674a85100a39400d31f6ed0d9a1c7600d5674a85100a39400d51f6ed0d9a1c7600d7674a85100a39400d71f6ed0d9a1c7600d9674a85100a39400d91f6ed0d9a1c7600db674a85100a39400d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨394,65538,0xd7419756a6cb35100d71bdfcb282ae0700d7ad33705377db800d77af2cce5797ee00d91de74661d0a9d00d7f646d39e76cc700d97b27bc5e0ccaf00d947db2567e443c00d9e91c3df7665a000d985cab0dcbe43300d9da4c54539384800d313704c766bab6⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨297,65538,0xd9385a6e690c63200d93a932fab631fb00d93c08ba6974d1000d9025062ab5df7e00d90de77b59d26a500d9148217c7fef1900d32f1fd8ecc1de200d575e113046a2db00d5ee8ac044a5af000dd3ec018e3b59a500d924d243203600b00dd5909f2e673bea00d93abc458c2d70b00dd65acdb6f488d200d93d0738456809f00dd54c2ae42f572500d918b2e4e0663c700dbfcf606633987c00d71c31bec2684c200d71d232d44ed9cf00cd8050689bb41fa00d93915c321f352d00d93b4e84644a0f700d93cc40f225bc0b00d90304916e8df6a00d90e9baa1d0269200d91536468b2ef0600d3336b14f33d0fa00d57806b107a7c6900d5f0b05e47e347d00db89409c4aa83be00d9257345cfb0a5e00dbaa4f35ea30a4e00d93b6df867772ba00dbbab110509d00e00d93dc28cfe4ef9a00dba6f523b87040a00d9196713a3963b300db3bc09926158a900d71d448dc40718700d54ed452f7cabee00cd86086e754d69a⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨284,69595,0xd78ed37abed525d00d792dc8769039ff0000000000000000000d5e13f7fdb9922900d5fdb051f1fc8ba0000000000000000000cff65183f24ebbf00d1fac4ef27db61300dd42ca7a35d222700d919fd7ec4afdba00dd27592f832fcf900d7fb77da6b4938a00dbf39cf3aadb7bc00d795a119e89a63200db724bf61860e0400d708149a952aa3f00d98d7a31b5c3c1a00d364b1e773c1cb700d304a3695df4ac600c99bcc572660f0f0000000000000000000d7908be6668328800d794971d90235490000000000000000000d5e2dfbb48a4e1100d5ff5eff6039b550000000000000000000cfeeeee68e76e7800d1f7bceb126d19e00db924c2846c085200d91b3eb643bedc300db714b2f3a9d3e000d7fdb9d0b7b08e300db3959808b8c4a700d7975d29d64b8b100d9d2ab96dcd4f1800d708f0869bcb29200d7f65046565a39c00d36361b334aa02c00d1411d12675bd9900c9730a20505cefa⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨268,77431,0xd56d79cc2694af6000000000000000000000000000000000000d3776b5b0be09f4000000000000000000000000000000000000cdb4f2e31232ba200db9203ca2085ee900d7521b664f4195c00db484ba8e227c8500d70db558889274a00d9e560c7cb49e1d00d5716b43d7210a800d93333270ebdf0d00d38ddec41255c8300d70c89bbb21ecf200cf8258c1aea2f3500cf2d6f20e67c1a800c59dad11bd7858f000000000000000000000000000000000000d56e8cea0044eb3000000000000000000000000000000000000d3769668d56b44d000000000000000000000000000000000000cda240e99fd8be100d9f8b0ba37dc6de00d753fbe0fe6096c00d99def109d93c9c00d70efd9da34c16e00d9331e0aebb831300d5728247fcd804000d786fbb4068d0d000d38d1997c2ce65000d557835dd38a1e000cf79062c780b71600cd79f8aea7c041200c573c1d321c895f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨412,83299,0xd7d3cd06eff8a6500d53020f1238393600d7637defb30e9eb00d3bdef9d1739dc600d5e05388a50329e00d31009a689dd14f00d51057f7e17e2d700cff14be7a6556b500d1938579054059800cb499c24521a61500c97fbf629d023bf00c13f47838777448⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨467,87989,0xcf45318d0b7e2a800cf4ed1e4f9acf4900cf5524679d5fbcf00cbaeadae400726400cbf4ffcf3fa7a1300cd0e8896a86210d4ec3b73e6e8db6cf600c7218b17a00533e00c78793900dd353b00d71ae93a8b2f59000d1c4a2fa10b204e00d591f5d3dc5359700d136a69f31794d600d3f241142d3c7b200cf597315c13951e00d1f63f827eec75000cd1b3f113a0ac7900cf347c69c3a791900c7c605820c6452800c5e3280c377bd5e00bd72783f84f823c00cf47fb3b9b0c4cf00cf519b93893b17000cf57ee162ceddf600cbb40ed98dc98d700cbfa60fa8d6a08500cd11392c4f434464ec3d99267348eb0a00c7272f82175336f00c78d37fa852156d00d7035f7f415192700d1c7daad5e7eb6500d572b8b9e9abe4900d138ea7eaf34b1600d3cdde65d9720b200cf5c3cc450c774500d1d6323d5f852e400cd1defa6e0ebfb200cf27367ee12e6ac00c7cba9ec83b255a00c5c56f98bdb465a00bd82e843b6a6ff6⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨538,91391,0xcb8a2e835faed2400cb955fc5b7363bd0000000000000000000c9095817d2c4f9e00c932100653ceb1f0000000000000000000c150f33137458ab00c372fee93b7a3a600d375de93f952c7700cf26888945409db00d1ff46ac224d09a00cd8478b95e4336400d1307cdfedcd6b300cb9d29201dbb14300cf2bf7d406ec69200c94d308ddf62ba500cb85f897b9dada300c50e5972a67832900c321e113ccffd0700b9a86fe817d16840000000000000000000cb9135184d9cfda00cb9c76dba0d818a0000000000000000000c90fb564ec0ede300c938a487b0a528f0000000000000000000c16f387a4d6f6f500c381708ef28a0ff00d357aeff37fafb000cf2af29762bd5b900d1d8e3de667b63500cd8a8a873f9474b00d11ae11f9785b5800cba44b747b4555200cf18dc981873a1700c953e8171029a3000cb71c26c17073d300c5161a6a082187800c312c211927ae5400b9b96f77efcbe32⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨576,93080,0xc7ddf1a410e13b4000000000000000000000000000000000000c5562c34e81a937000000000000000000000000000000000000bf11b415b7e29d200cfcc888cef824e200cb68152c5e634c700cf358944509d2eb00c9d2ee770eaca1900cd6aed7d44a23bb00c7e899ad7998cba00cb61f44580f560e00c580e7c788052f900c7c8f8bcfbad9bc00c10afb2131a958b00bf4967849f1872800b5b0e9d9e9ef8e8000000000000000000000000000000000000c7eb7004eba4024000000000000000000000000000000000000c562813764c0738000000000000000000000000000000000000bf2b755bcd5f24700cfa7e6ac0a2185b00cb70b2f38a2c8cb00cf1ea510940591800c9deadac19846d800cd5170e0cab929e00c7f63af2cb9f87f00cb4b6480943a0ae00c58db74f91c8fb000c7b0702555a96bc00c118e51e7cc855900bf39d25e13be58b00b5c990297227005⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨789,94029,0xcfbbcae7305b6b900c7c1f31b7f0aefd00cf26f1f53176ab500c720cc868581b9800cd541d9c6e4210600c52952d096844fb00cb418484af453a500c1bc9b58020df1400c77f77c1e5c464800bbefb1f0621b44d00bf0a1da0d39e4be00b1a743b473244b8⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1061,95050,0xc132e0e02b134e000c13d664766068f100c1444f3aa72592800bd6de519da170ff00bdacc3dd0fb377700bdd096708c0edc24eb5b5d9f0caea05f00b7cdac89d6a2da200b9338f58d5f444500c950cb2c8ad92e100c50513a0185b0d100c7b9d76065acf5600c349249bb3193ff00c5f2c603692e20c00c14904672df87c000c3c78739b19b85100bde751c2266581400bffad17a803776400b96283d99fa99ff00b7aa558e6a4e6d200af433c1794df1d500c132e0e02b134e000c13d664766068f100c1444f3aa72592800bd6de519da170ff00bdacc3dd0fb377700bdd096708c0edc24eb5b5d9f0caea05f00b7cdac89d6a2da200b9338f58d5f444500c950cb2c8ad92e100c50513a0185b0d100c7b9d76065acf5600c349249bb3193ff00c5f2c603692e20c00c14904672df87c000c3c78739b19b85100bde751c2266581400bffad17a803776400b96283d99fa99ff00b7aa558e6a4e6d200af433c1794df1d5⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨486,95851,0xbd5aa727047ed9400bd65c35eba01b300000000000000000000b9b415fd3634d6400b9fb5be6ea1e8520000000000000000000b32f597b2a4fba800b52b0ac9b8f316c00c57ab64dc46b3ce00c124835fc91581900c3ed24a20090a7500bf6e47d3d22900500c3158e1d4fda0d800bd6d82394dcbeb200c102276a96ec6c500bb1571fa2528f8200bd3c97d7163fa2500b5ad1f2840f75f900b3f2ac2dfa0577100ab6877f856e68450000000000000000000bd5aa727047ed9400bd65c35eba01b300000000000000000000b9b415fd3634d6400b9fb5be6ea1e8520000000000000000000b32f597b2a4fba800b52b0ac9b8f316c00c57ab64dc46b3ce00c124835fc91581900c3ed24a20090a7500bf6e47d3d22900500c3158e1d4fda0d800bd6d82394dcbeb200c102276a96ec6c500bb1571fa2528f8200bd3c97d7163fa2500b5ad1f2840f75f900b3f2ac2dfa0577100ab6877f856e6845⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨557,95827,0xb993e3b034fb2a2000000000000000000000000000000000000b715dff003f3f10000000000000000000000000000000000000afda943131078a300c1a743d2de1f0ce00bd46f509a79683500c1142617ed751e200bb9adcc3977ccad00bf38fa2dbe5b1b400b99dc3abe1ceb7c00bd273386660346800b73a8d727d3556d00b971fbe17308aff00b1b02714a8122d000b112f160ccc5f2800a76b1e06bbcfd0d000000000000000000000000000000000000b993e3b034fb2a2000000000000000000000000000000000000b715dff003f3f10000000000000000000000000000000000000afda943131078a300c1a743d2de1f0ce00bd46f509a79683500c1142617ed751e200bb9adcc3977ccad00bf38fa2dbe5b1b400b99dc3abe1ceb7c00bd273386660346800b73a8d727d3556d00b971fbe17308aff00b1b02714a8122d000b112f160ccc5f2800a76b1e06bbcfd0d⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨706,95671,0xbddbe72634d0a5d00b96fdea26b72ff400bd36cd501c0d4b200b7ce89b1b2f307200bb5f87b36fb67b800b5cf0a9c1a8eef500b94690de5ab7da000b34f4cf7b91d04900b58297c696d940900ad6f088a2a04a3b00ad11a4287302aad00a3344949b09d3b7⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨384,113447,0xb39e3f42827736b00b3ae2537a5d726000b3b8963fc4c8b7d00af923d6e1e119ec00afdc0176cf1a39b00b10304aa1d151a64ea7401efdcce4c7600a992bca5919968200ab103a1c7c7672d00bda8c77130703f500b90336007f6efdb00bbd287420fb43c500b710a63b3b67a4500b9b4b6b210fabc500b3bfb35e21febd300b749b255f9e64e100b1105a93a4729bd00b32bc9d576fc27000ab3b97cffbeb51f00a960f89b22bf4ec009f86814d461509d⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨302,111432,0xafb588fe68893e700afc52df8d8ad6e20000000000000000000abc7a09c7dc281000ad0c8a8e20e0b2a0000000000000000000a3dde2063a6a90900a5fd4ae64b7b20900b9a54705e66e3ac00b500b98a80c5e3e00b7d714a50392c6300b3133ebf47d6a0000b5c39cfef6b8bed00afd01ab2afcc9ea00b363dbc7605bcf900ad27bcb73e427e500af6b3b9127693ff00a7748dd8e6e9c9800a5a3251769d2672009bc8404e0acf806⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨322,110173,0xabe574a70d3d41f000000000000000000000000000000000000a91841822fc00ba000000000000000000000000000000000000a175ad9df85d8f700b5b4e9b9d43b82000b109a14fbfd82ab00b3eef35649a4b1b00af211b1aad91e7b00b1e3a1e1e48d67900abf2904a5c55e5a00af86de01c160d7500a94115f7280a82200ab9d4051143f2bc00a369e0366a4d7e500a1dc8a7c857e72d0097c21f4821d7b1d⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨363,109574,0xb1d587eaa35625100ad1bef23579b9f500b10b41b5175856100ab3688d7b471f1200af05e2f7aa0429900a90baf4408d9d5e00aba2b21dc0bfc1b00a548bc1024cd85700a7a38b9c4d5032f009f1f14c6cdf6b5d009dd61b33ff968b800937f0a4f43cf2b7⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨311,110260,0xa503b3b56d43bd700a50d2c9e5581f4400a513653ad9d8be8009ffed14e7e2bf4000a12de4d7f6b1d9f00a1486168e176d484e97945ab3e581e990099fce98932d6c72009b5752fa34d641700af0035b220346b100a93265228325d1e00ad20e78f65629fe00a74b0105180c37a00ab15cca1573bdc800a517a243eed5cbb00a7abaae9c9f1ab200a159301d21131b600a38611360729865009b8db64b7c368090099cb4d9e250c5f2008ff2dc28c3a43cc⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨269,111024,0xa118a19fa48fffb00a122402160a92d300000000000000000009d23d7e994b8bf1009d57542716538da000000000000000000095351b1611652240097451c02254307800ab13263abb10ea300a545a57f100e3ce00a934a23c686981000a35e6449533b51500a7290f40befabfd00a128f66e3c151a600a3d42b222f3341b009d79b3fc50a78dc009fdb686fb53b3de0097d9582851d224600971789b0429c027008d29abe5eb4a454⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨289,111011,0x9d3b63d8b768d190000000000000000000000000000000000009969cb7bda8875a00000000000000000000000000000000000091e80c9631e3d9200a72927e7df2d2b800a15d72155e7973f00a54e0cce0860fd6009f79895cf9e283500a34427148d13d84009d43a1ea90c94d000a103d0dabf91b3500999d9b0f374f3e4009d107a22b0100240093d19817f4f3d3f009341af4d20f54e2008927908480f515b⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,110967,0xa3461fb4b8f730d009d7ced847c1c67500a16ea675750bac3009b9b92236ed95ae009f632715ec8aeb600995f1f63a3ab55b009d18c91e699ce8f0095ab9e4bccadbdd0099173d2ca94a98a008f78aebe65b666a008f3469d89f723530083da5397337d5e8⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,111594,0x955bcea8e9ba962009567b3cbafdc96f00956fa3f75a34ae200915c22abaa2e2040091967521fa6c7950091b76da1abbd536008920a82ed5bba4c008b695b9ae0c1e3a008bd617e4251004b009f64688e9ece85a00999f563c079c3c1009d8d3d630a6d4970097bba492884d0a6009b7a95384f35c2b009574e5bbb4377790099218b58bd5214b0091cc26131c3fe35009509de43b2f9ac7008d0d8776c16496c008b230a85faa0776008150dbb13bbaff5⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,111900,0x9170ba3c155ecfa00917d1c8a92cf89400000000000000000008d7f765883fdd81008dc1c155fcb3a780000000000000000000853c0a75a6837e200879c27ab00539ac009b748aefb264a460095b0f16575f558500999e2d888635a880093cdd957a3462fd00978bedb95380092009185a13e01eac650095361a5c976c57e008ded489c177e29300913911d307e85d200892dfb7ec53694e0085c8bba5c2c4e3a007786d5f187f070b⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,111635,0x8d8903c11ab966c00000000000000000000000000000000000089b4b1f19e6d3ad000000000000000000000000000000000000814c8f05facac8800977deb29ad4d36f0091bbbea010d76c30095a9f874237140a008fdb825f23ae437009399bad37c644c9008d9374443f9622a009143e78d3fa7c4e0089f76ce42abc6c6008d470cda4b8fd030083ea3f0fa6b9371007d339b191cd3476006f7c37f4a661756⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,111677,0x93886089c730d4b008dc7cda5c3bac0c0091b487197c8ef1d008be66570d17681e008f9fa7eda448a4000899500f7e67ba5e008d3d5f174620e970085cb417080c1fc500891b6a966f66b8d007d8432d6a839ab1007377bbf853481d800000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,113205,0x854f29472cf027f008561e3066c920da00856c7d429e9fb76007ff0e5f18f4f2c8008146afba508ad9e00816d3442888701e0073dfaca45a6950a00792548ec676cf620079917fc8599a51f008f8a63d0c2a24580089c77c76a309701008dae063ea55f53f0087d982af19eab8d008b8828fa4c6c7f2008573b6af5bc7ee90089119df08de131600818589ab469dfde008373a75fc573c6c0079d1798909d584d0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,115553,0x812c849bd6804ba00813c5f90d5fba4200000000000000000007ba9b7805e1ef64007d1e2c6627f173200000000000000000006f694fa3053f74400752e6d1a474dac9008b75c137f3c6c750085abd82591fd4c200898e55b7ba537000083b17495c0c17cf008760d5844c656ca008146e137696a4b10083e2a9ade0367f4007d4b55109deedce007f67055a4a163490075dffba707e96ff0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,117300,0x7d0f828dfb3689700000000000000000000000000000000000077a7a0f6c458e970000000000000000000000000000000000006b74929c6a4ae1b0087524fd83c349f2008180be8f2d6c53000856319abc2afbfb007f7f8058131b27a00833563b1a74545c007d1b278b6130ff7007fa3e30b655cfe80079142a9490fc7d0007b49e4415a7d4c00071698b269c97ec60000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118541,0x83292f1b0dec8d6007d5069d2da39b640081344ceb04defb1007b4ae387554751a007f08008b65bce380077dbd94797a2cd4007b5b2ae10a6ec2400739a9debffdc9440075fef6ec80f12560067bd66f0967d42f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 104934303907933138432588330107779199072075729131400360551584395

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K1N40
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
