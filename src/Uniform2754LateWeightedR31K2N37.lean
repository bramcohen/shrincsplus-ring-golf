import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N37

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,37,31⟩
def factors := Factors.ofNum 5188 9459 5841

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d529131ed952ed000d529131ed952ed000d529131ed952ed000d729131ed952ed000d729131ed952ed000d729131ed952ed000d929131ed952ed000d929131ed952ed000d929131ed952ed000d17357e68fa7a8500d129131ed952ed000d37357e68fa7a8500d329131ed952ed000d57357e68fa7a8500d529131ed952ed000d77357e68fa7a8500d729131ed952ed000d97357e68fa7a8500d929131ed952ed000db7357e68fa7a8500d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨452,65538,0xd5c2f676c14745e00d5c3b4da35b35f70000000000000000000d7230a51f6a65b200d7259e5dfb9d1440000000000000000000d73f4b44cfe98ce00d7531b1a4cafcff00d906cf50039ac6d00d3fee6348a1526200d95ec7c91645a7000d55516c6ef9989b00d9d384ec403374100d5c4369012e982900db3663a0e48530300d7274135913ae8500db92f54b13577ae00d75f3b1b78c960100dba22adb7f1247c00d10b020da86aa830000000000000000000d90201e9da4095800d9026fd4ad5b6e50000000000000000000d94cd4d5a40eabd00d94fcef764e9ed90000000000000000000d96c42135bc1d6c00d9832255c54c63d00d74b127eb4f650c00d72478fcf2c553500d7b9dacc26e6ebc00d7866cd319f044b00d92652342568bd800d902bab7784dcba00d986431af1ed23d00d951b2968253a2b00d9f72a3619c421d00d991226a1fd008100d9e63a0606583d600d303dc26e42d064⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨583,65538,0xd71a818b5ef2b67000000000000000000000000000000000000d5ee4d0f15432b5000000000000000000000000000000000000d3a4156de6daecb00db1c8c3e96f8dcc00d7056e080b5b11a00db3426c1c01231e00d71922822aa03f100db3fb415b55a86700d71b6e5a833f99000db3126459b23d0700d5f6a130bcd328d00d9c9b572120c1a400d3f6a07236b28db00d5221df7a12ffc100cd070d579f39862000000000000000000000000000000000000d9433a12ad466e0000000000000000000000000000000000000d91a818903ea326000000000000000000000000000000000000d5dc3f5b9f37dc300d96ad371f54197d00d92b52f6e19aee000d9897ed6fd9b75900d941ce1d9e7dcf200d998f285cb29e2f00d9444b81fb1894b00d98767c51d818d600d91f507b61f367b00d925387214418ee00d71dc74810e45f500d36021a5d90b9b000cf232aed0c0aa9e⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨479,69615,0xd96e00ad8fea8c700d91ce3ebfb68ada00d94fdb30bdaf46500d900336a53190ac00d91cc4f73ea788300d798e87dda3ebbf00d7a7a6e4ded8b3200d7093f76371d66a00d5c777aaa520d8d00d35e0781b178d0500cf5b7e3d011a21100c97f7dbab01aa1f⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨334,77506,0xd55d284e469677a00d564646bb5290b900d56924d63d12f0100d33f6bdd1df769f00d364edd5d0d0f7a00d37a4ce8566d6fa48cb7d2ee7bac44d200cf225cd0334d19a00cf8eb77394123f300db9081ab1c3240a00d7506c1c5a1725600db46304707c3b3600d70b88b1244562500d9dfe942131f48000d56c6192b2809fd00d92d295b5dad57300d387dca765ecfc600d7053a1e58e796500cfd107ba99ede6100cddff59db31360300c564bab7808647600d55dd5b6141c73100d56511d382af07000d569d23e0a98eb800d3404324875461500d365c51d3a2deee00d37b242fbfca66e48cb869baa133462a00cf23c680356942900cf902123962e68300db03db283b4334d00d750fb3aebf209600d9a923b149a771400d70bfdd222f7a6500d939ebdc51538b000d56d0efa80069b300d78c6c06af5e3e700d388b3eecf49f3d00d55aa97a60d9d2200cfd2716a9c0a0f100cd3095e98810d0a00c569d5991f7c38d⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨559,83082,0xd30a4c4fbd54f1100d30fb71843057280000000000000000000cfc6f6eabdb86d700cff997d7d2f05d90000000000000000000c921db6a49b22cd00cb652455c6cd04500d96f06ef13fd76400d52c4ef30d0eec800d91644d7b61ca2a00d3bb2a44ac90aed00d779c7a63b06e1d00d3137768f35053500d5b4ee86a9d59d100d10d8c23ebacde800d35e04bd61503a000cd0b10cc268ee1900cb03a17d84bfa9b00c18ebef31694fed0000000000000000000d30b55eaf5077ca00d310c2b4c208f660000000000000000000cfc90ecb6a5648000cffbc0face7a2fd0000000000000000000c925bb2b81894a800cb675ffb35d8ffb00d7de9349734fd0300d52d5b8e13d2b8700d76c9a808038ba900d3bcc25967e0efd00d5f0b995f54dc7200d314846323cd38d00d520e48a1f773d300d10ea62f430b95100d1d1ef29d9fb25600cd0c50b6144f31600c95baf2bead3f8600c18afac641be018⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨597,86676,0xcf74694db9c12f1000000000000000000000000000000000000cd34468bbafe4f7000000000000000000000000000000000000c5d88c888c28c3400d71e43d700f88f800d1ccc110915f52900d59f3bf3546f64f00d14456f3a37d8bc00d50b3d5872edf4000cf7ac23d510be8c00d3218d5e430ebbd00cd5205d09f567e800cfa23d32944867000c7f707bcb7e7c9900c7252a5ce8b33ca00bd7ccf0ae4b3b45000000000000000000000000000000000000cf7684aa9183f78000000000000000000000000000000000000cd3622b3634f88c000000000000000000000000000000000000c5dcbe5723a804a00d576610b00f2f0200d1cf3863a1adbfd00d510f11a20a1dbc00d1461af51f1e20300d3609e36fb9c8e900cf7ce2954f9e66400d180776912464d900cd53f5cbdba9ad700cf17f41940589ae00c7f9d39b3221e2200c58c3d4b301ba4a00bd704dfe57c706d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨648,89532,0xd306fc2ea9dec3700cf4105641b612db00d171fe53dbf9a2200cdb21db8473dd6500cfc6e4d1b307bea00cbdbcbe58bf9bd400cdccac86b79f69500c978eff650f022d00cb2313a7b0898ee00c3737eb8f80b76700c186b463db8c6fc00b916f03b0096217⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨530,92515,0xc7f546749760ecd00c9030e4ebe0972500c90895b3d0d572000c52317ad7340dbd00c55864ce672a0ad00c576c39d4c979d248bbf2ae2048ffd3000bf475b75582be7b00bfba5b2df877ebc00d102559743450c700cb94ffa61ba862b00cf5bc32f594879a00cb0618b4c00076d00cd926acd27ba20a00c90c5a005cc0cc400cb735f99dc9d98300c58a093a9b6d13c00c788806b3f8731100c1005e4458c903200bdf2ce4245a533900b5699218158911800c7f99c3769cc78f00c9053930273f38600c90ac0953a0b38000c526dfbf3b58a2300c55c2ce02f41d1300c57a8baf14af63848bd0c34c95e8d6e700bf4da3638a0421a00bfc0a31c2a5025900cfe661f91582c5600cb97d7132691dcd00cf498cc4ab2122000cb07fcc198825d900cd7f7e37ea46c3f00c90e84e1c5f692500cb66088d55502f800c58dd14c6384da300c785dae2184ae8d00c103823b71b520100bde8c8720a3205300b57473ff90f294d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨536,94962,0xc51512ab7547c1600c51e149417e57440000000000000000000c14b4003368d0c800c186249dfd2e36b0000000000000000000b98188fc4cf140d00bba2115645ff9bf00cd2d70f5823d98b00c7d37eaaf22799c00cb8b442851e8afc00c726503602968e900c9bd55fd760c59400c5245babaab08ad00c797f8e6bcf1bdc00c1ad77c3aedd2ba00c3d9ed4f535f27e00bd30c398666cf9a00bb39715b7d984f600b1b31faa08cb12d0000000000000000000c52008294a862bc00c52916e6cef6f6c0000000000000000000c15e031d058dadc00c19935541bfc3410000000000000000048b9e74b81029e1c300bbc7bf53a0d91ac00cff2c8a0bbf91b900c7e2b4081f47f4c00cf4704278ba40e500c7303b1b8acc4f400cd7070c06e463f600c52f66bc599d8bc00cb5187408599d0100c1c0b9b9858591a00c78818417ceddda00bd443225118cd0f00bf035234bd6c9ed00b1f619927b402cf⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1193,96059,0xc138509079d10f2000000000000000000000000000000000000bd99069e022854c000000000000000000000000000000000000b733a0249f04acc00c950554e8f80af700c5038c50ca3262e00c7b4b17075b102a00c343dc34b561cc900c5e90947c32e5e300c140421315f787700c3c23b8e7781cc100bdd428e657a673d00c10d3a12f1d258300b92b151b5b681af00b759fb67fb52e3200adac7f16de192f4000000000000000000000000000000000000c15030db6595dc3000000000000000000000000000000000000bdc4a968873a38f000000000000000000000000000000000000b7a155400d4a57f00cd164253bae16b400c51393444c7f4e800cb694a3d169eae500c35917cf62143bc00c99498598b0ec0900c15853aa22c064300c7747ddde20736d00bf007be165be1a300c3bd7acfc8d224c00b95f48f959ffefa00bb1e3deb0b0197500af2fa6ab2d3ba3a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1335,96466,0xc931cc278ff16c300c138b19f82837b200c78b4a6d27baa1c00bf8742d88f9b51700c5b7b534994dc0300bd85809fbb84c3600c38e240aa458a2700bb19c5068d44fb900bfc39921dac595100b55261211e94cf100b718dc90df45d2d00ab24bcc698d3143⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨771,114971,0xbb6c251ed0a20a600bb7a25fb613c11700bb83586a9ff9df600b7673222324133a00b7a71de0bae5b9c00b7cb89b751c53b848af4130e5464ec1100b17ab6703c6edac00b1ff62e4e28c65000c583277dcd019a800bfd155358beb32300c3a4052033fb4e800bde3aff1284d03300c18517927b72e2600bb899c7a1c4f6f100bf2508057a7d88d00b7e2a64a1cb41f300bb12353252e43f700b3284ab6391ed0f00b1583fe47ec5bfa00a76872932feac74⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨291,112515,0xb78654b1156a47c00b7941801fec0a0b0000000000000000000b39e2f3cef1303f00b3e59f179a44ef30000000000000000000abb473ccd79286600add458d54ce1aa300c18391198b3414800bbcda6ca1a985a900bfadb374e7c096100b9eb4e7578c22af00bd9a04b75597b2600b79db474d777d5100bb441f855f6557400b50aa5ceef28ac900b751803da9ea90500af58b714d465b2d00ad75e013c82b75800a389dbac9595e74⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨319,110935,0xb3b6ee092a5aad8000000000000000000000000000000000000afffa045bbcae2c000000000000000000000000000000000000a94b20231dfa0c500bd952f4942b681c00b7e232b6946186500bbc854f1abfdb4400b7052d0bff4f9a800b9bcc64f208a86200b3c28bf334316cb00b7681a2c2ef962000b123fe15aeeb03500b37ef691c0dc5cd00ab473bfbdff81b500a99a59873881db2009f739b6c47888e2⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨350,110290,0xb9b8490597261b000b504a30d8455be600b7f230f8d4d286900b31b86420863df300b5e6007b6866f8400afe746ba42e373700b382f06d27d425900ad2a2714b8c461f00af7ff6c38f9af9500a5f39dc0e4e1d2d00a58bb6c49883fd4009b2c9f71b1347f8⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨319,111159,0xabd7657f927475f00abe8a3a6d66733f00abf3f6bdcc0086e00a7c5ee193cca33700a90d202c412902800a92525f28b224fb489f468437a6d558000a1b024ba385682100a32566cf79d3f7c00b5e3b200b0e294800b11b02278d3181600b50e72cf1f150c900af2f3c38e7c7e9000b301d0bb3fd0c6500abfbaddf2cf8a7200af885ce5605b80800a934645fb4e90c700ab5cbcb17ba2f7900a354ba668ecd24300a16f6c9d2c5349900977fa6a4615382e⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨275,112232,0xa7f7cedd7e811e200a904a4bc9c2b52c0000000000000000000a3fcb0291f266f400a52caa0ddf265eb00000000000000000009bea86b2758b73b009f0e3ea0014874000b303d7cf8e342b000ad2c86b28a15fa200b120206ad29aab700ab3f867284dbb9d00af11a7f25a0a97e00a90abdf5b62cb9200aba7d1649ce130400a54b9a4079243b500a7a20e8d00bdccb009f8e39bf52f6c22009db7639ef4a71320093c0f0296db9357⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨297,112506,0xa516ed09bcda0a6000000000000000000000000000000000000a135f2aca545635000000000000000000000000000000000000997e2909ccaed8a00af16bf0c3ba075700a93ff0ad1b9d2ad00ad34e961152ece400a75484ef3c578ee00ab26c7d3bc9a3d100a51e5dc880f1b6c00a7cebc6d89beb0a00a164248e3fc152d00a3d681885dcb735009b7cbee6427a2290099f018b126eb3ba008faf4b26a1d2bd3⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨325,112674,0xab2e41d881d288500a5584081048d2f300a94e56bbe94333500a36da2f6810a10200a73db7c6301deaf00a13126848986cda00a3ea89daffd542e009d67b44ac4f84ea009fd69822dde21d4009723a63fcfb444a0095e2ae8a152b034008b5f126005ac705⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨291,113749,0x9d23f63f3345011009d2ec28da2e9968009d35da12156561700991189985b895d200994466e2e487970009961623d87b4f86488f87cf123b8dc7e0091fdd0535f1193e00935930640aa7a8300a7484b606d5482500a17187d5aedb15b00a566884d297f2c3009f826052c71df0700a34d18fa3dc5015009d3aaef870665b4009fed385d04691a3009973c64be00d1d4009baacfdd93546fc00939071444314b7c0091c2b99cea89d690087c8552d01eef93⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨247,114734,0x99369cd42fbc2d50099417bca2ac7f0300000000000000000009532ace53a4952e00956a890f8c2dd7c00000000000000000008d292d13ea0f483008f4171dc96d711d00a35cb2628ec77be009d84580254f23f300a17a27bb9ee5169009b93ab3721c4931009f5ef787d1adf7b0099491218df6d928009d09901e088c18900958fd8a50a48c4000990043a4d7cc8f7008fd75c38892eb29008f0fb98bda48b9800850d2c15ac61424⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨270,114822,0x955771b03132ff80000000000000000000000000000000000009176970d1eae04300000000000000000000000000000000000089d0b07fed25234009f72f40e0d3e4b600999a8e8c94ab6aa009d92d30e80b49920097ac1d910a0de78009b7895aab653ff1009560a7fa641a26f009921bd55f2f2d2d0091ae4bd727f7e1d0095216b65dd9e0fe008bc762971cc9e7c008b34425f2a83dd4008105184722d11bb⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114808,0x9b9033c285f29c80095b8180a66f0cc90099b2860065382e70093cad5b92cf50b20097956bd1e5b83a8009178114b1e4c77d009533a67c5d456e0008db48f84c9f0926009123476718615580087637c21ded72c30087217cc8d469e6e007b955d863125b1a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115475,0x8d6d682735e404e008d7a25a0315bd73008d82a62b28e9e1600895b6825cd0d895008996f2d5383c5c00089b89bd67cbbc52008107b12012f35d6008350a97b269ed860083b74749dce8f530097adf00e3a345f60091d7a9a3ed02ed90095cead9faa838ed008fe6026d050b9680093a88938b0c7918008d88478b1e57aa50091373d623345f9e0089cdc334dd19fa7008d0e6d76e5f7c8e0083f85ccb0dc340100830a0bea028004f00791e086f648b4df⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115814,0x898869b2dcecfa70089958488820b6b20000000000000000000858bfc6a22a49580085cf0df065b8e0300000000000000000007d88deb00cd7ea1007fb305e8ecfd0390093c2414be50bb5c008ded554bfaaa14a0091e423412a9e7c0008bfcb9d0644a03a008fbf16b9b573d4a00899e89346e1f41d008d51d7a2586d8850085fb1bf97299d46008949c34811166df0081339fe72171396007f514c12383403200755e8978927f39f⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115220,0x85abf387a636b9800000000000000000000000000000000000081d67a330259f0c00000000000000000000000000000000000079fc02ea33b8f39008fd30980418b978008b00040c68f19e6008df914f50ec96e500890a03df9717806008bd79b7f00e4a700085b70806954586300896b39c478e3ff700830d2fce4ba1d1100856c937598e0194007d1b6e47da6b3eb0079f4efba3a0a9c0006b7b5e4794348b7⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114835,0x8be0a4e661c62d000870785bd7289e17008b046035e5a7aa70085122869efc25840087e4ec5b15551990081c056fd299655d00856e03d9855ea2a007f00519ceb9df770081504067d152af900773224d56814cda00713713845ec514f006359929658c35b1⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,115830,0x7d823225861d6f0007d96ecd4f31bd2f007da2a97e869ee53007931bf2e24bd79b00798913ff06331ad0079b412ad04bbb7d006d80af3ba2a8e7d0071d02f4e65d428300733d6ee0187c37b0087e96c00388179500830b5682e8de154008705657633407d1008110e381831e8fc0083d6f325ed303b7007daaa8cf6caa9a900814b37658a348580079cf3c2a72fd483007bf1ba5c05f297e00736fe2d0256ba5700676b1058c46de8800000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117547,0x796de1d58d8afb900797fd47ad6cd7df0000000000000000000752072cde7b9713007574a964998262200000000000000000006921c2bbbcab407006ddea7216cfe5ab0083dd06331185d31007f02ec829aeb4470081f57ec97061599007d03ad15167bcbe007fbb7491e1e44c500798bbb005fef708007d36422698946990075a8922632355960077ff1be6ddf65c3006f7b7be6e43bcb60000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,118645,0x755fe04b3672a0f0000000000000000000000000000000000007131d31e7bcea7b000000000000000000000000000000000000652acacadaab504007fc2fb52483f3b20079e79c6fa4a101d007dd5eae924488900077e4a4e8c113dba007b9c363daa9260900756d83b96d0569d0079205556dacf80b00717e106bc77d8430073ec1ad043b0185006b1e1bf7be7af0a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119426,0x7ba2bbed5841fca0075c3748eeb20ca90079b0e87a389a7cc0073bc92c38601728007776942f7d35a54007147ddf7bc94d160073fb5e1b9e3330e006d320fcf34ba0ec006f88a5c5555fbc000616532fc7cc739c0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1598764791858750843791902811128784966900258059595919589822152

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N37
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
