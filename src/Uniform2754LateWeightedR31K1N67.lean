import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N67

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,67,31⟩
def factors := Factors.ofNum 4263 5128 4421

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d3421b108878dfe00d3421b108878dfe00d3421b108878dfe00d5421b108878dfe00d5421b108878dfe00d5421b108878dfe00d7421b108878dfe00d7421b108878dfe00d7421b108878dfe00cf92a1d4aa9717e00cf421b108878dfe00d192a1d4aa9717e00d1421b108878dfe00d392a1d4aa9717e00d3421b108878dfe00d592a1d4aa9717e00d5421b108878dfe00d792a1d4aa9717e00d7421b108878dfe00d992a1d4aa9717e00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨46,65538,0xd5d41a287d945a200d5d4d88bf20073b0000000000000000000d72f00f5753906500d73195017a2fbf70000000000000000000d7517e1720c745f00d7654dec9d8d89100d9109f04b87255b00d508ec3c5c09b5f00d96be4928e0862a00d561c2f7dc9140100d9e53d8e6c443d300d5d55a41cf3696d00db42bc06f68703000d73337d90fcd93900dba5a51ec44662000d7716dedc9a719300dbc43ef9d27514a00d30b84498abdc580000000000000000000d7203ad1312673c00d720b1fef2c71ed0000000000000000000d774dbbcca7d39800d7781615d6b41c40000000000000000000d79dbdabc18719700d7b68b5e883d50700d5745ec4095ce6300d546730018b8ec300d5f0fe4e026a70e00d5b3d180ac601c600d74b38beb0a816700d72103310a8042400d7b8017bfd25c8500d77a2274bd8434500d91d8a926e8485f00d7c5b96ffff351600d91ede8ee5c04cb00d31f5c66b073449⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨59,65538,0xd737f893176a831000000000000000000000000000000000000d718c3f48e78730000000000000000000000000000000000000d51aff663c4901f00db34c2f16ab83e100d71bdf697e57eab00db4ff0d2899534300d732e8e0babc62200db5fb02877cbd1200d738ee06502c16000db563f3fd360d8c00d71d14f90117fbf00db1049b63e5cbdc00d545fc05c8ac89700d7447ec7718916d00cf8b69d5cc57c68000000000000000000000000000000000000d78024068327544000000000000000000000000000000000000d75944a8335d4b1000000000000000000000000000000000000d5585e7ac99032200d7aaca60cbbf70400d75dd0f45130fc100d7d0f914e0d1d4a00d77a1f0cd75a8fd00d7e780bd618e17400d781575143b5acb00d7db8146c276a6000d75eac1644de06000d7799340c9c5bb800d58e2fc088d2cd400d3ac7c350e1b20700cfd6507ff483054⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨167,68808,0xd7c7b8418e59ed500d763422a55d5f4a00d7a8e329eb849c400d7458333b0e6ab000d7720dcdb7c8e8000d70ceda5f77f57300d7214bad73f4e5c00d5776ff59281bd700d55e0404f6005ca00d33ab6c703bb9df00d11f83783045e0700cba1d990b38557f⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨347,75731,0xd508061f0e8135000d50cc83598da07100d50fe836fa17db700d3123805a2999b200d32cc36fa92377400d33be35ed633e9400cd0523343b347a200cf3610b616d53b700cf977cba4ccffc400db116e54553449500d5cf1d74099717c00d9ca59daae152ac00d57c7fb5039be0100d9605588a1f394800d5120940c90df4200d7daf2b6f3abed100d3457c5c71ada2600d5da3bebe00b24400cfd31c39b1a589300cfc63829b1c538000c72fdbd2a8fff8b00d5062bffb7639bb00d50aee1641bc6dc00d50e0e17a2fa42100d30fc1d4de5289900d32a4d3ee4dc65a00d3396d2e11ecd7a00cbf6e43281bbeed00cf31382899a9fa200cf92a42ccfa4bae00d780170d44515f900d5cc36ed8dc073a00d7431f6d06acb9400d57a151a153c85000d5f233618e7308c00d5102f2171f05ac00d5514490daa681600d343062bad6690d00d351d4271c666f300cfce43ac347a47c00cd2e39b42af582700c71ed2909d13320⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨507,80667,0xd1cc20d4fd78f2c00d1d40c89167d1880000000000000000000cfba8c0e00fa85500cfe23d13789faa40000000000000000000c9a89c7d590505900cba535443c415fc00d91a117381707ea00d3d2b58af4e993d00d7baeb53987031000d36613f6c10197f00d73be2da4809e1200d1d9866565b138800d587d41848116d500cffc65f02983b3600d35f46004ce726700cd26c9dd078980c00cbac1b4f06b916400c37cf844427a3210000000000000000000d1c4c2a895c0c6300d1cca365e30d42c0000000000000000000cfb0e362723507f00cfd861e21be1abc0000000000000000000c98425807a89c6b00cb917ba94df8fbc00d58df344c4bdea000d3cc8205940c77600d539bfc79746c5000d36112ddafe56c400d3c0d1c64bf562d00d1d215c9f1f554900d317a3b9f2f831d00cff26aaf78a6cbc00cff7596469930ff00cd1c782215cb1bf00c928901d7f98b9d00c338387f8b7e576⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨484,84206,0xcf686ea69a0b897000000000000000000000000000000000000cd4a36e4aa8ce40000000000000000000000000000000000000c77286e6465c59600d5f0972cca48bd000d1943f563e5764900d574ae6c68d0b1c00d12785da522b62f00d3f6889a0f6eb9d00cf6da14d353a9bb00d321ed15a50d70c00cd63b83584ae31300cfd0109bc056ff600c9431fc5228eb0300c90c469a170e86a00bf91fecb738cc13000000000000000000000000000000000000cf5deaa9bcb9024000000000000000000000000000000000000cd3cd739544ced3000000000000000000000000000000000000c74536af2db96c200d35f5511cc4aa8000d18b19c9204abe300d308e5eeac1e39f00d1203dcc4d9befa00d1665daf2ce4ff800cf630c472772f1a00cf9fc52b9a9375300cd560781c90524e00cd4ea98442c4d5e00c929e82aa58f18300c57622ae26bb9aa00bf3e76c18052979⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨420,87285,0xd1142b24e6c83a200cf2d8603a94d9b300cf90fb684a596c800cda4c836951524a00cf01b27028ba14a00cbe42b76e02815400cd162f4f1c5f63a00c99f8c21df28e7d00c98c2572cee77bc00c507eb01285a20200c1b83c3d12f706f00bb1457ceab8a484⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨285,90355,0xc91ade4aca3724c00c9236f4c5858ee500c9290f9a1553ff000c5705768c08c1b000c5ab1a3892f310300c5cc9568f158fb584bdbdde8c6b3e15900bffbacf16ac131600c14f8913f729e9b00d108347dcf81e1900cba218b9c5e6ad100cf6d8759c8aa9b800cb1713c30c9ea2100cdb831a38bc760700c92ce4df0245fdf00cbafc9308f1f3b900c5e1d4610bba02300c904de4406e016b00c18188fdc048e5700bfeae543f03789d00b7a1a332016d48100c91b91bb745792600c92422bd02795c100c929c30abf746cb00c571a33c17e1fe300c5ac660bea48f3800c5cde13c48aedea84bdc5bd0502eaac300bffe49376609e2400c150d736f4ce42200cf51ec04c13f04d00cba2f9a550ac1be00cdd65f0ef04b05700cb17abd0a3bad5900cd1ca9cec12f6e400c92d984fac666ba00cb1a070cae7e0e600c5e32034630fe5700c75c64a8fd741cf00c182d720bded3de00bf44a5a948a2c9a00b7a5ab8e2ea38a5⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨379,92655,0xc55aafea837ccb700c5647f1935d4cf30000000000000000000c1d7f354242929500c30e56dc851d1520000000000000000000bb87d2772c7942600bd66a197dfe76db00cd52aa7e0251c6700c9093bf7fc5b3c200cbc9395499bb0df00c7594e7d0ae749c00cb0d16cc3e998fc00c56b52ad63fcdc200c907582439db4dd00c32538e5640221400c55a0059b1f93b900bdf2a8d58970aa500bd65245df9aa14600b523f6ff17754310000000000000000000c563b71ec8878a000c56d8a73c30edc70000000000000000000c1e803d40d84dda00c3166c699c3bb6a0000000000000000000bb9ff29a7212df300bd78162ba81f63000cf7d5478621c93f00c90f5263802256300cf016966c10c6f300c7614a0e8fbf02300cd2efceb797c68200c57460dbaaf75ce00cb2884feca252e500c32d56e341da89900c78596e4fea4e1300bf022e3317c228a00bf922232d05dc1900b51e85cc929428c⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨802,93501,0xc1b1be5c973a3f6000000000000000000000000000000000000bf4100c897845e6000000000000000000000000000000000000b952697e342c96600c9a14415ebcf12300c5458f925d27fac00c917a8c58887e2100c3a54f822844a2800c7484890789369000c1bb1a2fcdebab200c5438641b71596d00bf65adf514e258f00c1b244012760b2b00bb1777dcfb9a32100b9c1f4f21d342a400b134fb91c1d565f000000000000000000000000000000000000c1c950242fb13ce000000000000000000000000000000000000bf582b9b34ffc68000000000000000000000000000000000000b987d9484c84fc300cbd5d4e9aec3e8200c55471b5331f6c800cb3ae3c86afb00400c3b96aab0e3d42000c971a3b4abc3fae00c1d2d20708aa5b900c76c47eb7e660f200bf7d4af01de392300c3e8f9124c96a1300bb365d9eb5e4c3400bbfaa40d9d61fc600b193961baa8d1e2⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨888,93723,0xc91eadab60c9dad00c1aa3b3b2f6ffad00c77f5144d2b4de700c1146febbf786a500c5c007f16d9094300bf2416296373e7200c3b3e88b46b1a7600bbd2d41bca9a4c000c11878e69c97f6100b756b59e8a16d8c00b91436645dbf37500adbde3924f72495⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨534,98854,0xbb7ea04b70cc9fe00bb8a4745870591300bb91ee67cedcf9000b7ea709a563252800b918f8f26c193a000b92d57ffe01ea6500b16b4ffdd0a337b00b369a542490aeca00b3d80f1df16573400c3e71dd9665390f00bf4e350bd3e021800c334b47344fcbf200bd98e3e164f981900c1561b71dbe082800bb9725267ac869200bf3b7d1284de3c400b93a4548ec8b56300bb8230072f68b5e00b50dd107568f79100b3adb5800637c3100ab4cef3e3cbb722⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨326,99776,0xb7eb39c550ae9dd00b7f884e1f30ad7b0000000000000000000b54d9372805d9d600b57915c17ffc9b40000000000000000000af2073886065be700b100c6bd1a9f4fa00c139666bf09a10b00bba6e4474347c4e00bf8a4e11a8b71c500bb013bd658e7ecf00bdb4ce07a66d43f00b900e2adafe164c00bb9a5622c9abb4800b5960128969bbd100b90d64dd4632c5600b16126ca957036200b120575961d384600a79efeba10d8bfc⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨380,99896,0xb5440226f73760b000000000000000000000000000000000000b1d6ef9112df87a000000000000000000000000000000000000abee9354d55017b00bd93a1b85c7aac000b90e0cf45c4ec9100bbfc03e931eeb0e00b74917c022aeb4e00bb1a85dd289111200b54a84b36bc17b900b90b104615144a300b3039252de9bdb100b55e6079b727d6200ad9176c10247f0b00ad6b6df0a9804da00a3d955fa15cea91⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨458,100221,0xbb076e78e57ba8c00b55cd0f90cd6c6900b94a1c436afb7a200b3a6e47438fa4ec00b76c13cea1b305000b1a36e93e86d41a00b550b0a86d2552500af3a213b71931c700b1a07eece10b96000a99b7b21d116c2b00a9a515df2615655009fe698b896582de⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨325,101462,0xade4fd39009ed3b00adf3d4c9230fc1100adfd943ae1ed08300ab2929f5c40668400ab559574d6ff5ae00ab6ee4c7a7ec26984a38e87dbbed8ce100a59aaa5af2eca3e00a70d056a2e0da9b00b757f3d7b685e5a00b1c02c6feccddd600b5a8829adb23a2800b10aea1207a5c3300b3c96f4f9f9623100af021c2e0474bd100b19800a48c2bed000ab7ef45385dc29e00adda54ec873cf7b00a733ffbe5b710ee00a5f2b3d69f19ce3009d68969cf77eb46⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨296,102471,0xab32e6e843cf22400ab3b573748a68290000000000000000000a78f0a491d616ea00a7c47ed06aed6860000000000000000000a14e48f65d63ad100a326d857575586700b3b4713c58730cc00af18f9774f3e46200b30b1fea80851e700ad4c4b55234bcac00b11f1cf51f4962f00ab4136d60b801d200af0477546caaa7400a7e80b46409ef8100ab4764a1776833f00a3956909e75300300a35926240b1508f0099d9bdece9c644f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨356,102649,0xa790470deaa931a000000000000000000000000000000000000a518a6e2bc64a0e0000000000000000000000000000000000009f220da1663316900b1156a39afc383b00ab62644eac6d66a00af5396bfb42d17b00a9a3bd20ce7041e00ad6e9b49061125d00a79877089fbcf9400ab4fa13e61fad3300a535fdbe009fbe000a7a9b5bf0b8193b009fd1a51b01933c8009fb715bef77130a009713f4500c066d6⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨426,102885,0xad65c46784d515200a7c4b681fd6d98600abb4a46c451665700a70b2d11dc3531300a9d49df31aead7800a501ab9399fb99600a7a5ad3259bc51600a17777c2753d51200a3fd021239f9742009be71c6c01f605a009d02f1d0f7ed9210093238159c20e2bd⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨294,103948,0xa12a75bb39f1b6f00a13393ec1b5c41d00a13990f3bf53d9a009d67b64084d388e009d9cce2ef125872009dbb0eae2f8f6198495e9110726534240097ee48480969b5d00994289170aba59e00a9cfa141de1b0d000a5212138e987b5b00a91755fe97551e200a35039ed848a4a500a725f6b60b5e38600a13da5652593e3100a50088fbba8445e009dce410f7f1ea8f00a125dea724384c9009970ad6e7e9fbc100993bc8b3483cf24008fba46aa86b4914⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨272,104730,0x9d7c614e068bc99009d86c2a63d9779b000000000000000000099e8905d3286980009b1468e6bea35a40000000000000000000939f9a58140d23b0095684ae9a1c730300a7258f4842bb4fc00a16a6d5a241263e00a55fc75fba9622c009fa3b457be9978d00a3728961f174ff2009d8dfc2c07efffa00a14a2d78cd7c443009b29c5136727f9e009d99e89bbca7c4b0095ebf255c586f690095ba3bff01a620d008d26a87ff9e4c9e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨330,104703,0x99f4a794d8f0e99000000000000000000000000000000000000975b4e4970a7d8a000000000000000000000000000000000000916c15e9eb64cad00a37655e4aa66caf009dcb2ab30b5a9f400a1c1810b85e5421009d0ad6cc6f43a28009fdcac03013db7c0099fec55c39bc889009dada4d9b01a48b00977ecca2570a055009b0daefda8fbe2800931fa7b6f38cf8f00931d5e000343aa500895ccbacfb34740⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104793,0x9fe5a5db383d971009b2762ac187d406009f2323506746dd0009956aa3fc8be994009d336e6353361210097459f431ae7a5f009b10e43f99219d40093d5f199bc2da30009747105e92ab774008f33ca502329fe7008f54978fee6227e00855b53761442804⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105437,0x93812c32199d1a700938c342d3a4a8f700939390c274feaaa008fd6c476ede6a7b00910b6e5e12ab69900911d8c55aa8c7ca00893bf92aa463b1f008b4f52b1fb545a4008ba82bf11e1619e009d3883aacecc5ae00977b3b52577af47009b7385bd10d46000095b3473038f1169009982e0417b825e700939870ca189843900974f3b2cc69d367009128ef124dc31dc009381efa1a073196008be086028f5b22f008b8644fbe15297d008307216f5f7073f⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105649,0x8fda718c4e57f34008fe7541df1db0ea00000000000000000008d2dfa84739af48008d55c4a3495214f0000000000000000000859368b0a1425420087a4cbe1b6896d800997bd240c4d59840093cbc26c01a5e0b0097c28f762ac6405009307993ad417abc0095d675a074420bd008ff027dbb3c986800939fa27771d9bf8008d6fccaed1324cd008ffd489a8d1e03100892463c29284e4e00876c02c3b19ee80007b20886acec8613⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105473,0x8d1cfc00e19a70800000000000000000000000000000000000089782369356134000000000000000000000000000000000000081c4559b65366010095bd546a610606c00910d64b4e59b3030095089c5c496731e008f35a708bfe4490009314c7c2be7d2e4008d23166e80bc94f008fe7ec23ed719680089a3a1f454e12d4008d204173ffb1090008502a8dbdccf508007facae721866af50073a9180781160d0⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105927,0x93035f2d26f3196008d3937e0cf718ea009131b96d1ae30e6008b641d9f8542711008f398d571f8a1c4008944a7c5e6ae469008d0709e97ae8dd10085a583f8b74879100890cd41ccd48203007f0a9eaef1d762300779b5d737ec173b00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108013,0x8528596768e01070085375c1f7399de700853fdbe1fd5c37e007ff964beacd8e08008144813b3fdfa07008167db75261935c007549725622f4185007992dd1dca4c889007b13c13e51cdcc2008f227ba9222138600895bf0915f19a4a008d4d59abaaee25d00877ea50b6d67901008b44e0bbe3e12e2008545a666c4bd52d0087eee2dc0de701100817e30f45ac450b00838c5d9b3587069007b3fb1b29f6b9000000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110826,0x811ee1fd7bf57a300812c50a5568ed2300000000000000000007bdeb4b7fb5fede007d34b4a3b3c970400000000000000000006ff04e6bd4a58f200759f6ba5c938502008b2d4c9b5c921a7008564fc6f44f799b0089501e0261d656600837c6636e3fd22c00873c416305c09030081353ab8ab7d3910083d5cbf6396ef1e007d5f74d6b01122f007f97ea6ec8e0b86007749a89a1532b560000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,112783,0x7d1689055a4fc2e00000000000000000000000000000000000077fcb42eaab4f4f0000000000000000000000000000000000006bffc68cc199f620087274c8bc862acd00815b42bc1269c9d008543b40a02e48f0007f6b4decc22ab4f00832b0fa289f27e8007d20f975d323ab0007fb7d2f0c9c631b00793d3bb5d4fc9b7007b895f1e98190cd0071f0a02bd61ff000000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114093,0x8317a8c08a7cc2d007d473ae03dd1d1300812ea133f9af80a007b51626c5178b15007f123cf280a8718007904d297962b5dc007b849ad938b22610073fd856e52d59d800773a0a230984721006931e8717ac92d20000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 389293861413665567906935170979196969662525744993069388648329891

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N67
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
