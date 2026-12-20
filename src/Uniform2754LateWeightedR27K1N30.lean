import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N30

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,30,27⟩
def factors := Factors.ofNum 5432 10352 6137

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d5451ee98c8b94100d5451ee98c8b94100d5451ee98c8b94100d7451ee98c8b94100d7451ee98c8b94100d7451ee98c8b94100d9451ee98c8b94100d9451ee98c8b94100d9451ee98c8b94100d19666a3efae79200d1451ee98c8b94100d39666a3efae79200d3451ee98c8b94100d59666a3efae79200d5451ee98c8b94100d79666a3efae79200d7451ee98c8b94100d99666a3efae79200d9451ee98c8b94100db9666a3efae79200d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨649,65538,0xd5bec27b5e4266000d5bf80ded2ae7fa0000000000000000000d72029463ea500000d722bd52439bb920000000000000000000d73b1f52907316200d74eef280d3959300d90461ad3c11bc700d3fa3603a30415000d95b8ae3023ab2300d551f5e77b67e3b00d9cf2c10768ff8c00d5c00294afe4a2c00db336abe046260b00d7246029d9398d300db8eac567e99a9600d75b0f293952e9600db9b1a8ae299c7900cfa6bfdbd34e0bb0000000000000000000d9183d155080b9500d918b560a7500670000000000000000000d96951f7e2297c400d96c940d126f4340000000000000000000d98a50c5d44c73600d9a359e81b78fd100d766fadb50c076c00d73db7917dd987200d7df1afb568c43d00d7a81fd00bc89e400d93f1c6140b5e1900d91907554fd4fb300d9a70228b318d2a00d96ea554800034c00db1061528ae2aec00d9b2ac5996b34ab00db053238bbbacd700d1c03de086784ef⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨812,65538,0xd713cc7031b22f6000000000000000000000000000000000000d5df8e088d50199000000000000000000000000000000000000d3864409ef2f0ba00db16d2db654c9e800d70023205a603b500db2da9ade6ae40d00d713233f7afe15c00db3861d42210c0000d714b720dfaef5300db28ef7981f39f900d5e7cf6ab9478ac00d9b79133cc1995c00d3d805bcfabcf9b00d3be1fa49ede03200cb6f3344421fd90000000000000000000000000000000000000d959f8998a530e0000000000000000000000000000000000000d92c8828ffd4dbd000000000000000000000000000000000000d5e5a0abce3f87200d9851b7a8397cbc00d941869e4aad46300d9a59b3473a452d00d95949f3509de9800d9b55b386edc67100d95b212bce2ff9f00d9a0ea91771f19600d931bf78c71c73900d9344ec713baec400d7267878c7acb0a00d327f7d7f24eeab00cdbe5cb4110f5e6⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨536,69790,0xd982fbeb124573700d92d377b6a2b96500d961e4fc273a4be00d90dc90a0f4769600d92a50656baa2a900d7ab498c1e1245500d7b6f4aa5f7852500d7108d6b3c2bb9a00d5cb444e1e3591a00d35288e1614a60600cf0b35616738e9f00c919022bd3fbdbd⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨415,77899,0xd560e55d08ac30c00d56874b99e2194100d56d6bd0b42112300d338c48234e720f00d35f4ee755e99e200d37544a414aeee13acb3aa1c435ec1b400cf0cf0a9bd88dd200cf75bc63f51fde500db9e609ae7ecf5300d75b74029895e1500db4f59b5901142e00d7124e51d8e847f00d9e880e7ead7a9d00d570cdccebe926700d92d7ac7c3751ba00d38333fe6c05a5000d5f9070821427fd00cfb5df2ed33f07c00cd6d717c981837e00c514108873d6fe100d561e0540a39a4a00d5696fb09faf07d00d56e66c7b5ae85f00d339f873fe9646c00d36082d91f98c3f00d3767895de5e13c3acb47a2048783fa400cf0ee3a0a7b6b6200cf77af5adf4db7500db2657b62c851d900d75c438860de78f00d9de96fc194419e00d712f85e3aec7a100d95df573ba65a4a00d571c8c3ed769a300d7b2cd77f54312200d38467f035b4cad00d56fa733f4dc1ab00cfb7d225bd6ce0d00cbfd40f3630aed500c51753c8d998c38⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨647,83649,0xd304561ab7700d800d309dbd51a6e62f0000000000000000000cfaee6d41bee9c800cfe1af96140dcd80000000000000000000c7d1791ad1fb33300cb3f6ad08e5287500d971207083c17c300d52d41a75b1e07f00d91597e57677c6300d3b87ff610cb5cf00d7746a7bd11159900d30daf33b6ac9b000d5a74b8c831bab800d101a97ec0b234100d3492a8487d2de300cbe85a80f0590bc00c99370a89af2c0400c1305d6373745650000000000000000000d305dabb4fc8e0400d30b635c8d4ee310000000000000000000cfb217607594e9800cfe4f8d292334880000000000000000000c7e1f8cef505fb000cb4351febbac6a800d90781047a37ef500d52ec287815505d00d78e50e75405ff600d3bacc7fa33aec400d70c2b04120de9100d30f38b54375a9800d532a3ec466651a00d10355f2445b69c00d1e07630891c3bd00cbec9fbe4ae846700c926780a3b28fdd00c132800327c4b75⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨688,87316,0xcf612e866d7b17f000000000000000000000000000000000000cd1bf36f69b5ec3000000000000000000000000000000000000c575132c4e6ec2f00d71751082e941cd00d1c04b502c7fb3a00d591b687fdae08800d138924f534e18200d3fee6127a1025500cf677a1e962fe1800d31023ec33ba12100cd39244f8f5ec5d00cf7dca535671ece00c7b591bfcb5189b00c5bc009dcd0806300bd0ea5d475e44b7000000000000000000000000000000000000cf6464cd636273a000000000000000000000000000000000000cd1f0cb1801a764000000000000000000000000000000000000c581575789c01ab00d58ffd21f2d87aa00d1c3db3566b001000d5212e053ce27e900d13b2afcc3404c300d3712d8aee2c0ad00cf6ab7ac11da58200d18bdfd15dcae6000cd3c5b3399fc7e400cf18302ea88191b00c7bc3adc47d72b900c548016ea45af2300bd126fdaaecc7de⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨754,90197,0xd310b5ad5f47ebd00cf305c2935f289400d17c71191bdf08900cd97cd9b0eb6e8a00cfcdfed59d513e000cbb82639b5e1ebe00cdcb46f487f85bd00c9530b0c809a43800cb1775a0c33aba700c32779fb51548a700c1314158030599300b7736654168d4f2⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨635,93217,0xc7bf34f752008a500c7cec8344d42fb500c7d902e8875544800c3ef31a0a7eea5c00c5278a2c4e68f5000c542db5da1f278500bb65d7c18350c8500bdf87620651d64700bf57b293080012a00cfdd2e4b69f4f9200cb74e7b6ed840af00cf3e4a5528e730f00c9dda4b70ea3a0000cd6b3150267fa3f00c7dffb0389a64ef00cb477038d69487300c55430febc7357800c746048ab95173400bf8fad0fdec988000bd54dd012c029f500b3dc9dd0d1640ec00c7c302030c1c57b00c7d29540075ec8a00c7dccff4417111f00c3f5afc3da29f7200c52ac93de7869db00c5461a6f3b102103abb838e197c405c000bf0120f1ea60c0500bf5c9874bfd220d00cfdf10d9ec6cf7200cb776b8cf68691000cf41bbcd5e4b85900c9e0fc04a019aec00cd714995b4f7c8100c7e3c80f43c21c300cb5111bacb2393900c5577010559100400c75b3e1c134295d00bf9492f1969b96200bd656b327c3612f00b3e91bd6d530323⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨582,95814,0xc3db582c265532d00c3eba0b72ec7ad20000000000000000000c10c24eb5759da300c13ff9c362d4a770000000000000000000b90d173fdbd45dc00bb37ffc6170d2aa00cd0db6b77cb374b00c7a0c0b6bbd0f9400cb5dd97cc0b5d8700c7031204d45001100c983812e6b5b93b00c3f6fb7de59004200c7596261461339700c1629f7f397ddf600c37b6aee76b976600bbcebf2c3d348e500b9a2fc767578d3b00b11641f9384651c0000000000000000000c3ed09acd8b5c9900c3fd68b84ad39e90000000000000000000c11ae1bfda59e2d00c14ef93874ab39c000000000000000003ab95c855fdcfe9f000bb538d10044ca4d00cfdbafc09c6e80600c7ad3b15dd8efe700cf348289c2f05b900c70b2cc68483f9100cd55b72aaf2c01700c5046969c4ba03900cb309281478b73f00c171c93bc639be600c74e958bc9320c300bbeb38d45c045fc00bd717a2176174cb00b13fa3d578af7df⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1290,97088,0xc10136ef6de8664000000000000000000000000000000000000bd3ee834fec4082000000000000000000000000000000000000b5a266762d4db8f00c9224298210ee6500c3be013825b4bf700c77418a306f7b8c00c3122c316d34f7700c598aeafbeb6ec500c108317d232169900c36d8091f4effac00bd71c2bf5afc57b00bf9fddb9e2baa7500b7b2c7aeee5194d00b5bbe9066398eb800ad06e619e03b051000000000000000000000000000000000000c1139061c12ed8d000000000000000000000000000000000000bd5f44e66220449000000000000000000000000000000000000b71fe27eceb43e200cbffec734e4dc7200c3d75aa74b92f4200cb4820b9c364f3400c322cf1dd50e75100c968640b7a6dcec00c11ab315e65c85600c7425020b5be9f600bd930f362e89d0a00c36eb9c6abb019100b7fb3a5500ed8d400b98774bd625419a00ad6fe6365ec5800⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1484,97612,0xc90e551fe75dac200c1003b9ce0743aa00c758a1d9a69632b00bf3b7706a018c9700c57791e3377073c00bd316ebef7fc83a00c34a16dcb66536e00b9a4e487e18c29f00bf6414e0ab5475200b3c6448f60badf500b56f543d2eda4d000a94a92bebbdc308⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨871,120419,0xbb330d9fd84910700bb3fa84ffe30ec500bb47ef8248031d200b71423da57271aa00b7487a2573bd82300b7664c4fa3914723aad8adec350059c400afffe2ce10540ce00b15d2ff4c33555a00c583f5a7182a36800bfbba9e7695e03900c390f5404b95abe00bdb601586ead50800c15e93ea16ca6ce00bb4d934da1eaffb00bdecf2c4d07ddda00b77938ada63dc2e00b9a23974834013c00b19640eefffc2f900af9b0247ab7478000a5874b06170fc69⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨281,117289,0xb737beddd88293700b743a78faae64fb0000000000000000000b32de2bb4a0451900b366efccc9613b20000000000000000000ab04221f5942cf200ad31ee05f0007b200c16c066af6eef6800bb9c8a81dd9e92200bf823aa2fe0784100b9a2f12f93a34d700bd5d9f36d6df27600b74bfaa7aaa3c0b00bb03a3cd57ed63f00b38d0eae584b0fa00b5efe3f7973f87800adcb61fbcbe086b00abac6de7435275e00a1a7ad0c7caf944⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨310,115324,0xb34ddbfa01a0709000000000000000000000000000000000000af6661be42597c8000000000000000000000000000000000000a782aa75032bdde00bd66457d2536eab00b7964654e03fe4c00bb8341ebd7e2d3e00b5a551e5353ce6d00b9677632daa537c00b3578065a05cf8f00b712d1f3ed8df0e00af9eb30edcdab8600b30ee13856b6a2600a9a0461fb49127900a7cb0a8af631e26009d7f605219297e7⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨339,114403,0xb970766d93fe40b00b3a02ff5878e06a00b7911acca905e1500b1b29094a601e0f00b575cbb4523818d00af6229c0a4be09800b319df75c6aaa7500ab9305c6cbd81ee00af03859488ce27700a51e816ae6951fe00a3a7cdaa02bb41b00990bd2b434ac4d2⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨294,115130,0xab4595e793f5dac00ab521e354a940cb00ab5a595487298b700a720bd1c722006900a759ba8637dd06900a77a335f74cf5d43a9d4e29b81a2b7f1009fe0ae633d7ea2800a14907c98690c7c00b580e5ff3f07f1a00afae1a7b0f3a2ec00b39ea8c86f8ac8500adbae733517b9fc00b179e9aa1e3c81900ab5ff4e5f76276400af0fcb70d30543700a78ece6893b048200a9b7f56e4f701a700a17f4f2ff433d2b009f685b3352279eb0095643cec390657a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨242,116156,0xa74bc77df88b10900a75816e263bd9350000000000000000000a332a3a211abf1900a36fcdd69cd780d000000000000000000099eae4f36a94207009d245e2e33d3fd000b189c63109337af00abb3495fc1d52de00afa4eacb900582d00a9bd0aad38945aa00ad7e5c0d8e129e600a760afa32d01c1900ab180398fed278d00a398b4a7b9bd97800a5fb1e1f4f2e296009db5bdabc577027009babe3c8a45db0200919961252e05b2e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨269,116407,0xa35ec179694925b0000000000000000000000000000000000009f6730f42f75e500000000000000000000000000000000000009777587297754f700ad91faa27af4fd800a7b9620e07a1f5500abad8e2792e174b00a5c3dd41b54bc3d00a98835325e38cd600a368df7dcca5c0600a723a2786c701d2009fa2b44647d3a2a00a313091e22934f80099923684760308b0097d4880c65a3b7d008d7965504827845⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116518,0xa99ead66f09ab7c00a3c438e03d9c07600a7ba97aa039bb4b00a1ce601880da44700a592e42c48d9f35009f6eed4fe3ccffb00a327315bb7bc0f1009b92b92e9c38d14009f07806dd7480820095190e6218e05130093a3b144f312825008904e09ebb12389⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117280,0x9b51c9b2ec232c1009b5e37e63ffeb1f009b66838a408686f00972c6e58340a8680097635b96bddf22b00978268b36837b56008d7dbe15b248f2d0091015e6fabad331009152801284b14dd00a5a9191a0157f64009fce528851e5c7300a3c1475b2fd1b8b009dd2a0c59c7204200a1917f1586a7a84009b6c01e1a29ce06009f1af81fb76a92f009795ec54c9bea960099c660e044fcdc2009185f51e5c0add4008f61ee77c071e29008569d7cfb9fd3b7⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117711,0x97502c72cc6d18b00975c8a79c0667d5000000000000000000093347e7c3192295009370d5cc329523d00000000000000000008986cf7c872d1aa008d1bd2a59c36ec800a1a2009ed610325009bc52c792941fd1009fb852bb0d4bfee0099c86af4d5eca6a009d8a67f7e18b00b0097650fff9f7ddca009b1ccbbc5b2c2a400939883b227626440095fcd43306a829f008da8b8533952b50008b000951728b28a007b32d98614c9a14⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117479,0x9353a519ba542a10000000000000000000000000000000000008f50e0585653eae000000000000000000000000000000000000859302428cf2f2c009d94ce4c3a6ef7e0097b6aee37a4fca4009babaf28ac857c80095bbc594d1c4021009981b2bcdf20fe700935d987a929c44700971a16ab70cf674008f8bac25534ce2c009300a6822ee797d00894ec044dbf6baa008105cba3ab6551a0071df92d072b3c6f⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117418,0x9989568dc5edfff0093aa564410da05200979f25ee643cb370091ae562adfcb5bd009573cffe3df12b7008f4e1c43092954600930847a992814ad008b58c15853faf76008daf8c31bd44dc60081d57a5e44b04e90075f7a409b075aff00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118762,0x8b082ba74b11ed3008b179e48f8b71fa008b205d6906d8325008566c9657e9b3830085dc3fe0c38901400870b0a11e64de030079220da5b141e46007d62b10e6c032ec007de59039b7019910095780af2b0f8471008f9597138ae52e60093860543f23f987008d9003e7e411b5900914fc45ba950d2f008b26531ad176a06008db6196370aed2b00871d4e61303967200890df1056ab0f03007f19778ac68cc880000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120899,0x85ca6db8fb630bb0085e3f1f8a42d94d00000000000000000008126350a674d67d008193171b8b0110f000000000000000000073b4f5fd81747a000796dbf366a9670c009155b1d9dadb8a4008b6db09e23db9e9008f5b77d35669345008960b2043262da8008d23b82b8a82c210085f4d7740290d83008976c6b39b326610081d62380a436b450083fa7f0ac6050f2007b223d6c853240f0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122514,0x8191ac6fe3737200000000000000000000000000000000000007d1b6f8f6442a920000000000000000000000000000000000006fc29496f3a799e008d2a6ed343c5cb400873d88168a0e6fb008b2b616a881eb7c00852dd02736cd2320087ef32e5b41efad0081a3f71a95466e800853bcdf83122d37007d79d97fd91a7c9007fc6410a4fc3b0c0075b53df70fd74b60000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,123734,0x87fb4463f3e61e300830caf60ae84fc40085f73a8f5f8901b007ff83fb997c8f920083993ae019ca3de007d559f122b0680c007ffa3f4f0cc387700790dfcf1bee2b6d007b5a25f6d1024a7006d0d544ba012b390000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 302909049431526262306692082216790884437009707313960304252564231

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N30
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
