import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N31

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,31,27⟩
def factors := Factors.ofNum 5390 10206 6088

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d540890f810477600d540890f810477600d540890f810477600d740890f810477600d740890f810477600d740890f810477600d940890f810477600d940890f810477600d940890f810477600d190ab53614595300d140890f810477600d390ab53614595300d340890f810477600d590ab53614595300d540890f810477600d790ab53614595300d740890f810477600d990ab53614595300d940890f810477600db90ab53614595300d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨613,65538,0xd5bf5c0f0ab841800d5c01a727f245b10000000000000000000d720922754f2d7c00d723263359e990e0000000000000000000d73bb626a9e65f900d74f85fc26aca2900d904baa71e5a22800d3fae1aac22223800d95c017258008f600d552685d6f6aa8800d9cfcb07b6a322e00d5c09c285c5a7e400db33d71907ebb4200d724c90aef8764f00db8f475e15c47dc00d75ba5fd52c632b00db9c15e5c10790200cfb63681bf2a81c0000000000000000000d91495dfcf9184800d9150c78d37f3b10000000000000000000d964a2a737ad8f100d967d8f8f11cb050000000000000000000d9855b18eb6880400d99e09d6f48bc1700d76263b4090462600d73991eb443aefe00d7d8fa4e0c438f700d7a296805861ce200d93b0840ba64d9200d9155d4595238c500d9a19e2653a23f600d969e2c9671301c00db0cf33dff56e4c00d9ad24f66a6cda700db022dfac30dbc600d1ca5c12257857f⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨771,65538,0xd714be8938de523000000000000000000000000000000000000d5e19f141977fff000000000000000000000000000000000000d38a6531555860d00db17a2d5b71614700d700e346735c0b500db2e94ef1a8a66800d713fc7b6a0dc3c00db396a68d402a0f00d715a9875410f8200db2a16b805b55c600d5e9e32138e341000d9ba17029623ce200d3dc43531afc9fc00d3d06a0f43cc13200cb83dfe7f03845b000000000000000000000000000000000000d9562bf531ec1d4000000000000000000000000000000000000d9297cc4945914d000000000000000000000000000000000000d5e3a289ecd936e00d980bc310f18af100d93dd693897c91300d9a0ec18f57dd8600d955619b48588c300d9b09b90b0ef02000d95750b925ee86c00d99c9eccaf9636600d92ea2e8a1036c800d931afcad318f5400d724d09c100243900d32fcf7583e8e6b00cdd095ec4b6ee8f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨528,69765,0xd97f67b79fed48200d92a6deda4407e300d95ec9e89da33eb00d90b70abc99891700d927efee52795cd00d7a807803197b7000d7b420768faaa5d00d70f1d0dfab38d800d5ca0d4750dd42a00d353aa9b8fc4a6f00cf15dc2b952e4fa00c925cf32bd75123⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨401,77844,0xd55fd97e16164f500d5675a18ed3aef300d56c477ee616bf100d3393efb88056e100d35f9549e06e59400d3756d58a4e4a773ccb4331df040bd6800cf0f7bc0de3775500cf78a12afd7693200db9bcc5d7b4240100d759601db053df000db4d8ed988cfdbd00d710f127428f9b400d9e691b7afa104700d56fa2e0c01d6d400d92cfd98aa94ad100d38349dd94bf13200d5fab75e2b5a3ee00cfb8fad982b98f200cd7bfd0b6291bf700c51db33128aeba700d560c93877adbf800d56849d34ed25f600d56d373947ae2f500d33a658d774696600d360bbdbcfaf81a00d37693ea9425cfc3ccb4fb195037f67800cf115b6ad5737af00cf7a80d4f4b298b00db205ef0aaf2a3800d75a266867e472700d9d548cb2ef3a0d00d711938f8571ff600d9579f62800b69800d570929b21b4dd700d7abe7fbd50b06b00d384706f84003b800d56b8cdb909720800cfbada8379f594c00cd04ee0efd782d700c520f618c53c13e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨632,83570,0xd304c94d6f292fb00d30a491e579b7e40000000000000000000cfb19a2af61b91200cfe449ff3d260560000000000000000000c7dfe0adf85707100cb440bd0a82c7ef00d9704b0da4fa4e700d52caec4813da6400d915483185ca9c600d3b83a2891e6c6200d7749e8fb0a8b2100d30e1856322e1a100d5a891533cbf40400d102edd62fa93b000d34b8c26556d76b00cbeddb6eacb381000c9a1c2e268f36f800c13bf450d8912f50000000000000000000d3063c80fb1eb7200d30bbf177b506c70000000000000000000cfb4a34815480d600cfe76aba02e0deb0000000000000000000c7ef5a1cbe5dce000cb47b6245e0d73000d9032ef333faee600d52e1f25ec869ed00d78838d1ca44fa400d3ba6d0df07f00800d70880078f9442300d30f9032c6bb28f00d52f2d41964418000d10485b1bfb8b2500d1dcfb9e63273a800cbf1e02e26036b000c92cf57d9d9e57600c13db23b57cca18⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨673,87226,0xcf63508d4648882000000000000000000000000000000000000cd1edbcff199a7d000000000000000000000000000000000000c581a7f5595207900d717e0a10ab8a3700d1c15f6bc46982a00d59300b85feacbd00d139bea78340d1200d500b452b8b454200cf699b9cd5f613e00d31221a1cfb9d0c00cd3c155314718fc00cf822d0efd2b45700c7bdb2c8c31bd3900c5cd997a0a113bf00bd1ae3401cfe942000000000000000000000000000000000000cf665f9fae8a1f2000000000000000000000000000000000000cd21c9c7788abf9000000000000000000000000000000000000c58cfd385bbacba00d58b1c34211d0aa00d1c4c82ee17517000d51dfd3be72413500d13c39b2031723100d36db7ce63cfdeb00cf6cb1a2450ac5900d18916aa31e00a700cd3f1f893c90b0000cf175692eba0b9f00c7c3dd66a35b5b000c55066a5955d49600bd1e301956830bd⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨737,90103,0xd30e85bf78b11ca00cf32368a18a175c00d179d74c2c74dea00cd9ad20537d071500cfcba3d2b8dbc3e00cbbc5f7dd7c675400cdca2340935b8b800c957adc39b158c700cb1843c0901b51100c331236085a2b6300c13b4cb2747ce1900b789961c5d1cde0⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨617,93117,0xc7c5d96eed352b100c7d592eeea45f9f00c7dfe6c438f228e00c3fa137c30933d100c52da2e9278327200c54953b7faa20503cbb774805daeb2ad00bf05abb835514ed00bf6420e33e7216100cfe1e007c93482700cb78bc513bf2fd200cf41d5b40982a2800c9e34451db1dac600cd6ff9084f3f28800c7e6effe0bcf85c00cb4cde4d015cbb800c55ae605a01421e00c74e5e31d7df82900bf9deff6bbda27000bd68115a462c31400b3fa45d47f9ed4b00c7c9b7e53f4f80a00c7d971653c604f800c7e3c53a8b0c7e700c5005a1c0a0ecf200c530f347194857c00c54ca415ec6735a3cbb9603a5747694f00bf0abe5fdf256a000bf69338ae84631300cfdeda4bdb0e8d300cb7b4b22f7c909500cf41fe971cdbda600c9e6aa323859bd500cd725038972767f00c7eace745de9db500cb531beda33199b00c55e366391d952800c7603737aed506400bfa3029e65ae42300bd758c76f0a08fe00b503c3a44d15cfa⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨571,95691,0xc3e526ec1e90a5f00c3f5a5629253ef70000000000000000000c1140e7d70467f500c148c2f2643fe050000000000000000000b91bd3dc420673a00bb452da194536f500cd1199e347cc75900c7a6fb3c4d7c00a00cb6371d6516010200c7076bed96b52f900c98aac9aeca30af00c50092c4c068ccf00c76130e2a25594500c16bfcba2f7a50600c38741a3212db7800bbe11476ebc2b1c00b9bcd70bbd5da6b00b128b9a857e5c300000000000000000000c3f760e0c1fe41600c503fb1f5d1ba150000000000000000000c1234c1d5269d0600c1584495db05e3b000000000000000003cb96e3cc324c914a00bb61f941caaac8900cfddaa9a3c2984900c7b3cf68b0325cf00cf3646c70d58d3300c70fc1c668a056800cd58855bdcc0f3200c509c300379286e00cb344f2455a4a4700c17ba9866a03da600c7558993de5e60500bbfed4e6019b2b600bd844fd8077558200b155c5590c30081⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1275,96938,0xc10815f948aaf96000000000000000000000000000000000000bd4a24a749c6ea5000000000000000000000000000000000000b5baa9cf89f96bf00c927f9a6602c0c500c3c713f4818808900c77c20704835ed400c3185abf93f534500c5a2b16751b533000c10f2f03e2882e800c3781165b14533500bd7e06c8b30d4cc00bfaf1a8ab599e9500b7c6db503ee9e5f00b5d93c6a24e577000ad1a1fd41e642af000000000000000000000000000000000000c11b1f34dc80275000000000000000000000000000000000000bd6be46c42e629b000000000000000000000000000000000000b72fe83af6dbf2c00cd025d34f3c373700c3e145ebd6939d400cb4bd2710388d2f00c3299113b36aa0000c96d7ccc289b24600c122618d8d6a16f00c748476fbd1660000bda0bddf5c93a6a00c3785233453632600b9099963a17aeab00b99d1974c7e52e200ad8bbf3a4eb731b⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1458,97443,0xc91272b986ea05c00c10741456ac8ee700c75e97e7d2a4d8800bf44e214baf798900c57f3a8b8ce69d000bd3bda997cd5a4e00c3525186b81cb0900b9b675ced17bb1100bf6fb632957029f00b3e14c62c2187c200b5864201b51284e00a96782ccb7ce7a1⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨855,119508,0xbb394d7d8145b9400bb4609783add76300bb4e6687e72e33f00b71df19f945ff1700b753a023c95329a00b77236702bca96d3cada777663af849a00b10e8ce43261ad600b1709447c5dc8b500c580d00148af3ff00bfbbcba20a2b46c00c390de82ff2696f00bdb9d39df889f2f00c161cb83c3c59ca00bb541938b708fb100bdf70130245fa2900b7859f43c5c7a2400b9b1803c642517b00b1ac92de057678600afbab024a167efa00a5aae9865dd5aa0⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨285,116493,0xb740b6aeef66fcf00b74cd113334372c0000000000000000000b33b248c8dcb48600b375e07313a4fa50000000000000000000ab17f2399016b9500ad44e03184d48de00c16ca971cd9532100bba0c3100c161ff00bf85b19ea60260a00b9aa78c70091cf300bd63c8da153b8b200b7554695a53346c00bb0ae437e198e5a00b39d1d56259de8300b7026e03f7a20b400ade67b08bcc943700abcf6089b95f4dd00a1cf322c9951df0⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨314,114594,0xb359fd5bf4edb30000000000000000000000000000000000000af784e79dd0b6ed000000000000000000000000000000000000a7a12d0cc125a0500bd6a3e61c64d1ba00b79e206648cfe4f00bb8a2eb66af0a2e00b5b085a475aed4400b970cb5aeed8af600b363d9b11319c4700b71c90df840da7a00afb281c2c9510ad00b31be2c6fa830aa00a9bb9874828cb8000a7f223c1f0a5937009da4f234ad627a6⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨345,113722,0xb977afbadfb5a9400b3abaf8723dc2b500b79b8a6dd2874ea00b1c189d36fe3e3500b5825943bc6e27b00af71794d103dd5700b325db16e959f2a00aba93e8c7ba359f00af11ac024e794f800a535a423d989e3200a3cdc7f2812c3f300992b9f9e404e91b⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨306,114482,0xab560c6ff36900400ab631f7030e9fa700ab6bb5a719597ab00a732f9d080aba9100a76f1ba7c704b0400a7915edb1d9aa3a3c9d6d153fccc7c5600a10450bf259c56000a1642ac2beddce500b58b68cbeabdd2200afbd30c00a71d8200b3ac8481a6cbd7800adcd54bc0ed7dc900b1894cac24d5cfe00ab718f4812c13b500af1d4da054fa00b00a7a71cbec97cdcc00a9d41d9d2ab0e2c00a19ed43ac3a854b009f8bc7e230408f80095891d40fee917d⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨255,115537,0xa75ebcdd8bb892800a76ba2a142bf2370000000000000000000a3482f8775b6afd00a388e8a3ece77ae00000000000000000009b0c42093c074f8009d3d3e79a50f6a700b1977b86828377c00abc5a9204b361a100afb607c3ca3e97d00a9d29b97ad7c02600ad9094faa0d01d900a774a42746715be00ab27c3f0cdc56f400a3b42ef770c45e400a70f10d33e4fa2a009dda7685a1826b0009bd4a766d7a9dbd0091c3b96369df4e0⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨282,115815,0xa374f91fde225da0000000000000000000000000000000000009f822ed109076ad000000000000000000000000000000000000979a9ed2964d9cc00ada2f3a3a5b668d00a7cf1d6e0a6539200abc21abc34ea49d00a5dcd2eeb9f4b5400a99d9a672a5525500a37f9f571ab7eaa00a735e4cc7efe7fb009fc158bb8ef778900a327380218f30250099b532fcebd93d300990125adfb8b5e8008da1824e3d3b2ef⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115959,0xa9b335229ce89dd00a3dd98c35908aba00a7d2daeaf26bfb000a1eaef76ab661d900a5ab82309c6c5fa009f88443303be79000a33b6945d6637ff009bb278409b5fd67009f1c050249f1904009533e18c01631e60093cda19d471ade0008922f01085b05bd⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116747,0x9b6b1411fd48df9009b785e074eb6998009b813c53106bb75009745b7fbae36067009780f9aa10b110c0097a27966091ff8c008da4bc644b44a1300911a9298a808851009173728cbd702d500a5c0cb3998cd026009feb1cb7ebbdfb200a3dc981b5995c7e009df2328d374f7d500a1ac4c9f6426a6a009b871bc918f42a4009f2fdeba855f25b0097b786d4a2f2bb60099ec86f1f5011c90091abd0df261346a008f87c04be594e46008593e3efbb30463⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117202,0x97740553367caf5009781493ba30a27a0000000000000000000935fcc412041bef0093a10499a08666500000000000000000008b2bd4254d51e5d008d61fb2896fd18400a1c20603711688d009beba2918459de6009fdcfeeb8a4f9e70099f286a8a8c043a009daed8d9b5e3a5600978a6cda12558a9009b3acc0552977490093cbe6ede0b3f030097207abd73fb30f008dfc711794ac928008be17a03f91ca350081e30c1647cc737⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116700,0x93850114b2770500000000000000000000000000000000000008f934e99bdf2c9a0000000000000000000000000000000000008779409ae3186dd009dbf54b85f1ec030097e8d60c1a2fb7a009bdc8c20e46189e0095f3212fda007b20099b30eba4092b9d00938fd8c876ead7e00974461986d234bc008fd3bcb8a6f3ba9009334c30079d7e810089c4eff564f037f008753bd8a191de6d0077a3d41010ccf64⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116306,0x99ba77fc64beb030093e39f1afce64750097d85e2f40e4b0b0091eeaab389b842b0095ae903e59008db008f8952d89b005f800933b6930695fac6008bad0125c713a09008f14a98e176d9a00083c30ef77fa8993007d5ad208cd1ad5c006f490b3af23cb90⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117211,0x8b4673641e1e154008b58a2e3605da1a008b62eed88334d690085ed52feac9cc2000873fbef5e05c12b008763b9fadaefcc3007b19b754a551fb6007f55894cbc65b09007fd34600bd15e900095b1ee2d1d3cf24008fd8b22271811010093c9410a1901ccb008ddafe1f2d683f8009193d3811d57e96008b69f2ef0af830d008f1417dde761e6400877a750ee95b2340089891876f6dc4a400810ecde0fe69972007358b8d54848be200000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118786,0x872c8cf9298774500873bf941603a748000000000000000000081c1d48d6fcc03d0083269eb480af44f000000000000000000075a866acbe25cfd007b602e7cb829548009198f9446113c24008bbaf1aed256c59008fa8d2575240cfe0089b61a3a8c3fefb008d711753eae76f700874631aff809b090089f785cb8e10dc60083519305838314400858b3e4320734c8007d174eadda8cbfa0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119775,0x8319b3fa276f8310000000000000000000000000000000000007dd2e409f61257200000000000000000000000000000000000071b5a10e894a81a008d7730beccfa6f5008794e3f4199d78f008b82af61a61209600858d5327f8b3f7f00894db35ddc039830083252d23ce2b38f0085c80e54d088ef8007f27d1b059fcff0008176ac8fe9a8f030077a50666d0921960000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120471,0x8952d126aee7ef600836cb66da0dc1e600875ac9eb7e80a8b008162fa44af342d7008527a56d4457b64007f0096e348afcab008188668c04628600079ce6b264c56410007d2810955e116ee006f059679440bccd0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 107226004179320390165361508843118615043337852651266931520114838

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N31
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
