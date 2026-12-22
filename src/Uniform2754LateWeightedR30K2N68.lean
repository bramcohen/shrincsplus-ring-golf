import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N68

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,68,30⟩
def factors := Factors.ofNum 4261 5115 4417

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d3414a05c20924700d3414a05c2092470000000000000000000d5414a05c20924700d5414a05c2092470000000000000000000d7414a05c20924700d7414a05c20924700cf919c87328b6d800cf414a05c20924700d1919c87328b6d800d1414a05c20924700d3919c87328b6d800d3414a05c20924700d5919c87328b6d800d5414a05c20924700d7919c87328b6d800d7414a05c20924700d9919c87328b6d800d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨45,65538,0xd5d573b1cd925a1000000000000000000000000000000000000d73202a51a6a6f1000000000000000000000000000000000000d765f9588ad1ece00d910f6c8317763100d509414172ae39900d96c5a36004f20c00d562350b93fbd2d00d9e5dd711dff34f00d5d5f567aac87d300db432cd30e592bb00d733a57cb00843200dba654c38b46f8100d7721959b6eb7d000dbc58fc0c05a9bf00d310b080e28c7f8000000000000000000000000000000000000d72044649f6a7b5000000000000000000000000000000000000d777916feda7ac6000000000000000000000000000000000000d7b622d7da160b000d573e4afc0f779800d545f3cdf7aca4a00d5f05c06430db5200d5b32871f13faed00d74aceb16d7099b00d72095620541c0d00d7b77d9748b3f2400d7799c7a854e34400d91d48e6592aabb00d7c5470f50d837300d91f09c7ce32eb200d324624f6582b66⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨135,65538,0xd79ef5f1ee6ca5d00d756507496d9bf900d7c3fab544c6bed00d771fa2917c0b0900d7d9c4f761c135300d778eefa4dc7d0300d7ce1081a80c1a600d756d8d90c66adc00d76ea3b3a25ff6500d5833a170ef98f000d39ad31c6cffdcd00cfc1a6805719a33⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨419,68833,0xd5f940dba9b3d7b00d5ffec25808fa1700d70226b8ec1275900d537c5d3e5635c600d550035ba48f6f700d55dd32f38e204700cf9f978504c575d00d1aca66b5cb53cc00d312426b9cacb6d00db8abc3da3c963b00d759c3fec639ca200db6e193f1255bf500d73bf921484446700db3c6e5dc51800d00d703a4b0575b7c100d9e78bd6c66344200d56696e4a602a3800d9205e55db53ad500d336f097cdc3cae00d3b01058172c76c00c9c82a55779ef8d00d5f5b6d462b7baf00d5fc621e399384b00d70061b5489467300d535115267054db00d54d4eda263160c00d55b1eadba83f5c00cf92be3b6c3c70300d1a639c69070ba000d30f0c19368a75700d912bfb0ee95c7a00d7578e093ba219100d7ff1a68d1d3e5b00d739eca4bb6635100d7baee0d9ba53ba00d701dfacb3dd6db00d75674e6457c5e100d563e26327a494d00d5954be01dfd74d00d333ba4567a189700d11894ab1af2e7600c9ab10459850bfe⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨636,75890,0xd500950b435ccb800d50423a4f8c37a70000000000000000000d313d830b2f21e700d3286d52fcb6de40000000000000000000cd323c0d542dea600cf20e53a647b64a00db070f0d321958e00d5bd4173148353100d9b845e095f73a500d56d440f3415d5200d9520f1f6d8848900d506972db49496c00d7c77d9a9b9c2f600d335eea3ba21bbb00d5c24c9551f5c6a00cf8ceb9357941fd00cf316dba4300d8e00c7143899cc4e5bf0000000000000000000d3f8ec1c73b18c000d3fffed608970050000000000000000000d30df2af3d6b99900d3226c0f282b6ae0000000000000000000cd195846ddd202000cf13760d260597900d770a1258c65ba200d5b7397e6523bb800d735a0b70d5d61b00d56813c7299c2cc00d5dcd148bd1b4e000d5026f62312f75700d54290921dbe71200d32fdbc272d121800d33faacfc0bda5000cf7ee1623f229eb00cba23d684b5379800c5b86c3164963a3⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨495,81030,0xd1b4f1d4d51d924000000000000000000000000000000000000cfab35d15fd3772000000000000000000000000000000000000cb042aefac0641100d90d71a81d63e0400d3bd37e83bb74de00d7a4e3bd9c8907800d353680df7da19700d72918181468bcd00d1ba666b8c71e9600d5685546abeddb800cfc8054390803cc00d3311b3595abab100cbba3a1cb0bd95500cb788a4dc09efc800c31c25898b93ddd000000000000000000000000000000000000d1a7f8e78e97e83000000000000000000000000000000000000cf99ba0ab263ac7000000000000000000000000000000000000c9c8692c5cc289800d57b451808abe9000d3b2ea4ce450a9c00d52985c9d3b85aa00d34adc405a56d2900d3a5678c20c9f3d00d1ad5aca93ae94800d300e9be4f1a42700cfb628c3ba9ead600cfb5307b3d02eee00cb96cd69f6fc06c00c9046c5576cf94000c1bf0062ebacfd3⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨412,85233,0xd34696f9b86435000d16912bf567173e00d1e5fe022353b8d00d10291deb4bb21200d1416feffc9601b00cf337559529cc6f00cf66238576f225b00cd1267a7e9b81d700cd08835bb33211500c76f2004ea8c21e00c530d00e05abfa500bd89b117f7cb0cb⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨281,89000,0xcb733d3a4d0ff2800cb7e1e70fa19aca00cb8543b09f478ef00c7f10387eb8243300c91f4f38770020900c9356b2af256a2086c13581c0362e2d600c360bca7e20842d00c3d262130f367b300d34adf2b501d73700cf0766fc80fb34900d1d10fe90348a7200cd65a29f435af3700d11d62d19a8f0b900cb8a21f1dbc98da00cf1e10cccd7f03c00c94372c46d5565300cb63c82b6acf8af00c50bf7be9114f7600c35835f5472b35900bb2892c4a3c207300cb74282c35610a500cb7f0962e26ac4700cb862ea28798a6c00c7f2c073baace5400c9202dae5e9571900c93649a0d9ebf3186c13afe3d0c0599d00c3628eb192ed09c00c3d4341cc01b42200d1a62453739318600cf07f501a08682700d12a71bf570858f00cd6665e0ee12cc800cf701e55d1b1d4500cb8b0ce3c41aa5800cd749c6289413e200c944513a54eab6300c9d953b3e94296f00c50ce0c369875ae00c1c5bab10262bdb00bb2b7339c06eb56⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨390,91727,0xc7d03ce6d67f06b00c7dcf9288a69fa20000000000000000000c542ef223eb50fb00c570bdc2f80c15e0000000000000000000bf0d919ac790a6b00bff3585a160029800cfb70d9e408929600cb5947e10ecb0da00cf2b8d204015d1c00c9c6b544bfba1ed00cd653a36a9a50c900c7e5d4fe8f1ac1400cb62f823758bc5200c58f3b1b2c1ef0d00c7dbd2af5de13e200c15b0821550ab3900bfefc28d98d6f0700b799d9ea8f2667a0000000000000000000c7d2288199cdc8400c7deea322c5b0ac0000000000000000000c544300e22ca4bf00c57210848fa05a60000000000000000000bf0a40da8995a7a00bff3f4d41bffe4a00cf18adfe16fa1ff00cb5abad560eb5b300cd814efcbc618e700c9c895f2cd5bfab00cbcd78c12cdd44300c7e7c9bbc8224e800c9cdffecdbb03d700c590992dfea3edc00c739436d038891200c15b824b70a954700bf493edf20c279200b778713d7d005e9⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨471,92847,0xc526a6185ddd375000000000000000000000000000000000000c1bad6820c0dc09000000000000000000000000000000000000bbd5a3f4a43cd2400cd1506a778e826100c7b18fce8cf476800cb762c7634fee8000c71adbdcc0d088000c9bb65404c7704200c52cd5d8760ecde00c7b9bfe1e01b01a00c1ec276073baea900c52c6643d1ba98a00bd85da9be1f0fca00bd3c0296cf5feac00b3db006809d033e000000000000000000000000000000000000c52e6534ef6e118000000000000000000000000000000000000c1c83e379e44479000000000000000000000000000000000000bbeaf796f66201000cf377c335dda46900c7bc5005b32b2e900cda4b78e09267d500c721d4a7e6cf1b800cbf28ca083f9f2400c53499e8aad177200c9f0b2d820d35de00c1f9ac3780ea4be00c751c41c515926800bd926b83c93aa2800bf63518941bb81100b3cc815d697d774⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨952,93241,0xcb82d003471424500c5195703360c39600cb0407bc09fcb1b00c36dd55dfa3374400c93201fdceb6ed700c183219af4a98d300c72c15ca4a4c0c100bf342338064d2f100c3860621f859b3800b9b59617b795f2200bb96b9e848d52fc00b122ec2eec2c693⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨598,98683,0xbdf753b378e2ff600bf035fe31085bd400bf087060ad2508700bb3fb990432d9ff00bb6ee0ed10c868500bb89bf0611db8e000b3d17031c71f58000b5d4b35af7f94f700b730cebfa9263db00c73f60baa98cae400c1b821bdb68fd1600c5954dff25bf25e00c10d73a3015d78200c3c108b79d4da7b00bf0be3ab0585bbf00c19ca72d43587b900bb9acb9e2bc772f00bdf357d8d5daeda00b75bed961406d3600b7161d5510abddf00adb8fc4799dbfd5⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨328,99790,0xbb413d3b969ee8900bb4a00260a0538e0000000000000000000b7b183820efe67600b7ea99eeca513900000000000000000000b17810f4eba1b9000b34ec1fa65cefd100c39ad2aca3ef1dd00bf15b9aaebefd1900c30249d548ac71500bd5186e59a67ede00c11d98d2bf2754d00bb50194ac24e16f00bf0b5459d8cb02900b908470f7b6df4700bb5d1cd9631792200b3ca6e21685fe6100b37c2f176fc009f00ab118f037e13aad⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨384,99954,0xb7a6678d2ec0e4f000000000000000000000000000000000000b532541fb071f29000000000000000000000000000000000000af44230f51e073100c1076d4918cebce00bb611c127dabb7400bf4b4b6c95dccdc00b9ade016b65f01e00bd6ffbf26f9260800b7aef22be3ae8a800bb5b494a71d25da00b551d945f18f0bf00b7c761a6290715400b106907d977dd9300afdef8fbca0a14400a73a8750399a955⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨461,100228,0xbd56bd97b1c1e7b00b7c6ad5860cf7cd00bbad7a56c130cbc00b71398715cdd9d800b9d9aafa3b4219200b51158e604d159a00b7b6538ca6f25ef00b19a0aedcc5750f00b50ffcb8363fbe900ad0eb1223847d6e00ad173e87705fabf00a344e0afc3caa69⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨329,101387,0xb13cc01f6b6ab5000b1466c544dfcf2900b14cc6a1876eb0600ad85c6131758c4a00adbfc19dc32b78c00ade0cb4388a838486a708044223d3c3000a90f56cb5a63c9d00a963223678a3fd000b9bf1bd1192df7300b523e96065714e900b9142905f592b0300b35c0ac77d2341300b729f531ede1a1a00b1511a9e9101f2000b50a583955b9bf300adf5c22f0438abe00b13729294cb8fc800a9966aa8cdbc30100a94ae7901fb6cd9009fe336ef40bb834⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨300,102330,0xad9228f46383d4e00ad9d2cc1ae3ebe40000000000000000000ab06b9d56e9c78400ab29b0804246e350000000000000000000a3bb7b2bef6daa300a5870a2bdb55a9b00b71c0d25009db9e00b16e924c087d7a400b55c40d195826d200afb24439b6bd55000b37716763142b1a00ada4d756b2a7d5a00b15544ef4c8602500ab40f0455867f8000adaf0367c01d1ea00a70c5dd532a9e5d00a5cb75120676885009d3dfa9ac019475⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨360,102470,0xab07250257dc609000000000000000000000000000000000000a772b8549a35b4b000000000000000000000000000000000000a182420499fa3ae00b36a138bda67aea00adcf9fcde4a550900b1bc133e41254ea00ad131fc8890d01b00afe0909228696c500ab0c801681e622400adb954f91b45f1500a7993013b85a19800ab192e278673a9300a3358981691657800a325e8393f6fb1a0099737d19219fded⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨432,102692,0xafd47043ff550b800ab290d954648d6200af1e6f78a60179400a95f61dfc08e2cc00ad342de9f0f296a00a753e0006e84f7400ab1630e2b3adcd000a3f15bd8ef48e1200a7515e9ee9b8808009f44dea59c0b4b9009f5b26b93b78814009588e8640e75708⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨303,103754,0xa38ac9425e35cf600a396d02122ab50000a39eb63e498e970009fdda1c30264acf00a111fb12903fd6c00a126046603a11f2869945c02e13c9f76009b49a376589d728009bae344968d1a3b00ad30725d397ef2900a77c85355798e9400ab6f951fc0e251100a5bb70b506cc40000a983c372f41fbfb00a3a417e55cf4d0500a753664c8fe657800a132bb48ea9dc1f00a386701048277db009bebc05566552f9009ba4fb9c8033b7900932842fdc04d25d⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨279,104553,0x9ff836e900df7d500a102f74bb0146e500000000000000000009d44d3b0388004c009d6f6e3323ffce3000000000000000000097148a48a01497b0097e03fe34bf650500a982baa100448c800a3de52b8577cfe700a7d03e47374c91600a3157a1814ba79b00a5ea050fb7a225000a107bd51ce8933200a3b5b6234c79ec8009d8bc0ff943f70500a110894fda64918009947ed7b9c9c044009926a75adc7c48e008f8a1fa8907b41e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨338,104553,0x9d4c55076983a8c00000000000000000000000000000000000099ce18e55d86a1700000000000000000000000000000000000093e49b89ce3ab1e00a5ee78b0c1457fb00a12fbbd541679e100a52952492b3004b009f619214a676ef500a33bd313369040f009d530755dbdd31c00a11d30e6466c81f0099fd359d42b8148009d66be3c8ae9b1f00957f4a09d70225e00957c4dc663e8497008bd1f9a1f137071⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104674,0xa34179f0ab3fa9c009d878b5536a610200a181e16333c71dc009bc6c0e0f24aded009f97fcb69907bb20099b0b92f8c8de8d009d6a9d510590ab8009738afba4403f530099b31baf2ae0579009199ab36dd3b2be0091c5a8811500b140087ce1c8b611e37e⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105343,0x97000b2bc2276b20097075f9544a844e00970c43ce63f79ce0093392009b0adb27009363c59b7cd115000937be188f82011b008ba421bf192c1be008dbe19c036f4342008f1a2dd5ae34c4b009f9e445a86df9a70099f74635ea40a0d009decea61a44981000992114dac220084009d00df3d764d74100970f81114dbab2e0099bd8572369739300938b084a9f82b9f00970091627021ba8008f3fae61ac6e6ab008f034eb5fc0c81900855dbf04f36656d⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105577,0x934a9d85b9f3e780093532decf77055100000000000000000008fb01f27974a5c0008fe510189a1e35f0000000000000000000896e896ddca0918008b490b21f629bc3009d045eeedf5268900973c04e4770ffe9009b35ca8ccef31da00956b9e117a6d2d9009945277f72d34630093590bdab67803c009721af43ee0f076009103d96eae0c9d800936acf63a5804de008bb6279c432307f008b70e7e482eeb390081dc705de10edd9⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104999,0x8fa5fa6dfab00d10000000000000000000000000000000000008d240310858d05300000000000000000000000000000000000087078ee80427f2e0099400838fee8e36009384ae01ee1d93400977ebb53080a65c0091c2171ae31666d009594e0c6d378622008fae51486f4e60000936c20a8ed6c2f8008d41ac8ec286208008fc60e345e1f0e60087d229fed749e8300874aa99d4a0e25a007b093eae37ddb02⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104936,0x957d9ec9ac82d89008fcf0d33cbc9e380093c786638b2371f008f0b3713b96621c0091dd4f3ecc73682008bf5c538c674547008fa09660095830a00895d15e11daa561008bd550221ffddf800834bc2ffe90ac56007f85e90c657b4e60073813c3d5add254⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106303,0x87ed1afd4148c5c008902270c3004f28008908b86b0ab0dbe0083e22602bf7a3e900852c8b17aed9a4e008549d23230bc4f60079b55b38529bc23007dfc25d572c6999007f5a8e4b606e3370091bc813f22afffe008d0c3608ca1c477009104355c7ba772e008b2e17426b92012008f063d88873f3a100890d3211e4d57a0008ba908cef49533100855c513dcc3a38d00879454d3be1ae67007f913b069c7a27d0077758915b7351b700000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108356,0x8503af58d8ee98f00850e85dbff201ba00000000000000000007fff3bcfe180ab100813bb620d3807c7000000000000000000075496f71ae1f5ab007b05fe395061dde008de82fb8912960d00892437764910ba8008d17e765313d9dd008741b18d5e0d839008b1342fdab48e2b008515b94065a284c0087b82002b2dfcae008160cbcb66f1aa10083bcbda83d159f6007b9e4caf2b71a450000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109708,0x8111cd0d5ec38280000000000000000000000000000000000007d214029af241140000000000000000000000000000000000007153b4133f1b16c008b0123c1d7927ab00853239b7c327f020089233e9a0ce625000834cd10fadf1eba00871ab258fa83bcf00811ab9c5f364e020083bf3b8f7eb9ea0007d5a48ec332e6f1007fc0cf07804e08b00773934e9b3288c40000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,110826,0x87076fd5fb8b1c00081385f8ed81b5a2008526b35bed06592007f4e8d3eca25b89008317f6c9f1a4af4007d1325e0d024641007fa6aaf795388e600792a6c7f3fe33f9007b708e97283a1ce006d961b8e2f0ead20000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 335247875776955974808844533279428580896493034994319848590981494

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N68
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
