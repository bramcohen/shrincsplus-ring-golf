import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N33

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,33,31⟩
def factors := Factors.ofNum 5314 9934 5998

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d537fe28a024ce100d537fe28a024ce100d537fe28a024ce100d737fe28a024ce100d737fe28a024ce100d737fe28a024ce100d937fe28a024ce100d937fe28a024ce100d937fe28a024ce100d185fdb2c82e01900d137fe28a024ce100d385fdb2c82e01900d337fe28a024ce100d585fdb2c82e01900d537fe28a024ce100d785fdb2c82e01900d737fe28a024ce100d985fdb2c82e01900d937fe28a024ce100db85fdb2c82e01900d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨550,65538,0xd5c08f52d0d9ca600d5c14db64545e400000000000000000000d72164506a5c4a300d723f85c6f530350000000000000000000d73ce588fbba2bf00d750b55e78806f100d9056c673a1de3700d3fc38bb825245c00d95cee62a39a20000d5534d367abf4c200d9d108efa6af8ab00d5c1cf6c227c07200db34b02143ec43400d7259b3404f0d7600db907f154fcbbde00d75cd55fa499ff300db9e13901c5d62c00cfd5924be5a7b680000000000000000000d90dcc00bdebf4a00d90e3f709b2adfc0000000000000000000d95beecd56ff61500d95f0f34aa445170000000000000000000d97c288d642e6da00d9942ee4d6ad19a00d759dd01f5f79b600d731dcc7e6a4d8800d7cd98c9f332cfd00d7984c716922d6700d933752c893546b00d90e8e1617e30af00d9979bff5a38ffe00d9610b1cf7c2e5500db06967885cda5100d9a2e2f4429759500d9f93b3fbe4560a00d1deaba7eca8612⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨699,65538,0xd716a5e5c3b2147000000000000000000000000000000000000d5e5cb5601516b5000000000000000000000000000000000000d392c8a2ffe4ca100db194419ee62a8200d70264f165d5d5200db306d6ee704c1f00d715b10048ff81800db3b7eb062f2aff00d717917ec7a552d00db2c6a4f0ba84b600d5ee14bba5c3f7500d9bf342782c957100d3e4dff591b4bdc00d3f5db57bb4750900cbaf3986ebf5869000000000000000000000000000000000000d94f2b3b0eace4c000000000000000000000000000000000000d923e7fe16feaf5000000000000000000000000000000000000d5e05976639743b00d978a8f69099c6100d93705a362a9dac00d99847323c3252400d94e2a3f33e8c7700d9a7db9f44f958400d95048ed6c672cb00d994bbc5e19c97400d928ee3eafcc03200d92cf28242f30ff00d721f2cf4a246ff00d33fa974b43ddf600cdf637f612cf63e⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨512,69716,0xd978e029f9e6cc300d92558aca6a447600d95925ead7d395500d9072fbc5c3a5d100d923a8eef57542400d7a231d4e34807a00d7af28d10ad455000d70ca8d3c0dd3d800d5c8563c2180ecb00d35676b60cb238b00cf2bf5cff085c1b00c9412bcdac4ea7f⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨376,77733,0xd55e4d3ba75b51100d565b3690bc75fd00d56a8f73aa5093a00d33ab28ecc4c01100d360b00750ca92f00d3765578198cd9240cb5530f9f7ffd0c00cf1517f62fb764c00cf7f1b0d152e7f400db9748134ee991600d755c2284938f8600db4a7db1ee249db00d70ea36a8a7e74200d9e374550530d8900d56ddf024a5a19000d92c7b6c7b519c700d38411de5d8016800d5feed1d0912dfb00cfbffc66535137600cd9acf72b3f46ab00c5320d84bd2b5f200d55f26aab62e78000d5668cd81a9a86e00d56b68e2b923ba900d33bbe90b110b3200d361bc09358f45000d3776179fe518b340cb60adbaaf2b98700cf16d0d47f1553600cf80d3eb648c6de00db1594313364a6600d75676008bfb19100d9c4830472c168300d70f369fccd035100d94c41a85c06eec00d56eb871592d3ff00d79fa9da89e331b00d3851de04244c8800d5648bdaf607b6300cfc1b544a2af25f00cd124f4c2c5c15500c53549fe92fc385⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨606,83409,0xd3061adfbc7db4300d30b91113fa20650000000000000000000cfb7c0cfbb7dcc600cfea532b945d89c0000000000000000000c7fe6dde0a4073a00cb4e02e0a82198b00d96f31043659a7e00d52bffc093dcfb200d91516edd91e56700d3b85eaf4f7e0ef00d7759da1a8c9a6700d30f598227d860000d5abcfb55c3558f00d105e771ea8bac100d350e895371c22d00cbf9db57f47355800c9bfe4e75717bea00c1548080ee318fe0000000000000000000d3076b0ef48f7c300d30ce3c411d3b940000000000000000000cfba79ff1b8577200cfed21d7715714e0000000000000000000c905b9bd962521a00cb512efdcb2641a00d7f6f937b008a3500d52d4f0677020e700d77d6eed814743b00d3ba5e2b8b48ed800d7021475e30ef7600d310adeb755f14900d52941e14d730f700d10755990dd4d8900d1d785a522d1de600cbfd5a90a62113f00c93a933a4bf102200c155537d826b62f⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨645,87044,0xcf6833a8e98033c000000000000000000000000000000000000cd253ab30ef32f5000000000000000000000000000000000000c59c442a8dc4b5a00d719728cd709f5900d1c441af27445e000d5963e74e77f78900d13c9cf48ed9d3300d503a6e4f5128ba00cf6e803769bd16c00d3169c13f5b31a800cd4291afad6d68d00cf8bbc6a654465800c7cf11aae297a1400c5f35414c74894f00bd3672111f8d5c0000000000000000000000000000000000000cf6af2aaf4a37fb000000000000000000000000000000000000cd27cf402a103e5000000000000000000000000000000000000c5a578c4e5eadab00d582adff5bb8d8300d1c75b15441419900d5188d45620da3900d13edbcb683d54000d367fa10369319f00cf714585098022e00d184bf7782b9fd600cd453faf3c3a0c300cf167b7c152177d00c7d4310d69f278000c5625772cf6c80600bd3727f214349c2⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨706,89915,0xd30b00ad137a02900cf3672d80e9be1a00d175d1b1e22f3cf00cda1976c324ffd400cfc8578cbd67f3200cbc5aab0ffc71dd00cdc93e97f12d15500c961aefe7ff49af00cb1ab93802c245d00c3457f42c01ef5800c151343cb38bb5100b7b9b00cdd29c59⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨585,92918,0xc7d427010ea6c8d00c7e434b1d083f5a00c7eebfd25d2723500c5089f30a5a15e900c53aa288360dcfa00c55721b3a2a2c6440bb9c6d871fb807d00bf19aeab18748e000bf7e713642cde6000cfec30289e12e8e00cb81216799d5e4d00cf49912064590a900c9ef802ccfed57400cd7a510777021c300c7f5eeb80f25fa600cb5884145430a8500c56936f46a9b90500c76017df149faae00bfbc1baff4a73cd00bd914c9737bec5b00b51d443d5015f5f00c7d82a3b1db5b7b00c7e837ebdf92e4800c7f2c30c6c3612300c50c14374ba31f300c53e178edc0f90300c55a96ba48a486f40bbbd4c9115f744500bf1f1fe899e36b000bf83e273c43cc3000cfdfb981f8db60d00cb83c7097e0f93700cf4363fa6cad20600c9f30497dbb36b300cd755ff87e4194f00c7f9f1f21e34e9300cb58202756c9c2a00c56cabfb109d51000c76b3155beff00100bfc18ced761619e00bd97fb092c6396f00b524b96aaec8131⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨558,95448,0xc3fa19226f55e6b00c5058631ba7dd410000000000000000000c124de0d65e2c6d00c15b71d9030b1410000000000000000000b93a6cc512b164100bb61497ab826cec00cd19fcd7419b6fc00c7b46725303629a00cb6f7932fbd06b800c710c3520f281c400c99a0671379e09500c50b6ec2849d5fd00c771d643821fb1700c17fe91284e7c6200c3a0698a962fce000bd04092f293046900b9f3286f05492f200b151055379e2b010000000000000000000c506ba3dba1399c00c50f3fbed1c934d0000000000000000000c1352dc54e065c100c16c0884e0218120000000000000000040b992c9a4547cf2300bb80bd35ec4cd6000cfe2f1f6e86ca5200c7c1f8227233c0e00cf3aad11209261a00c71995f85d8717800cd5f1d3443585c800c5153067230b33a00cb3cb3329f1593d00c190acc49415e9800c7649560a4cbbfb00bd14465e7662d7f00bdab70c7d1cec3600b184d1bbf072386⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1246,96642,0xc116bbd93d0ab9b000000000000000000000000000000000000bd6213e6c773a70000000000000000000000000000000000000b5ee1bf33cea54200c93435587d3668e00c3da7d1f0bf6a6b00c78d49e4253546400c3258ec925f1fad00c5b80d153c7d6c600c11e1653e6d415f00c38e95bd9b1096300bd98291bdb3f19300bfcf9af2a6b3fac00b7f1eabbafc7c3300b70ca2416734e8100ad4487fb7c4f74b000000000000000000000000000000000000c12b3c7d541c749000000000000000000000000000000000000bd86cc6c8f50167000000000000000000000000000000000000b751c5eaa29066100cd07ed0e5e78efc00c3f67a81284860e00cb54351e55bcb6e00c337feda532cce000c978d374076487300c132c2b8e7cb05500c7555149f5211be00bdbde9012c5bdc200c38cfef779b06ee00b9234d094cb428f00b9cc1322e331ac200adc8d323a8b7d98⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1413,97112,0xc91b9193c63538300c1163e2c11527c000c76bb287a39167800bf58fcc26bf948f00c58fec06b083c5a00bd521d543d4ffbb00c3641f9869de13e00b9dc14eea1e19ad00bf88c139c5ab78500b50d904f77a314600b5b85995230826b00a9a78f19398e709⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨826,117844,0xbb479d9fe0f886200bb54add050f73dc00bb5d422e7a755f700b733572e01b5f1800b76bff06e99c66500b78c471f0e767f240ade630b331bd35800b12e232b401a88400b19a657533e849b00c57df78e44e677500bfbf3ba61e8c3e700c393c7e8775fa3d00bdc439d0da1751600c16a9e1a401dd6f00bb631a8d5fbe4c600bf0723b398d0f5400b7a0c3381f5194f00b9d2f451123684b00b1dca6d551389b900b100525e1c8756000a5fa9e388100fd7⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨289,115045,0xb754b93878b425000b76148785e35e0b0000000000000000000b35805c202b56ef00b39674a95b497f20000000000000000000ab442a66c2164bb00ad6e410f55969b000c170fc93924c09000bbac1d5970ea97f00bf8f904d118075900b9bc4c16b8a4e9400bd7299bd50c8f2600b76a0f012ad31dc00bb1b3ca8b40d4d200b3c026626fdcb1300b71964b54570dce00af10ad8a3f69b1000ad0f137988b3c7900a314594695dd9e8⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨318,113268,0xb374d33af2775eb000000000000000000000000000000000000af9f8528287bb99000000000000000000000000000000000000a7e5ddfb5fe20da00bd751ea660b750200b7b0d2f903cb50500bb9b0ac75128e5c00b5c9fd2e93dffd500b986375f5516d7300b37f2eb04cb876800b73245dd25a58db00afddd8754f4cb0b00b3387c583c4ea7700a9f7d96fe455e3900a925a94daa45c80009dfc09576769535⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨351,112484,0xb989409e614823800b3c61183c1b22ed00b7b3c88d40c41db00b1e3220925045a100b59eb60149645e600af93609ed29427d00b3408a058a878f400abda5379922ca6c00af3124b0a19c67400a56a596810c4c6000a51352ab9506b80009978e868c2ebd37⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨317,113294,0xab7ae1b082e523800ab8927d13cc5d4c00ab9287be757387a00a75c3b938c846eb00a79f4e2d08fd20400a7c585bfd181dc5409db86e81f660dac00a132f57ab1f3e5000a1a3206df4e163f00b5a40267905060500afdf73c4231c24300b3cc3cde286b8d900adf6b5dbbcf6f0000b1ac0d82e26472d00ab98eacc4527f2a00af3bb023e384e2200a7ddc60ddb6b7ad00ab0a1bb3f2697a000a1e7c637d1fa084009fe34019d33a91b0095e6d0b1de93f5f⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨268,114372,0xa789c0d3ccd359500a797f5cedecd18b0000000000000000000a379f1156bdfe2900a3c29a2afd2397700000000000000000009b4567087bdca69009d78b66d088658300b1b704ce603194f00abef5d1a24d7da600afdd0a388bc4d0900ab01b0f9370746f00adb9f8d343470be00a7a1e0db108347900ab4ba818614d42b00a3f32b06ee4d52400a7378fe90b8dbed009f189112e144313009d1e439f777a08e009318fa638533374⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨293,114668,0xa3a833c31f673940000000000000000000000000000000000009fc1a8b68f1ab2300000000000000000000000000000000000097f49eb4adc27ae00adc9debdc5841e300a900623c05edef000abf128be8ddf65400a70af966053328f00a9ceba11ec1aab700a3b40ca1e3696a900a76026ed669a93a00a10486bdca62d1900a356c9593623904009b0538ea0aa23cc00993cec1a2f14ab2008f06cfc22274af4⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨323,114837,0xa9e2820c840af4600a50c20612eb3a6c00a9057c85537f12a00a316a9d12f4643200a5e4de3843fb3df009fc3d0e79ccf45d00a36b1fb341acf1b009bfebc3905c86a4009f4db659e82509000957982d5401774200952b91139bc03f1008988b31c24dd08e⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨286,115922,0x9ba323c0a20a9b6009bb320ad6fdf2be009bbda0cb277b4ed00977685b0e86d1130097bebe4d61bcda40097e7e4dc57b53b2408dd79aa70e65892009142fb3860f1cb60091b7d7b18b1164200a5fd6ec91af3abc00a117cbd511dd1ea00a510943ec904496009f1e3e3505d29ec00a1edf9d2e877e40009bc4c83065e774d009f6232bbd0b535100990100db5c138b4009b228db7643996c0091ff5cd2fccf815009108682d998c44e0087023a5b4160afa⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨238,116928,0x97b14718c31c1a50097c111ccf5b32e1000000000000000000093967cf69684e750093e4b0d11c53ea400000000000000000008b5fab1cfad7b11008d8f769ce43fbbd00a306f3eb3e9ce29009d1dd169b2d54fd00a1176aa1011726e009b22ac51cde0523009df9cbd4c278b460097cc189d0930f46009b72bd3a38d91d400950c7b23c3716950097549578cf59d6e008f2819999394726008d3b9320e76492f00832c58a5b54c991⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨264,117028,0x93d1d95110c85a10000000000000000000000000000000000008fe482cdfba2f00000000000000000000000000000000000000890f651ec0f697f009f0fb11d850223b00992587ef4961c17009d210f42df88e9b00972b71d064d206b009b0788fb9f675fc0093def2c509c06190097891f8c279fdb9009118aafa0df6ae7009377ce0bf7ef3ed008b166dad3880f3900895ede04fb5effa007f1b7abaa7717ac⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,117004,0x9b1c9b1b09f271f00953192ccfb4ab2500992ecdecc2a1200009337bec9c4d29e2009713a0e9394e1d1008ff0530ee2701f5009395c514ea7da85008d142ff89f06689008f6fe9e0eacf9e700859a2af35c1aa9b0085410fd77e473ff00799e2c3fada9a5a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117670,0x8bd3721d88b05cd008be442863fe3550008bef7b1213ad0a50087a82ee7b5eaa410087f38549777564100890f0e237b40c64007f21a4914668d2200817d24c20332ac10081f38b8caee443a0097290b0bdddfd8500913e2cd427b39a5009539406ff539089008f40cbba7f437d600931857095f9bb6c008bf6e95c55403e4008f8e1b6d427c6d500891c702362de069008b481d10f0c0f3b00831f5203d276996008119d973c668e5c00772172a18ba8d34⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,118017,0x87e7b135a5f139f0087f8a80f1d12914000000000000000000083d44e0d392d0b9008513ff055d2a2d300000000000000000007ba459d97c2c005007de360f41af4e5f00932e4456c9ed0ed008d435c84a54e63200913e7cc5001d42c008b4644b0d23e77f008f1edccef882d340089022b6c036f4ee008ba40eda9fa55e100852f7f9ba132869008786ae4aa2e0dfb007f5900aedc65ae9007d5edc24238f27d00735d8aa5faf98b1⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117423,0x850345f6138811d0000000000000000000000000000000000008110602a504cfae000000000000000000000000000000000000790b6250d97f504008f3132ce66aa845008946b0001eeeafd008d436fbccc1b75900874c283968efeeb008b26a3e31d715a700850a4b6eead8e6c0087b8495f25c956600813a1e0efe7ca730083a7aeb996330f6007b377a87f6fb9aa0077f9a7a8da6d74000694c8fefd865f23⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116998,0x8b328ddef0ce8f80085483c28b31eccb0089459c0b8cd722e00834e5671a65e5e400872819e4ba294de008109f25350b83500083b25f17b9bc9cc007d24913c50ae880007f8016af51546a2007540aeb4eb08a0b006f17ca89b8bbf900061157b7aff6c853⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117934,0x7bc0320f22785ba007bd8c9b50ef28e4007be6b652db4d9b7007755684ecc360720077b916d159b1e020077ea2a0f06685fb006b91709eae62442006fe5d9b18d5ecae00714c5194334709b0087312e2a238ba2f008145a353aa5b84b00853fd898dfcb150007f45bc60054928e008319abecc968159007bf0332e5363d66007f81679a7f15e1200790495745c48464007b156c0a38682a50071812ae2c307516006529767f374fda800000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119579,0x77a1747605cc3350077b67cbd542d15f0000000000000000000733bac3c25507f100739b296a48269d90000000000000000000672e61ae70e5b22006bf4fe645395a090083238f8b9fcbc2a007d35405a4c3c09400812d09ddd181097007b3044c86573b43007f049330ba583d80077c46d9d1be72d3007b63492dcac01960073d602fb695a7870077195ed0e755434006d8d4782b0d3ecd0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120623,0x738b64c2da2756c0000000000000000000000000000000000006f4a8db937b387d0000000000000000000000000000000000006337ce71f240574007f0ec3112f7a64100791e1bd7ada77c8007d154368098853b0077172a40c6155590079dc85f95e9bf0500739b2cbefe4583200774530dbdf3d066006fa06629cac605400730c75d2cf665bc00692b76972f01d9c0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,121360,0x79ee969f16caecc0075049e15f2bfd2c0077f6caf034b163a0071f83ab6f09ba320075aa960d4cdea58006f6b84718045f0000731a637f4b95f8d006b48d0f9fbd6a11006da9ff0d53f0645005f74c1e68db5bcd0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 681659431059825977033538817363355985589590636487651173537003

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N33
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
