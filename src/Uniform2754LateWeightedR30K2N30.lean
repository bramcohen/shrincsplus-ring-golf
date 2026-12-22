import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N30

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,30,30⟩
def factors := Factors.ofNum 5432 10352 6137

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d5451ee98c8b94100d5451ee98c8b9410000000000000000000d7451ee98c8b94100d7451ee98c8b9410000000000000000000d9451ee98c8b94100d9451ee98c8b94100d19666a3efae79200d1451ee98c8b94100d39666a3efae79200d3451ee98c8b94100d59666a3efae79200d5451ee98c8b94100d79666a3efae79200d7451ee98c8b94100d99666a3efae79200d9451ee98c8b94100db9666a3efae79200d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨649,65538,0xd5bf80de961647b000000000000000000000000000000000000d722bd5219b73a1000000000000000000000000000000000000d74eef27d35f54600d90461ad1e0fc5400d3fa360363d6e4300d95b8ae2d88f69c00d551f5e74fa49ef00d9cf2c103cb3f5200d5c00294734c6ae00db336abddc44b6f00d7246029af550e200db8eac56470e20d00d75b0f28ff78e4800db9b1a8a95cc33d00cfa6bfd6d6943e9000000000000000000000000000000000000d918b5608106d92000000000000000000000000000000000000d96c940cdd7f04a000000000000000000000000000000000000d9a359e7d25dfbf00d766fadb275f7a400d73db79155eeb9900d7df1afb1d1a0ff00d7a81fcfd47b5cd00d93f1c6118d452600d9190755298bcdd00d9a702287bcb91300d96ea5544b0ff6200db106152649981700d9b2ac594d9849900db05323886ca8ee00d1c03dda391b844⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨927,65538,0xd9821398c3a314000d93f848fab6e18700d9a22f72b3b2adc00d9570caf60fabaf00d9b1a3ef64b4e6d00d958bf4c146470d00d99d2b2ec2f146f00d92f70aee0baa3c00d9311e7a040540f00d722f203136890200d31cbd60631d2d000cdadd9b7f17336f⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨452,69813,0xd79abff4c73286100d7a0d975ae6883600d7a4db02b334e1c00d5ca1f4f4ddc36500d5f507d753861c500d706bd56aef4f5200cf26ed9e7ac665500d1df5828c0b9c5700d349bc838a7b5db00dd574a85a6ce90d00d92b6378e3b841100dd388dae71caa2500d90bdcf70885e1a00dd061c8eab93b7100d7a795b62342c7000db7e9cce0f70fc100d70e7f27b39e20000d99049a1f4d5f7200d380db3e544fb9d00d1c2ac8c56e4b5700c90573f5b7f0e5c00d79bdbe20dc1db300d7a1f562f4f7d8800d7a5f6eff9c436f00d5cbc032a627a9a00d5f6a8baabd18fb00d7078dc85b1aaec3acf2f2cfeb5db34100d1e2c2b5a41ff2e00d34b71c9fc2e74500dbe40d28547add400d92c167b9d2243200dbba335d1cd9e8c00d90c833fe36134d00db741506846bf0200d7a8b1a369d21c300db10f0a7cc1c1f100d70f4f995fc3d9a00d91ed932df3d76f00d3829084c602d0800d12dd27f9c44f4600c90d9683ed7497f⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨638,77701,0xd56b0f38c33921300d570f8e2a8d7dfd0000000000000000000d35bf1cfe2331d700d37c9ebc3931e2b0000000000000000000cb9cd01e7ccf80800cf19dbf0f66b99a00db9b0f2c667623e00d758ffcc82b407d00db4e2722e5d482900d711ee6af5164e800d9eb9be13879b7300d5750d35b7e561900d9363570245772000d39224196b7f39900d710de9495d889100cfaca826265ef0b00cd68c6d44b5d0f500c516d2d1048402c0000000000000000000d56d2e430db640600d5731b355f0f5fa0000000000000000000d35e7f385c4221e00d37f3cdabb2794a0000000000000000000cbaac863f403a9900cf1da77afa0ae8d00db23ef2ad777e9400d75abbe9a07d06e00d9dcb0e69692eb200d7135fd127fc25800d95fde7ee17a90300d57731c500d1a8d00d7be6fab40363b900d394ccd29ccff2c00d58ab928380e1b100cfb0c61e517e82d00cd04b15a6528c0e00c5130de030b1016⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨675,83230,0xd30f4894466fd35000000000000000000000000000000000000cfdb4035cfe9aae000000000000000000000000000000000000c94660512b687bb00d974712cf90168200d5308de6d9f6f9800d9198bd48c9a0a000d3bfc387501935100d77b8f4069b406e00d313516122f313a00d5aeac485ba258000d10234a30a2f73b00d3433950475fed100cb80375526ad04900c9885fcfbb08c9500bfe058b44a1af37000000000000000000000000000000000000d311d0a0b7eac5a000000000000000000000000000000000000cfe08f812887be5000000000000000000000000000000000000c95041cfb06edf300d909c6f4b8136ef00d5330523d4d725700d793d4d0217b60400d3c391deaef681a00d7113dff2a3ef0800d315de5b9cc56d700d5380265906032900d104f2e744a33e500d1d7f0c0925d9a400cb8628075064ab700c91fa5e610ed93900bfe6b1cd3545a55⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨750,87531,0xd594740ef63af2600d1c9fb6c715f5d400d522ee4859fe14600d13d0f3b6e630ff00d36e372f6d9d02700cf64b20aa82cf0400d17a2296b634ba700cd2020d8dba3b5b00cddd1abb42f293b00c700dd7236e42e500c50902c3788975500bb46536e04240ad⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨632,91513,0xcb767140874049a00cb83107efbabe1100cb8b5aaf44b195e00c7a775cb7df25c500c7f8f2477ae492e00c913b0263857b463abf34e8531dcc12b00c1b584a67dd042c00c32a46021e1963900d37a38dea21c44000cf29d2fa21d311000d3011ed168e05b200cd8541d22e63d5c00d12be897ba5295400cb9100847cf25e800cf146ef075600bb00c9226b5ec161ed700cb181eb1eb51bc700c35aefdb119444600c127a1f19de98c000b79ea4b9bfc7a6c00cb799c3a9522ded00cb863b79098e76500cb8e85a952942b200c7acffddfc9b13400c7fe7c59f98d49c00c916752f77ac0fc3abf4ec68a43646ac00c1be08a7765ae0a00c32e88029a5eb2900d37b3838052695900cf2bd5304e0b92d00d30386b2769768600cd87fae834d768500d1308146dcb43fc00cb942b7e8ad4f3b00cf1c2642ef175c000c925306800b648e00cb2a0480c83040100c35f31db8dd993600c1358d4b4f968d400b7a99dfa30a0044⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨663,94779,0xc7936e1202f423200c7a0e772135bc910000000000000000000c3cd051684faabe00c512a9c589f7f7c0000000000000000000bbc5a9495a2d81800bf0e35bc369de4b00cfbba5dc57ce57d00cb585183e803e9a00cf22eb8fa036fe400c9b11847c710cdc00cd464467138905f00c7aa4b98c05d4b800cb264d25452452900c5302ca5ed5bf0600c746eee2ff11b5400bf9129848d12cc000bd5e8a3edddf29200b3e2d9075e021690000000000000000000c79a91329330e1700c7a81d539b300ed0000000000000000000c3d8a6dab8b5ffb00c518b37fa4e013a0000000000000000000bbf682b6ac9771a00bf18eae93972a3000cfbded01b57b34f00cb5d44bad6a8d6f00cf2673752373bf400c9b7a6df92f1f6300cd4bfe90d2b0de200c7b18e41261624900cb2e7650366ddbe00c5365a72365677b00c756cdf1795b3de00bf9cac2b31fd3c500bd6db8736fc604000b3f8374783c4cbf⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨695,96480,0xc3b7d490cdc53fc000000000000000000000000000000000000c112e87d8a3089c000000000000000000000000000000000000b963f8bd2a83fff00cbe77f2cb0506ed00c77787fe7eaeb5700cb3a7711339149700c5d0ceabc47a28200c95be10d931ba6e00c3c389f0785542600c7394cf13cd896200c13e55afe5d542300c366e2323b0aa4f00bb7845f688159e600b983842e9d1895000afc6713f1cc6497000000000000000000000000000000000000c3cc7ee91b3a2ec000000000000000000000000000000000000c124835ae7628c5000000000000000000000000000000000000b9aa88496ec5e6800cfade465a87aedd00c78611d4d9b893700cf154e7f6b395e600c5e3b82ce6a2dfe00cd32c5b5b879a2500c3d858852cd9b4f00cb144799bb67fe500c150651b6c0df6d00c73c79f7cb90a2f00bb9c287e1a53f4c00bd55b9d01b086d700b10fed7d6cc667b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1658,97252,0xcbcb846c48c1f8300c3aaf8ab6d5d81500cb26015bc33dc4e00c3072b1ced0a12100c941c3f972961bc00bffd642ce5c921500c71bf76a88aa16400bd5c4f1c6575fa100c33340006c6a74a00b75b140aa2c76ef00b93ca837f6fd97300abfa32d486ed430⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨977,119815,0xbdf7721c1e4798e00bf063bbdd9b23f300bf0d22e85c3bbc900b9bc0d52facf80a00bb0956658cf647e00bb2204095e696403ab1391175062174300b38b8b6599ec0f800b50d03baf947d9200c937a63378e009000c36b9492cea6b6300c7437d33a59cf6a00c1682aeca69639a00c51b34943afdbfc00bf11d6ddb5c233a00c18c4282ed84a8900bb31acfbfe1e9aa00bd46cdaa16a8fd000b5389d8ec4f6d7000b33e79eb99b2fa700a92d7bf41501dd4⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨296,116786,0xb9f5a662284f79000bb04a7da69fc9070000000000000000000b5db2f0b6d66fe200b71c48a848cb1820000000000000000000ad975433ccd473200afd985023bd8ca400c521052dbae600a00bf4d392fbc8b81a00c333a01269754c300bd530fc889bf9a100c1164789b62505400bb0b877febdb93200bd9a7c9a4261a9d00b73b8009b8230e300b97fbd31af235e800b1626c33c5803d700af47384529a3a6600a544bf56cd0b705⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨327,114942,0xb707eb6b530934c000000000000000000000000000000000000b316d3145c29069000000000000000000000000000000000000ab2cd582bafadbe00c117cec9b262d9700bb428ee38ee9dc000bf2f1ed77946f4600b94edb7746b554200bd19027b4a68c9c00b70fc6c902e8d0500b9ab557374c91ef00b3446f1bc45824b00b5a035b9c92a25200ad41d95240ce54700ab5c1c084db448100a1258966cf6dca7⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨361,114031,0xbd1ada7273af68800b744a537f6479c300bb34ab3dd3a42ed00b553827cc6c950500b91fa255542e58000b313fbb93b9886000b5b0c7d171a061700af37c1c06a02d0d00b18d06d7fa731a000a7bb909a59addcb00a73f7db14484466009b99071540e1d8d⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨325,114669,0xadf53c7de19bb1300af046254f3a1e0900af0acc511a363b000a9bc4fb2460f97900ab0a3d716b5920600ab235bd22eb14023a9ff9fe39436929100a371200816b0ea000a3fa6f0b3e0148300b923052d5ddbdbf00b34a5ddeb2e398e00b73a9bcb87e8bc100b1552871c242e3600b51f3b3a33b37b600af0f2afd7b7153700b19d719248a4aa400ab334c4eed4e6bc00ad4efb5047c726200a5273be0c4a9c5700a30c932f6d0014000990aab9592e8a17⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨272,115574,0xa9fb38711e58b4600ab0721a163be77a0000000000000000000a5d52b07624271b00a719cd4c33810cf00000000000000000009d6fa8f189518bd009fbdb0073d7a24100b5267ba5f477d7e00af4a992d4739cff00b33c441fd72062700ad537987033c88e00b1205e27dafd70700ab0dc8174ea301100ada7bba638dfbe600a739615f5ae91ef00a980676c7565a3f00a14f18b8df0a953009f3b87a06b5513c00953046300424d4e⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨298,115740,0xa70aae12c89a6e2000000000000000000000000000000000000a3115f3bbd32d460000000000000000000000000000000000009b17c0c85f65e0500b12a6b1f41fc45e00ab4ca445a2cfc7600af40a509b3a97d100a95652da631f35200ad26262454b895c00a7127530cfa79ef00a9b72f14726a3f200a33f34c28914f6100a59ed93dfe16492009d30ed60f8da75f009b57c8831a531a700911614780e9e597⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨331,115828,0xad324758a4062a500a752dfba55fe53500ab48c0245e125aa00a55c5b0774585ac00a92cb494ac6eb2200a31586602af06db00a5ba3954be59db5009f30d6af20076eb00a18aaaa20e615e60097a1b15c914691200973cdd19b8bc1ea008b82793e91c2eda⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨290,116884,0x9df55ac3b9e4cab009f047f6ef5ec259009f0af297203b1540099b146a9df702b3009b03be7c9719991009b1c4e2ada274403a8feb1ce82cb950700935f2b253da64fa0093e077e2f3e3f8c00a93b758aa6486e900a358f3d138557ef00a74e654885a808800a15d1d3613ffdcc00a52ae8738e36114009f0f5783313b0f700a1a4463f8a1e895009b2be41aa69118a009d4b8d85fde7325009517cce863e1c6800930aaee4f2d31310087ff871697804f0⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨238,117894,0x99f99c07d96c524009b06591a37bfaac000000000000000000095c900581dd27d60097129fa6a4d615e00000000000000000008d6815b7760a5b9008fab46c8efb2e4500a53dd72f4478255009f57e29b3acfa2900a34e8d711d44354009d59f7ab30604e400a12ab0e3557076b009b0d03aa3e37d49009dad59c26f58dd500973178ad27e3a2800997c969a9d2477e00913fae2fcdfa9c0008f3afce51a730c9008525ee8228f3fc1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨266,118012,0x9709513248fc3b2000000000000000000000000000000000000930a935d8a171700000000000000000000000000000000000008b12b3498bfb40900a14063d9c52abf6009b5887024495923009f5198e634db0e300995ba1fd52f3167009d2f9213f106dd10097111752039c44c0099bc38fecb9a31e009337506bb10f15100959ba2c7f7e4a4f008d25cb50c650b7e008b585649742685700810f0d7fe5d10f7⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,117996,0x9d4755b194c299600975dc92dcd2d053009b58eadd070cf08009560f82291cc909009935b5f0bbc81410093140c814b553ac0095bf6f327a0ecce008f2a3c8a9f5ab6c009189a07f85550ce00879ad7c43d98be7008733e8e665c9985007b76fe6233ae9a7⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,118665,0x8dfa12f643f91fb008f066388c472ba4008f0ca1347d483af0089bc4ff60796c0e008b06d5064760617008b1dd3bbc5c0c6f0081161a9774a9807008377c356eaf5aed0083ee5c046e47c4200994d38b9b504e420093633c6a028da7e00975c036adcc4a2f00916239b72f39a0f00953325df72eea95008f10c33b90724f80091ab78565c62e91008b2c473e6d87a74008d52f299382192d00851cca119eb49540083038ec699f86e3007904014ff000aeb⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,119016,0x8b017f2a5f86711008b0ac6d023771f7000000000000000000085dcf7598009da100871b24c54a5c62800000000000000000007d8a64730cad653007fd52238ff1545100954ac14d3540dbe008f60285a1b9d6ce00935923e8a581c5c008d5f6c68f2bddc400913296f677c6616008b112be62df1c4b008db82909c68da31008738832c312b70f00898b40b76329c7b0081518195e1dd327007f3e02a5195a53c0075362d672d69b99⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,118426,0x870bd161e28dfca000000000000000000000000000000000000831047e15e167a800000000000000000000000000000000000079eebe059b0b0bb0091463f4fb33ae22008b5b8e709e8a840008f56688cef9a04a00895d837c2d05b7b008d33b23f060cf230087135cb6caeddd30089c33b0eec5329600833c48da583ec840085a581bb6398e3c007d2b8fba6c59ee30079be547949f194c006b06de314279757⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117974,0x8d40cbf553be931008755e1b58dc4abb008b518fd1407c08f008558956d0dfae2500892f0b2443b4d3a00830da41c22d4a5b0085b4e94784cf89f007f20d823e9703f40081787926914aaea007727869a87080db006fbd4add27d0b39006194d6a781b297d⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118853,0x7dbda795af5fee3007dd696b0ca23e6e007de4b4d36a2883400794acdedef542920079ad37b4f270afb0079ddab1367d7118006d70f423d7a9b480071bf7cf72eda70e0073321ff889bbfb10089390f08b7b433f00834c8f503b67a5a00874544407dbf3480081496a824a7d9f700851b0963ed084d4007dee536c9dcb91f00817cfb2c512960b0079fc46ed4213eb0007d0a3a0164c2245007362d3f0e2c9d9e0065b29ae501a583c00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120418,0x7998f455f0d5d5b0079ae0cd4f8da2dd0000000000000000000752c759d931381b00758a35bfcfed8c800000000000000000006915e95b30c8999006dcd6f9061d48d8008525d8446020187007f3662a4c2e43e200832d0b384578753007d2eb70924f8770008101cc08bd55b5c0079bc075e81f438d007d5a5875262ce9e0075c3faf6c14831400790b060c0fafd6a006f6df71c2a83b5a0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121401,0x757e2e7a02ef365000000000000000000000000000000000000713711b313bac51000000000000000000000000000000000000651e92de60c795700810c9e75c3ef280007b1abc8c77bb4f3007f11186de0d0c44007911a279f43e97d007bd0ab9ccab7b3600758dd63464251d5007938c4cdc70806200718ada0559dd2910073f9515d21c8a9d006b13d1653a6644e0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,122094,0x7be3980108ecba50075fbbe3cbf1c6b00079e8512837b45e90073e773525bddefe00779a78fb63b5f8500715b318fada70e700750c690d1f32a16006d33b43390dae82006f8ed5474f5de7200615697a0113ddae0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1047793925495696945481119989776166478689463722768886618170130

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N30
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
