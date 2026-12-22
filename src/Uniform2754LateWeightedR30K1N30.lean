import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N30

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,30,30⟩
def factors := Factors.ofNum 5432 10352 6137

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d5451ee98c8b94100d5451ee98c8b9410000000000000000000d7451ee98c8b94100d7451ee98c8b9410000000000000000000d9451ee98c8b94100d9451ee98c8b94100d19666a3efae79200d1451ee98c8b94100d39666a3efae79200d3451ee98c8b94100d59666a3efae79200d5451ee98c8b94100d79666a3efae79200d7451ee98c8b94100d99666a3efae79200d9451ee98c8b94100db9666a3efae79200d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨649,65538,0xd5bf80de9667f02000000000000000000000000000000000000d722bd5219efae7000000000000000000000000000000000000d74eef27d3ad4a700d90461ad1e3835800d3fa3603642c07300d95b8ae2d8c790e00d551f5e74fdf98800d9cf2c103d01edc00d5c00294739e13400db336abddc7ac6600d7246029af8d82900db8eac564758fb400d75b0f28ffc6da900db9b1a8a9633b3e00cfa6bfd6dd4cc4a000000000000000000000000000000000000d918b560813a714000000000000000000000000000000000000d96c940cddc65bc000000000000000000000000000000000000d9a359e7d2c080600d766fadb27973d600d73db791562484700d7df1afb1d677a100d7a81fcfd4c5e3300d93f1c61190a10d00d919075529bf66000d9a702287c1617900d96ea5544b574d400db10615264cd19a00d9b2ac594dface000db0532388711e5e00d1c03dda4199b19⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨927,65538,0xd9821398c49a3a100d93f848fac30a8100d9a22f72b4cd0e600d9570caf61d7d4500d9b1a3ef65f01e100d958bf4c15583ec00d99d2b2ec44267800d92f70aee1b956700d9311e7a054d39400d722f203153452100d31cbd6069ffa1200cdadd9b7ffdfab3⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨452,69813,0xd79abff5067c4e000d7a0d975edb69ba00d7a4db02f285cf400d5ca1f4faffa69e00d5f507d7b5c854000d706bd56e02053c00cf26eda04daeed000d1df5829ac3a7ad00d349bc8400ca0aa00dd574a85cf0554300d92b637909d0c6900dd388dae988021500d90bdcf72c87c6700dd061c8ece9e07200d7a795b66295a2c00db7e9cce48bd3df00d70e7f27e4d001600d99049a24256e6f00d380db3ecaf580d00d1c2ac8e6ea147200c90573f5bbeda9a00d79bdbe251b451d00d7a1f56338ee9f700d7a5f6f03dbdd3100d5cbc0330f1d7b100d5f6a8bb14eb65300d7078dc88fb1dc53acf2f2cfeba33db300d1e2c2b69dfd46700d34b71ca79ab70600dbe40d288d2401b00d92c167bc62a97700dbba335d538ca4200d90c83400a1d84300db741506b62c05200d7a8b1a3adcda6700db10f0a7f5207e500d70f4f9994618a000d91ed93317ab1e100d382908543d6e6900d12dd281355b2a400c90d9683f1b73d2⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨638,77701,0xd56b0f39811c2b200d570f8e367771180000000000000000000d35bf1d0de3de7e00d37c9ebd39378ed0000000000000000000cb9cd025182763800cf19dbf2c22c34300db9b0f2d079dae900d758ffcd1294ba500db4e2723720de9300d711ee6b6fc38e900d9eb9be21c4306c00d5750d367704ccd00d9363570ca98bf700d392241a6e0c1a700d710de9556d89f600cfaca82808f29a700cd68c6d9e4ebe6a00c516d2d19100e390000000000000000000d56d2e43d8da0d800d5731b362afd1ee0000000000000000000d35e7f396813c7900d37f3cdbcb3a52d0000000000000000000cbaac869a7cafd400cf1da77cdbb548f00db23ef2b49a6a9c00d75abbea3b49f2300d9dcb0e75df2c4d00d7135fd1abb300700d95fde7f8415c2100d57731c5cd4906d00d7be6fac2f3186800d394ccd3af9673e00d58ab92950ed13500cfb0c6204b567bb00cd04b15a9af63b400c5130de997afc7b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨675,83230,0xd30f4895b4943b1000000000000000000000000000000000000cfdb40393d642a3000000000000000000000000000000000000c946605b1a6235f00d974712e6d9082a00d5308de81c6654700d9198bd5bc589da00d3bfc3895225d2200d77b8f42339b0fd00d313516292bbc8900d5aeac4abfc306100d10234a4c8c3b2400d3433952bbedb7400cb80375a978625200c9885fdcf1c8be600bfe058d6b55efb5000000000000000000000000000000000000d311d0a2406ec21000000000000000000000000000000000000cfe08f84dabf268000000000000000000000000000000000000c95041da9aa81ee00d909c6f5c11a6a600d53305252f48f5d00d793d4d1d33efee00d3c391e0d673f6a00d7113e007290ed700d315de5d270b2e300d53802674a534ee00d104f2e92615e2200d1d7f0c4292250600cb86280d8dfe6be00c91fa5e711396b300bfe6b1f14a8e6f3⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨750,87531,0xd5947412970d41400d1c9fb7117c034300d522ee4b2f6d2bf00d13d0f3ef6252c000d36e37337c2013e00cf64b20f67693a200d17a229bd2c9e9e00cd2020de3505b7100cddd1ac51321ebe00c700dd80f7720da00c50902cc08dfab300bb4653797c7fd1e⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨632,91513,0xcb76714c433718c00cb83108ae2a34d200cb8b5abb47e726400c7a775e19a3fe2200c7f8f25f1a7963800c913b03276775c13abf34e85ecfb339100c1b584d4df0481a00c32a461ddfc2a3900d37a38e67b0748500cf29d300ac4151a00d3011ed74a28a5000cd8541dbb70691000d12be89fb8b6a8500cb9100909365c7e00cf146ef9da06a4800c9226b6b458501100cb181ec1f1bbc8500c35aeff99eb6d5600c127a1fc579898600b79ea53d1bb422a00cb799c4734de1df00cb863b85d44a52600cb8e85b6398e2b800c7acfff5b13f77500c7fe7c733178f8800c916753c81f726a3abf4ec6976ebf58800c1be08d88f9a88500c32e881fb80da6f00d37b383fda1cf7d00cf2bd537664406f00d30386b85bb223300cd87faf27efdddb00d130814ee9f515800cb942b8b850ccd200cf1c264c78a512e00c92530755104cb800cb2a0491481bbd400c35f31fb7701d8c00c1358d566e3847f00b7a99e80d0200d5⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨663,94779,0xc7936e2d0a1b1ef00c7a0e78d7061d7a0000000000000000000c3cd0548a61ce6400c512a9dffe9a1c90000000000000000000bbc5a9db6016f0100bf0e35f4aa4581000cfbba5efee60ad800cb585194044b24e00cf22eb9dd7a580600c9b1185e7b3f35600cd464479b4c7df800c7aa4bb4589ca3300cb264d3a5aa81fe00c5302cc14b0941e00c746ef0624eb32400bf9129c686da5b100bd5e8a75e24779100b3e2da3c0cc34950000000000000000000c79a9150aaf2cad00c7a81d720e156bd0000000000000000000c3d8a7122244c5600c518b39cce16cc40000000000000000000bbf682df52fb56900bf18eb270fb7ab200cfbded154cbe74b00cb5d44cd01b5db600cf2673836ccec1200c9b7a6f9048048300cd4bfea3a20d29c00c7b18e5fd7cb6ec00cb2e7665a99f11a00c5365a9052fb61900c756ce15a51d01000bf9cac72cffd2d800bd6db8a7d112db000b3f8388dfb07d38⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨695,96480,0xc3b7d4d6b7f161e000000000000000000000000000000000000c112e8c030f148f000000000000000000000000000000000000b963f9d1621a6f800cbe77f612438d3b00c77788297f9141000cb3a77366fd42ad00c5d0cee6f464bc500c95be13d4d0dc6000c3c38a36f1a0a7900c7394d2636bc45400c13e55f4d2a7c6a00c366e28a43b82e900bb78469e06c3c5c00b98384abfe716e200afc67478b42fc47000000000000000000000000000000000000c3cc7f47254acb3000000000000000000000000000000000000c12483b30b9ef5c000000000000000000000000000000000000b9aa897e80feb7100cfade493e9b11ca00c78612106b24b7b00cf154ea0411d58e00c5e3b87da30d7a000cd32c5dfceb2e5700c3d858e3d47db7f00cb1447c872c486100c1506576048343500c73c7a456d37ab100bb9c2954db7724c00bd55ba3eaba086d00b10fedd562f2775⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1658,97252,0xcbcb84e22b9e9d800c3aaf951766c2a800cb2601aec855dd900c3072b8cfd9507f00c941c463115316b00bffd6532b5a9e3300c71bf7df068a66900bd5c5016e99a69f00c33340c0355b5cf00b75b1621f1c5a0b00b93cabed28de50f00abfa341a316a44e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨977,119815,0xbdf774287a4c12200bf063cc96ea35e600bf0d23f77d7237700b9bc10253952b2a00bb0957edd2e8d3000bb2205a3643ab783ab139128f1901a6a00b38b901c5426cdd00b50d0684376c48c00c937a707642b45700c36b959800dd01a00c7437e26558951100c1682c0e9c2a28d00c51b358d64ad01500bf11d7ef41c533600c18c443b5134e4d00bb31aea1475079400bd46cfd815e79df00b538a09b424e37f00b33e7b13fc62c6f00a92d870e2f08dac⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨295,116786,0xb9f5aa598fea07b00bb04a9de3d760090000000000000000000b5db34e3c15e93b00b71c4bc62e093db0000000000000000000ad9785647c8f8a200afd98ff04ceac5000c52106af6c1ce3a00bf4d3b068d3f8cb00c333a1d8449789400bd5311e157c39eb00c1164968d1abab700bb0b89895f5c08c00bd9a8004a5b276400b73b83485070fd700b97fc1cda102d1700b162729884aa95e00af4762330f4f84b00a544d815d1603a2⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨327,114941,0xb707eeb073b4058000000000000000000000000000000000000b316d8f7d643ba5000000000000000000000000000000000000ab2cfa85e14366500c117ce1f2653d3800bb429089780f2b200bf2f1f0092afc2700b94ede31077b8d600bd1903979c9128200b70fca195d668bc00b9ab5916e54cb6400b34475490299e2000b5a03cbb13c495f00ad41e66fc64c2d700ab5c35b52f1bd3800a125b8a9b633292⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨361,114029,0xbd1ada9db17138800b744a80d60ed4d300bb34acd29e9a80f00b55387168c0a6ab00b91fa56f39bd37400b31401615bf480100b5b0cffa0435c6900af37cc473ac9e9900b18d155efbdf44000a7bbcbbe31ecd1f00a73fa398419aef3009b9959d389bd57e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨325,114667,0xadf551fddd9d85400af046d482ff7cef00af0ad765fe4af5c00a9bc7460871094a00ab0a51459c25e5e00ab23707f7f75f4d3a9ffa58c65e1f67d00a37160ac0391b0700a3fac1fdd04b52900b923086e24a686d00b34a649962a36c800b73aa17a1fb2e5d00b155320049ec63e00b51f4344af6dd5400af0f36294d5f8bb00b19d8447f55117200ab33618605aaffe00ad4f1afcc07407100a5276af42fe989800a30cca0727eb16500990b164fb82b0fc⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨271,115570,0xa9fb63bff4408e800ab07379bfeef7460000000000000000000a5d570b660f78ee00a719f29a4eae20000000000000000000009d703b6c0263a10009fbe26da677cce000b526864dda67c9d00af4aa8cb57d015f00b33c530395f236100ad538dcbb2ce9f700b120708003fdca100ab0dde4b7282a0400ada7e1eff22112100a739884b969fb8a00a980a06a827f97b00a14f648e160fbc8009f3c245ef0ff54d0095311e4ba1f09ed⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨296,115733,0xa70ad76506f7731000000000000000000000000000000000000a311a19daa9d1330000000000000000000000000000000000009b187caa1134cf300b12a811938cfed500ab4cc3c93bcad7b00af40c29e670df6f00a9567a73e5fbe2000ad26493c1a06e5c00a7129efb6fc46eb00a9b77566dff7e3e00a33f7aaef8c6ec600a59f3d10fe78869009d316bf078f2e08009b58ff8b5a18d2700911791b98f76874⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨326,115817,0xad327209028b6c900a7531cb59aff4be00ab48f8aecf4650000a55ca66569e021b00a92cf66da49beef00a315d44088fdacc00a5baba600ac3aa8009f31552d70be77f00a18b5c6778862f20097a364b07c5cf9700973f261c5ba7b76008b869384aa719cb⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨281,116862,0x9df672768d7c954009f050e09d7e5f6f009f0b8301573d2680099b2d6b1481e46c009b0498635af5848009b1d3242b41907e3a8ff1616db8fff7d009361bd23c8de7ca0093e390a3c02664200a93bc40da51bd3500a359679e9315f1300a74ece126d64dfe00a15dabad051642a00a52b627b14829ff009f0fe9291280d3800a1a5334f82336bf009b2cceaa227444b009d4cced1b91f654009519828565fe1e300930e9384efc7b450089051dba33b7ce1⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨229,117851,0x99fb5de2e35c334009b073e50c55a186000000000000000000095cb9d79257c3910097140a2ec30f64e00000000000000000008d6e3e65f334263008fafc5d282e9a9c00a53e487d9024a85009f5894e29e34ffb00a34f2bc77209380009d5ad800a143f1600a12b6f453053c2c009b0debd8033deed009daed79542d4085009732f59c513d3aa00997eb31dbffd4aa00914277bf38b1728008f41493d507717700852d3175d4b9480⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨257,117942,0x970aa7d04687194000000000000000000000000000000000000930ca61ff92cbbe0000000000000000000000000000000000008b1820a2469083d00a1410a2f6ace2bc009b598d4a06d583c009f528521df1898f00995ceff895fbb44009d30b0f1223be42009712732efb99a500099be7bdb4f9097c0093398847933f0a600959ecef92f569c9008d2998e78fa6a0b008b602ae06b62e550081170369cb2b6ba⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,117895,0x9d484e523fd423900975f44bc4518300009b5a47ea08684a5009562d93c3f08008009937582e10468f0009315fb5099acd7b0095c2a89e72a9b6a008f2d44e9659a6e100918de856a9847e50087a3bda8b5ca56200873c992144c4bd2007b8582c948d90b3⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,118537,0x8dff19eb73dd579008f08f7c6a24d3c3008f0f40a222cb4b10089c2cfc58151123008b0a7ed14976805008b21b96314ac4e600811e16ddb3aad19008380e1e81c214ab0083fa0c22813b70500994ecdf96d1498700936569420256a8c00975e1a4ef059b3f009164e3c9a8010ac0095358659a07964a008f136a11b20e4400091afe8ade4ef1c2008b305284504f0ac008d586b176c3f41500852372a6d5d7ac500830c95fa744fd6200790e7c3cf8cff7b⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,118861,0x89fcf3c60b1a405008b07d66a47d39e6000000000000000000085cff91721d86670087152d3dbab42a500000000000000000007d258875d5fb934007fa8dfaf42a28e7009548575db434845008f5d8aabed6086f0093568f3548bbb5d008d5caf18befb51400912ff71b1ebd8c6008b0e49c6bcfbbf6008db33a5fe082de5008732e43ffdb36b0008982547d9a2ef7200813db1ccd161630007d85da6d888e253006dcfa4818917dc0⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,118547,0x87016afb1dbeb1400000000000000000000000000000000000081fb5f644283760000000000000000000000000000000000000792edf473424c3c00913dbddd8071bbf008b523623e9ce22f008f4cb7491125f880089532063aeb4af9008d297beecdc1037008708f341ae376a50089afb557199ebf2008329c3dbe27f8110085862dd64ed6438007bf539ca13849b00073923f927b52aac00656d1c595216b3a⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,118440,0x8d34e7043e0210b008748eb498de3939008b434014f5cb4c100854934e1a96713b00891f205c82e5e920081fb218bddbd0c30085950283075dac1007f03d9bd9957dfa0081485af0892a63d007560d8122d2a2a70069865b4864726b500000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,119779,0x7d918cf1f9c5f1f007da8ff805806935007db6462b082e22a00790ebf1d7c3470100796747fad060aa4007992de514912476006bb3fd22c3dd43800710a930ca4ef2cd00716ceeea52537a0008927a307a4dac5300833944bf3b91c700087300c3285eb35e00813264957d26d190085039f4d327c624007dbf51f35f21f420081501d69b8e43fe0079ae679e2682dc6007b9b61ee0417e090071a71517309576e0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,121933,0x795cc631e32e4c7007970278f4bc5687000000000000000000073bca4f373a2ce00075306ab38792fb50000000000000000000674867beec657cc006d12e219bd147da00850cf19e044ad6b007f1ac7410a1173500830f2f1c2937a0e007d0e74025bfc976007fc39d110f24ca300797cfceb11d6901007d1fce7318d2266007562f84255c98510077824e5d74fb4ae006db444f354ad0240000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,123566,0x7531e3884dcd8680000000000000000000000000000000000006facd23c6f6a08a0000000000000000000000000000000000006352a42863503ce007fd64a638758c910079eb99adafbaffa007dd3cbddc55e9de0077cf59916b7d701007b7fb37093e362a00753fcac993e608f0077e58702bfa646200711d9f489c0a7f800735abd1078a4c0b0069489dd6f52c9340000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,124797,0x7b901a56380d61f0075a066ded9a2c210079898f510d5491300738375f42769ed300773d6928dda970700710467ba34f98ad0073858cec6a48a03006b98b7111ad4054006f085d2c9d76998005f94d67c00204c00000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 3616092768796905815337525344530069402694178877153068091327727

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N30
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
