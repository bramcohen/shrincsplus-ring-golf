import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N65

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,65,29⟩
def factors := Factors.ofNum 4268 5156 4429

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d343dd4f202e73b000000000000000000000000000000000000d543dd4f202e73b000000000000000000000000000000000000d743dd4f202e73b00cf94d4a2e83a10a00cf43dd4f202e73b00d194d4a2e83a10a00d143dd4f202e73b00d394d4a2e83a10a00d343dd4f202e73b00d594d4a2e83a10a00d543dd4f202e73b00d794d4a2e83a10a00d743dd4f202e73b00d994d4a2e83a10a00d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨49,65538,0xd5757684cc3c73500d54790ef2593fdc00d5f2726ab30e0b000d5b54dc45361f1300d74c2c9c9887e0c00d721fad1b13811600d7b933bb939fd2900d77b5346aadc95e00d91e29f9db9191200d7c6cb3c7f77b6d00d91ea63eba9976c00d3157a833ee0b8d⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨41,65538,0xd77ac0af900d40e00d77d5167bac40a000d77f00b83f1aea500d7408da6375bfb100d74df68ad7f5c4700d7559a8ed8f630c00d318646d825710600d50de43db345d2700d55448adc1aff7e00db7d8c8d64760bb00d75eafcebf5e7dd00db9e637b99c4ab200d77a5ef786b933e00dbb03ce6ca11f6600d780269247ad9ad00dba123cd524a36b00d75a73c67f8dcc400db43b5da9c9be4300d57f5d562b4c78300d72815ed884a93600cdd8846c358ee7700d77633ac831184200d778c464adc84d300d77a73b5321f2d800d73c29e3368df5300d74992c7d727be800d75136cbd8282ad00d30aa011525ba1400d507020f9b481ae00d54d667fa9b240400d90928331afc84800d75ab9fa5bf837a00d9205f3f8de388300d77608dcf97d4fb00d92d4597dc3dd9b00d77b998f3ab1de100d9237b36aef525a00d75610037ebfc6500d7c3efeb0e29e8300d5787b28134ec0b00d387586915e296900cdbae8ff48fae47⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨48,69091,0xd70664f614b73e100d708d4256d6476f0000000000000000000d54f6c5afa63cac00d560bed0aa7c2cb0000000000000000000d1136dfa6f12deb00d1b87ef77cce94f00db988a5e463a9de00d765c9a22e5ac3b00db79d275686dfa100d745ddbfb54dfd100db45557d0a77dae00d70a7f77aeca11000d9f24a9fdc50e9200d56bfbab67e5c0c00d92085fc5aafefd00d31d65c1a84599a00d3519702f2222ed00cb4db04d965b1b70000000000000000000d5fd0596203abeb00d700eb3e327cc940000000000000000000d540f8bf4b6f0df00d5521e2923f0bf10000000000000000000cfca42db1dfa7fd00d18813a2927287500d91eb3522bee82700d75d29554429b8900d909efa10c8d29f00d73d7a81220b42e00d7cb4ba0e2501b500d70291f9c22d15000d7612b8f6a9f76000d55d3e6e2fd068900d599a3efda03db000d30489ff4c0d21600cfd32b28e5f2cbf00c9abf9a3b09630d⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨45,76540,0xd50c4527c6fd83c000000000000000000000000000000000000d32c69dd171b1f8000000000000000000000000000000000000cf134fccd97995100db137a0727b085500d5d1db54879c59c00d9cac8d927ca22e00d57beea6940b6d400d95dd6f45d48bd200d50ed2156ecb0e600d7d2e3305f1d0bc00d33b29ec984920900d5c9eb4d9f8600800cf8a6477fce589400cfe5e1011d5ff9200c7a1c290fb03351000000000000000000000000000000000000d3f52c0ee37f5c8000000000000000000000000000000000000d30ee7f4bbab096000000000000000000000000000000000000cd968847c7b73e100d78542c34bf6ca600d5bc976499815a400d7456788dd47c3400d56818f9c63426400d5f1d28b91c2aec00d3fa23718116be300d54dbed73c2fdae00d31d39bd8e0f5d000d3483d39716a28e00cf3cc972ebeafd500cd538437d99ef0100c5f139be7a324da⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨168,82043,0xd58a334b00e30a600d3a682d48c6ea7e00d53454dc743cc3a00d33c5b44d6847a300d3b402c67bfb3e600d1904c4cad46d3900d30ad1be17bbeb100cf8841ea825c5fb00cfd1d1a118c299f00cb50f69dc0ee04600c9a4bbd9e46f4c000c30554b94a8aeb3⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨367,86289,0xcf08a9b00f8873600cf0fbecdca7ce0d00cf14659b4fecc3500cb8a09f37b9e4c200cbc181ab216246000cbe11c79454f9ea00c503bf10f4f6f8b00c7420f40d87254b00c7aa5e74fd758a100d5a57fb06a99d3900d153b3844a821b900d53296f6e469e6b00cfdf2175add53b000d38a3a92fc46e3400cf1790e4862dc1800d1a66ca281afce500cbf52a9bccc2c2600cf2a10e5138fe9100c7ea350a3646cdd00c765e81e77c331d00bf202f3c63a6ce900cf094f0e2a2773b00cf10642be51be1200cf150af96a8bc3900cb8b5dcc74c187900cbc2d5841a8581700cbe270523e72da100c5071edca05baaa00c743bf26ae24ada00c7ac0e5ad327e3100d50d7ecb4a9fcaf00d15469e9a85989500d38a2d10672977200cfe02641576c26600d1fd0fda5acdc9b00cf183642a0ccc1c00d112ef0271da00b00cbf67e74c5e5fdd00cd899450b73be8500c7ebe4f00bf926b00c5be4782b01e93800bf23bbc1dde7e8e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨423,89209,0xcb6431fe9dc443300cb6d047a2419f3e0000000000000000000c90f0ba35eba1c800c93157558048cd50000000000000000000c1c11c0175ee83100c3bd2b1dada76c100d32ffaa2abe916600cde386569a3fa9300d1abeaff16b962c00cd49a675ec91bce00d10a3922a1444da00cb732587f28739400cf18307cedfc65100c9481ed059e3f5400cb991a84ef5735700c537c8e1c74cec800c3b3b75107eb8f200bb70964aadaef650000000000000000000cb65b8f06093fed00cb6e8f3ee001da90000000000000000000c91037d6b6a52fe00c93291284ca5f940000000000000000000c1c298f4add488e00c3be6e9f719d91a00d1859fc694c2d7e00cde590ff07b12d100d113c01a2a611f300cd4b08a0ca1b1a200cf586408ec2052500cb74b2e7a62e97b00cd6cc0fbd6f9eb800c949614829c9c0100cb0c85af81a29ff00c5389357fc9eea600c31a37f4caf66c300bb4de30e30a0a2c⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨476,90602,0xc7dc9e5f49e941f000000000000000000000000000000000000c57b6c594a3b6d3000000000000000000000000000000000000bf892d52dbb1c3c00cf9c8a61c513e8900cb460ef8b35ec2100cf1e27a38ddd31e00c9b62ae1d81b6ea00cd5f00eb45e107a00c7e5bc29936f1e000cb6c890bdc73f5100c5a1d5b2646e41500c9040ce679a77f000c15635e130250b600c110f106d9d286300b7934624b1c475c000000000000000000000000000000000000c7df14b2d806307000000000000000000000000000000000000c57cc30d2187b53000000000000000000000000000000000000bf84040dc6aa93700cf08accf4894c2000cb48005a5f399a500cd712e0f6fe1f9900c9b8a873052525400cbc66d46025e6ac00c7e83a2acbb4b7100c9dac3f4d8447d100c5a34573ba7f8a000c75551b3016da9500c153fe3f07cabaa00bf5a455d77b069200b769560b41483b2⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨516,91549,0xcf325e8d8703fce00c7b5c088a4250ae00cda41b9a55625f000c7221ef1ae00f8a00cbfa33b09250a7a00c53a08b111aeea200c9fcd9d486721b600c1fc1f7b5a83fa700c750a3c5af665d200bd4deb4a785702d00bf5418612b573fe00b381eed7b2a1d97⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨774,92830,0xc162c0a39939b5e00c16ddd6b6448ec300c17529ca389588e00bdcea3580dff76d00bf0b3eb20e9fd7600bf1fb708b9b64d200b7469ebd28bb50d00b95244112c3de8000b9b9a2066ccf42100c96248f827c371300c51543a2311a28100c7dd8e82fc22e8f00c3685d2cbf1ed0800c718172cbdc4e3e00c17a22b2bc371b400c50e0a8fcb857ed00bf2cb45d71b447800c14bbb7c5f1a5f300b9f8e4f6b0dc39400b95dc3f170fcf4400b13c26755da313300c162c0a39939b5e00c16ddd6b6448ec300c17529ca389588e00bdcea3580dff76d00bf0b3eb20e9fd7600bf1fb708b9b64d200b7469ebd28bb50d00b95244112c3de8000b9b9a2066ccf42100c96248f827c371300c51543a2311a28100c7dd8e82fc22e8f00c3685d2cbf1ed0800c718172cbdc4e3e00c17a22b2bc371b400c50e0a8fcb857ed00bf2cb45d71b447800c14bbb7c5f1a5f300b9f8e4f6b0dc39400b95dc3f170fcf4400b13c26755da3133⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨410,93708,0xbdb2ec83ff8254200bdbf5de543627490000000000000000000bb2cf820120cfd300bb577abd854e6580000000000000000000b503a88366f002800b5da60dd6c03ca800c5b1585439e64e000c151cb551e4b06700c5219b2ebcaf22d00bfb3a69f235cdb300c3526ad5ba413f700bdc807b755fbae600c14bbcec2f2eef400bb73c583f3d374500bdbd1eea615e38b00b74762b46e7c47100b5dabd9b2d6237b00ad7eac9831ddb150000000000000000000bdb2ec83ff8254200bdbf5de543627490000000000000000000bb2cf820120cfd300bb577abd854e6580000000000000000000b503a88366f002800b5da60dd6c03ca800c5b1585439e64e000c151cb551e4b06700c5219b2ebcaf22d00bfb3a69f235cdb300c3526ad5ba413f700bdc807b755fbae600c14bbcec2f2eef400bb73c583f3d374500bdbd1eea615e38b00b74762b46e7c47100b5dabd9b2d6237b00ad7eac9831ddb15⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨480,93697,0xbb127071ba0610b000000000000000000000000000000000000b79cadfb22366ed000000000000000000000000000000000000b1b76e6d6659ef000c307190697e032400bd9a2f0c10156be00c16057be215d2e600bd0967f2835e9bd00bf9e71b5cf91c3700bb1856350affba500bd9b8da77d12d3c00b7ca82d4bd4992900bb18a12d4b06b2100b36d524cda9a3b800b320de9282af6b000a9ada1077b930c2000000000000000000000000000000000000bb127071ba0610b000000000000000000000000000000000000b79cadfb22366ed000000000000000000000000000000000000b1b76e6d6659ef000c307190697e032400bd9a2f0c10156be00c16057be215d2e600bd0967f2835e9bd00bf9e71b5cf91c3700bb1856350affba500bd9b8da77d12d3c00b7ca82d4bd4992900bb18a12d4b06b2100b36d524cda9a3b800b320de9282af6b000a9ada1077b930c2⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨577,93542,0xbf416f6d5b932af00b9f57b119d121bd00bdaeee6a71ea6e200b944b37ca2ee1b900bbfa0595c003e6200b75545d94a2539500b9eff00799b126200b50c79a6566083f00b74244cbf3d423000af689e91d0fe8bc00af44108b73d996600a5a8374fdc8a748⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨338,99221,0xb3b4fb39de3f96d00b3c2a4cd8e5b3b800b3cb9de9533aa1a00b10cc42b849e11200b135fc55a080d7800b14d78d0582274480a95ec65bfce704300ab6ffadc393725b00abe44cc63ab678500bd1cfa0a56d9b6e00b7867e01dbf087100bb673074eb6757700b5da7d9e4d78ea600b989f12b32e8dfe00b3d1baea81db1bd00b763f295bc896ac00b15c601e1e6bacf00b39e52dbff7830500ad15be8d83c0c1c00aba3572d39f501400a337b767cfef25c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨316,100369,0xb10f0b09faedc0400b116b3a49277ac00000000000000000000ad6190c6848f97500ad929bececaefbf0000000000000000000a720d8912a29f7200a903dc94675d45200b963648a6f4869a00b3e0bbfa8ac835100b7bbb12eef5d9eb00b321aaf7f0563fb00b5e4fbb459ab90500b11c08ad3f48f6500b3bdb551716a14500adb33db201176cf00b1195915f155f1f00a9682a7bfcde80e00a91d6d280bed48e009f941504b191427⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨378,100598,0xad5ad55cedaca63000000000000000000000000000000000000a9e913e42dcaa51000000000000000000000000000000000000a3ee62de33db52300b5bb7422f30b27200b1295d4a1136d1e00b514b29769a584900af66c1fc29fd84c00b32fbbbd117460d00ad622562233c6fe00b119d2e3edee28300ab0f2343680a87e00ad67bc3a2c3e35500a594aa34ffa883000a56428acbcb78da009bcc311fe5f4bb9⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨456,100850,0xb318a1c838260cf00ad749196a01b8cd00b15d1a9927529ae00abbfe510e24afe900af7cefc6fb856ca00a9b6211c2675f3400ad5b4fac322edf500a7418098935357a00a9a534796333fc200a199bb4b8ddde2700a19a169e6a1143d0097d511c27c5b67c⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨318,101931,0xa5f02d2e4f9831800a5ffae1ed4b226000a704ee6737fa2bd00a32b87a3be04ee400a358fe055e5e64c00a372e56971624f9809b89dc01cf557d2009d969a3d7ffba69009f0ab80aac9822f00af64f151cfe4cd100a9d2a99ed66043f00adb62f432c9387f00a914328f36e02c000abd47220e38248f00a708665caec97a400a99d7bf59873ee700a38355746bcfe4b00a5d9590b8bfbb0f009f3187f2e5d09b2009de680bf28adce400955cdcf72503cc6⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨293,102760,0xa3356ebc84b21e500a33e207793c57aa00000000000000000009f8da6ff6b57361009fc3fe1dc033eb70000000000000000000994801722098f5f009b2246494dd67b400abbb5d2a8e15d2200a71ea5c39ec4fe600ab0e74e9a31769700a551aa06d63b3d100a92130ec881706700a3442e13c07e5c800a7048b539abdc6e009fe82424b0ba64f00a3440c402ecab54009b9026bdc13d662009b4e07e0510e9e80091c7e2508cb2a54⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨354,102788,0x9f8eceddfe1b6e00000000000000000000000000000000000009d154f460253a4e000000000000000000000000000000000000971a4b1369d0ee900a9150a05a30967b00a363a842f9742ec00a7528654d09d85600a1a44a5aa3320b200a56c48d967346a2009f97230a9aea1d700a34bfd9bb7dd921009d32ee6ebf0d69d009fa20379a54daa40097c7adc0595a2100097a40e986b298fd008f06b6201e3a8bf⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102915,0xa56031e08f682a3009fc011fcb63f3de00a3ad8c2e590be88009f082711f948dbb00a1cc1ca06833dbb009bfbe3210d945ab009f9ca573bc86c0e00996fcb8aa0ca263009beecdea7264ee20093d6368f1ab17ee0093e877a30f67d9d0089f618d8fbc9ffd⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103582,0x99250380347715c00992d9dd846964130099335b941953464009565a2b67ad4ff1009597cc6c21cd1a00095b4281b2f51749008dcd29d2afe1631008ff57fe340dc15800913e9df884afb2f00a1bb84c25ebc3d5009d1965514dc98ce00a10c0dcfed3b907009b48169179ed8e7009f1ae99d6be032600993728e1d731230009bee85ba12097030095c5fa76e94abdd00991b6847342a0e3009169a95e145cca300910ec7fd3ef108700877748e6da1ec57⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103829,0x95717f56e51f61600957b6199c5a35e0000000000000000000091e1eef3379ddd200930fb2091fb124f00000000000000000008b8a3344d22a311008d6aea753340340009f104cde6a30cb30099592ead0c13b1e009d4914053f347bb0097930733928ea86009b5db9eb20870b900958227f6978338400993a289dffd90e5009323cf47409bd95009589154bef6e49d008de732f5865542c008d7af5668ed80740083f6f968aad54c5⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103264,0x91ce46729c59db30000000000000000000000000000000000008f404b239345a4f00000000000000000000000000000000000089175a7183192e1009b47861047f681500959f76e1be2c45700998de5d15edfa9d0093e84c8c55b8f040097aa64e76b102560091d7b88b29590520095831d2d6f16132008f624149de81a460091e3bcf9ee4825a0089fbc13bd09dab300894b1147dbac4fc007d0073a35f0e51b⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103164,0x977f73dbbee23120091e60c72de8400e0095d13168334e4c800911cd7f35cc713a0093ee2b5196d5e9a008f0e7f2eb326f200091b3ca34f7d80aa008b7a13ef8c03b77008dec2c937b1328d00855d26a8194514900816939e545eaa4b0075606cc242416aa⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104458,0x8b0562d52b28116008b11e483bab2c59008b18f951362c3a50085ffc37527b8e2e0087404a36c1cc1eb00875fffcde3272f9007bc7ef72b92f25000810ad9199d476a400816c2d6c115c6960093b73b0fb550650008f14e9b67953a19009305782482122e3008d3ce979f8cf3da00910b4a5801b0e52008b1dcc86318e19f008db5c027904b3d9008774081b550093a00899fad1dc3cf0d90081a5b7cabef39ae0079464b29b0f90c200000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106431,0x870f7eb632a069c00871b107150caae80000000000000000000830b678201f8fb300834c0dced6630cf000000000000000000077576e09674823a007d132a55a838690008fdb2741e95c7e8008b2936b01bdfd5d008f15297c6185afb00894c9d3f180b2f9008d149e9a08328fe008722bfb83d2fda80089bf566ac81d16a008373f16e44562310085c5726c546893c007db35da2447f0b80000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107723,0x831ae79a9b748750000000000000000000000000000000000007f2c52f8378f2b700000000000000000000000000000000000073622255338a31a008bed9f582849de400873330be201074a008b1c8445257e6b20085538e6d0efed9600891878a53ff683f008324547bbca25180085c180c9b0aa489007f6947d039839880081c723388437acf007948f4319f2c5fb0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108762,0x87f36bbdaa82f570083358724ec5e88d00871c82efbf356080081517024dc4feca008512d3c92f48fb6007f19b10618b0af50081a537499ac8ce8007b34c85ef563a48007d7484852b3694c006fa75bf4a21c9ec0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 619534299049525742902720085669622608096564822416111970943348160

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N65
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
