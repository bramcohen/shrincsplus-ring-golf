import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N33

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,33,31⟩
def factors := Factors.ofNum 5314 9934 5998

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d537fe28a024ce100d537fe28a024ce100d537fe28a024ce100d737fe28a024ce100d737fe28a024ce100d737fe28a024ce100d937fe28a024ce100d937fe28a024ce100d937fe28a024ce100d185fdb2c82e01900d137fe28a024ce100d385fdb2c82e01900d337fe28a024ce100d585fdb2c82e01900d537fe28a024ce100d785fdb2c82e01900d737fe28a024ce100d985fdb2c82e01900d937fe28a024ce100db85fdb2c82e01900d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨550,65538,0xd5c08f52d1328ce00d5c14db6459ea670000000000000000000d72164506a996f600d723f85c6f902880000000000000000000d73ce588fc0e54500d750b55e78d497600d9056c673a4a9bc00d3fc38bb82af8e000d95cee62a3d7ed100d5534d367affa5f00d9d108efa704f9000d5c1cf6c22d4c9a00db34b021442740600d7259b34052dfca00db907f15501d1ab00d75cd55fa4ee27800db9e13901ccd7c600cfd5924bece32d20000000000000000000d90dcc00be21c5d00d90e3f709b60b0f0000000000000000000d95beecd574987200d95f0f34aa8e7740000000000000000000d97c288d64947b500d9942ee4d71327400d759dd01f632c8700d731dcc7e6dd67a00d7cd98c9f38492200d7984c716970df600d933752c896dc8b00d90e8e161818dc200d9979bff5a8708c00d9610b1cf80d0b200db069678860376400d9a2e2f442fd66f00d9f93b3fbed9ac800d1deaba7f56d8cd⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨699,65538,0xd716a5e5c4414ad000000000000000000000000000000000000d5e5cb56028579f000000000000000000000000000000000000d392c8a3022933600db194419eed73f000d70264f16645aa400db306d6ee78aa5200d715b100497f85100db3b7eb0638a65f00d717917ec834b5f00db2c6a4f0c500c700d5ee14bba6f994100d9bf34278427e7a00d3e4dff5940904600d3f5db57c439f2700cbaf3986f73a0ab000000000000000000000000000000000000d94f2b3b0f59d02000000000000000000000000000000000000d923e7fe17b892c000000000000000000000000000000000000d5e059766652d3600d978a8f6913599a00d93705a36330f2b00d99847323ce552e00d94e2a3f348364700d9a7db9f45c43de00d95048ed6d144e500d994bbc5e27d03c00d928ee3eb086d7f00d92cf28243dd00600d721f2cf4b8bd6200d33fa974b9fa7c300cdf637f62027a73⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨512,69716,0xd978e029fb7ee1e00d92558aca7dc47a00d95925ead96749800d9072fbc5d6bbe700d923a8eef6f256c00d7a231d4e578bb000d7af28d10d6e04100d70ca8d3c2ab23100d5c8563c254d14600d35676b610f1dc900cf2bf5cffb9331f00c9412bcdc002353⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨376,77733,0xd55e4d3be7984b100d565b3694c0e45800d56a8f73ea9dfd400d33ab28f212dd5600d360b007a5edb8000d37655786ed535540cb5530f9ff61ccb00cf1517f6d6bf46300cf7f1b0dbd8710600db974813861166e00d755c2287b1df8e00db4a7db21d8800900d70ea36ab45c7e800d9e3745550bf92900d56ddf028aabf3000d92c7b6cb0d57d200d38411deb2e010400d5feed1d83942bf00cfbffc66fc77d6b00cd9acf757d13a1900c5320d89b666d9600d55f26aaf9fd89b00d5668cd85e7384200d56b68e2fd033be00d33bbe910a59bac00d361bc098f199d600d377617a58011aa40cb60adbab6b628e00cf16d0d52d5d73700cf80d3ec14253da00db15943158f083700d7567600c0d3dd100d9c48304b3861e300d70f369ff918f5c00d94c41a88ff77c800d56eb8719d1131900d79fa9dad43203100d3851de09c0bf5b00d5648bdb4cbce9400cfc1b545531603d00cd124f4c361aada00c5354a0399ff52d⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨606,83409,0xd3061ae05c45fe700d30b9111e02a59f0000000000000000000cfb7c0d1440a9d400cfea532d23e403e0000000000000000000c7fe6ddf62cffa500cb4e02e371cfe6b00d96f3104d9b407600d52bffc1214a50500d91516ee5d77fb600d3b85eb02f8fbe500d7759da270114ff00d30f5982c8e39e500d5abcfb66a4c9b700d105e772b486aa700d350e89662bec0300cbf9db5adf1a22900c9bfe4f2ac3616500c154808d517ca8e0000000000000000000d3076b0f9ca0a9700d30ce3c4baaf81a0000000000000000000cfba7a00b5480d000cfed21d9126db240000000000000000000c905b9c20d1ccd300cb512f00a939f9e00d7f6f9388f3226200d52d4f070cbc10100d77d6eee36c295300d3ba5e2c77f1cf000d70214766c4416700d310adec1ec4fae00d52941e2089a4f000d1075599e0b494a00d1d785a6c5d800e00cbfd5a93a68b36500c93a933c6e214cc00c1555389ec5d408⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨645,87044,0xcf6833ab2011fbd000000000000000000000000000000000000cd253ab5a514f2b000000000000000000000000000000000000c59c4435e855c1400d719728e159cb6800d1c441b143e3e7000d5963e76da8171900d13c9cf62cc051500d503a6e65eed1c700cf6e8039a31f98d00d3169c15cb83c8c00cd4291b2500c61500cf8bbc6e2e7b5c600c7cf11b3642740d00c5f3541deaa67fa00bd367216795d4b6000000000000000000000000000000000000cf6af2ad4648f98000000000000000000000000000000000000cd27cf42da0abf9000000000000000000000000000000000000c5a578d40d5971a00d582ae010fd76dd00d1c75b177f31f1100d5188d46b8e430e00d13edbcd1c1e6fa00d367fa1229add7200cf7145875e1bf3900d184bf7a0e91c5900cd453fb1f94244700cf167b7ebb08bc900c7d4311620d7da000c56257789deff7300bd37280a7367e8d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨706,89915,0xd30b00afcad548a00cf3672db8e01cbe00d175d1b60946f2000cda1977160b0aaa00cfc8579290bff4500cbc5aab7c8c72de00cdc93e9f2748de900c961af05f3f3a9a00cb1ab93ea92913100c3457f56c60c14300c1513441ceb62db00b7b9b01bf35e5b0⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨585,92918,0xc7d4271156c5f2e00c7e434c2561a50a00c7eebfe30b1beae00c5089f3fbf83f1700c53aa2985dbdd5700c55721c4640da0940bb9c6d97e3e581100bf19aeca9d3c24400bf7e715bfa59c7200cfec3033f646f8000cb812170f896dc000cf499128c3ab57900c9ef803a43d749700cd7a5112ac773f100c7f5eec8d89b87d00cb588421502155700c56937058d9394a00c76017f4f8423a400bfbc1bd977506bd00bd914ca6512c9a300b51d44987344b3000c7d82a4c889c93c00c7e837fd87f0f1900c7f2c31e3cf28bb00c50c1447670223000c53e17a0053c07000c55a96cc0b8bd2340bbbd4ca3db050a600bf1f2009e1034d800bf83e29b3e20f0800cfdfb98cfa2edfd00cb83c71398b411b00cf436402954966500c9f304a64b2feab00cd75600377728e600c7f9f2040a7228c00cb58203426a28f800c56cac0d3511c6300c76b316ba47d60100bfc18d18bb1795200bd97fb187ddb8d900b524b9c807ee1e9⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨558,95448,0xc3fa194787358f700c50586448258a890000000000000000000c124de2fa00d74100c15b71fd271e4fe0000000000000000000b93a6cdfa0d838f00bb6149c83e0aab300cd19fce501dfac900c7b4673ba9c6e6700cb6f7946c5a8cd200c710c361c3e0d1f00c99a068af15ab1f00c50b6ed575ce53000c771d66072572b400c17fe937e9bf27b00c3a069babb39eb800bd04095c63cee7d00b9f328bee03938200b151062d0f08b810000000000000000000c506ba552c46e5800c50f3fd683443580000000000000000000c1352df022a3dc900c16c08b1b34c1da0000000000000000040b992c9c771ec8ef00bb80bd95745f9ff00cfe2f20e756582e00c7c1f83f9a80b1400cf3aad221292a4700c719960c718423100cd5f1d4a4add62200c515307f0026b7b00cb3cb34b66e995000c190acf2b51e0ef00c7649589df0381100bd144694dc8b60500bdab710c3391ff800b184d1f4527b7ab⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1246,96642,0xc116bc093b4230f000000000000000000000000000000000000bd621442681e362000000000000000000000000000000000000b5ee1d2e2258c7a00c934357ce8348d400c3da7d5a7247c1700c78d4a179efacd600c3258ef1deaa34100c5b80d5701a04c400c11e168447a675200c38e96068cbf53800bd98297a9966f4100bfcf9b6c51aa31b00b7f1eba41fcf1b800b70ca3860d22f0d00ad448a4c0bbe2f5000000000000000000000000000000000000c12b3cc1f87e3c5000000000000000000000000000000000000bd86ccee5153897000000000000000000000000000000000000b751c6cbde906eb00cd07ed2d8df7c0600c3f67ad8161daa700cb54354a6a2b54b00c337ff152e6c18200c978d3ac596c7c500c132c2fe03e05e100c75551886bd676400bdbde9868aba61000c38cff5fa98e75a00b9234da78f511e600b9cc154ee51f87500adc8d39788c34f7⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1413,97111,0xc91b91e34ac392e00c1163ea2373f08600c76bb2f775e5bc100bf58fd62340fb1e00c58fec94f1f898800bd521e0f9854c4800c3642035afa511a00b9dc1657ae92eed00bf88c23cf88ade200b50d91d4d2b8fef00b5b85ec27d9ddfd00a9a790d7a976b82⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨825,117844,0xbb479f0cb2dc38800bb54af445feeb1000bb5d43a74a7921700b7335931d927b0800b76c0135b8716dd00b78c496658989ce40ade66b89ed372a300b12e26b4c5b6ec800b19a699b17d441000c57df8a21275e4c00bfbf3d0541aef0b00c393c933467e9d800bdc43b5c696a99100c16a9f7358bbc2600bb631c096cecbb700bf0724ea575f8bb00b7a0c58ef274dd400b9d2f77ae97956600b1dcab5ae806b8800b10070a57fd7d7100a5fab0c6f163cc7⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨289,115044,0xb754bb170cdc61200b7614a622505c910000000000000000000b358097aa41518b00b39678a801070190000000000000000000ab443d52191f60700ad6e496db515c4500c170fa06dd88d6700bbac1d72008dac700bf8f8e7e13208bb00b9bc4d41ed09bb300bd729900ca7a25f00b76a10f2b1b42c800bb1b3cf88fe436500b3c02a8f16dfe5700b7196660fa9331100af10b266ff4414e00ad0f18815673d0600a3146f2ecc5443b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨318,113266,0xb374d77e00e3ea8000000000000000000000000000000000000af9f8dbff5c1849000000000000000000000000000000000000a7e606b87d2dbe000bd751cb0d0df33900b7b0d413436198800bb9b0a22ec7413d00b5ca0016f46415600b98638691c564fa00b37f32ff582130200b732484f92b034800afdde16fd7fd60400b33881ae82b63bb00a9f7ee5bd4d7dbf00a925be1cbd76ebc009dfc59c13570a54⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨350,112482,0xb98940730397dba00b3c615169c79cff00b7b3ca8b8ca9ad700b1e32863fb94f8c00b59eba76e27b4cc00af9368f6a72646400b340903cf9177cd00abda63d37f49a2600af312ff9b75253600a56a7f0fe52e50800a51393055dd9ee00099795a411db22c8⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨317,113290,0xab7af0f970c797600ab893765bec880200ab9297849ac1e2f00a75c55e2666db8600a79f6acbcd6429c00a7c5a3afd9ea962409db8bc9b27ab44d00a13325c478be7f000a1a35c5fcf86ac200b5a401fdf6f901100afdf7b07b4d2cec00b3cc4087d90c40100adf6c249a936d3900b1ac15d5ff176ae00ab98fab43bdb88600af3bbbc1541c5a400a7dde4d3e819e1900ab0a307f0c3d27f00a1e8094bf46101e009fe3aedbb5a94bf0095e78daaad0a535⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨267,114368,0xa789e04c43793a100a79815bea7026bf0000000000000000000a37a252ca12f34800a3c2d1e8fc5ac5500000000000000000009b45e8d03bc9383009d79165920a111b00b1b70e4d5ea985e00abef70d49adac6200afdd1ad1808ddbc00ab01bef101317ec00adba10153ee27bc00a7a2011d673ca6a00ab4bc245ec119d300a3f3652bcdd76e800a737b8eea702329009f18cc29832d4f7009d1eced7aa79e41009319bd324100f9b⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨290,114660,0xa3a87315f881aa20000000000000000000000000000000000009fc212385fa649600000000000000000000000000000000000097f5ee66e1d4c7d00adc9f98ee4b9ec500a9007873124e6a100abf1502a4e9e28400a70b169fe5f04f400a9ceebf09f2361300a3b44ca3103947700a7605b69a4ede5a00a104be21774e63400a35717d9a197762009b05a475f984e8600993e2fbe6f4717d008f0835f53535257⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨319,114824,0xa9e2b95823f005100a50c4dc45ee090e00a905a43a26e0aa800a316e45d103c87000a5e540c07b58b55009fc44eb223b8bea00a36b85af04df252009bff914830aec32009f4e4bdde5e5eec00957b0f4f2895f5c00952d9f7f2044e3100898cc0ec45d1bba⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨277,115898,0x9ba4159c55091cc009bb416fca81c2c5009bbe9a06c743189009777ed474b3cc6c0097c0440482b81af0097e97bbe164bf94408dddc0e006ea09b0091456705629a41b0091babe39f22710500a5fdec018f217f900a1182b2441a534b00a510ea3a552ec7e009f1eb5f4976af7900a1eec7b97274cba009bc5c369e7b8123009f6300ce4dc38fa009901d1be908e596009b23b10226d8541009301473c293d2fb00910c4d229fe16d5008707a5986409fac⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨229,116882,0x97b2dcac6ff926f0097c2aeab25313a100000000000000000009398ead566b74d00093e74f9cf281d6100000000000000000008b65d9c7fd04b2f008d93cfafbc0815e00a30755ee8e1727a009d1e6cbc0d5deaa00a117f57c25f1b5d009b23726590a255b009dfb1f4140a0b3b0097cdba85f242c01009b741870df2e9ba00950dda9cfa47ace0097568f416413b41008f2ac5cb261780c008d4201c6c425e4b008333e0ae02a75fc⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨255,116954,0x93d457163d803290000000000000000000000000000000000008fe8767536f4fbc0000000000000000000000000000000000008914e4419f4bb63009f10497aee739a000992676729097030009d21e864364b52800972ca404dfd5b14009b0892f55a608d80093e179d3765bf3400978b3fa837205b800911ac62f51031d500937adaf6a788349008b1a2d56508748e0089670fd60933d0f007f23fbcc3d34d2e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116900,0x9b1d8800a577b9d009532f7d281b5d8c00993019fe5446fca00933985a347cb4db00971530c24f27f3f008ff4058f27f8fc6009398e2d5525944e008d1725222e23079008f74244598d95300085a34b01132286100854a55f56fd85c30079ae807bbf18b6d⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117538,0x8bd863485e7ce65008be953c1aeb5dd3008bf4a1b383e5abf0087aebb95acf96330087fae080abf4791008912f6204068201007f2a3abc83e4c1f008186b1c8491bdb00081ffbae9dbca65100972a953d941676c009140466d70a47d500953b4925086196f008f4361a937b74db00931aab0b21da755008bfc1e297a6929c008f92829811a2d650089207cd077b0df7008b4daf78fd280240083263f8b968750a008123e39922be07400772d5bd5e5ed840⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117857,0x87e14ee820e392b0087f26e7706d37e1000000000000000000083c6a5b357516f700850db126aae375000000000000000000007b396650ea65b65007db4497d76ea26400932bb91cc27deca008d409bb857dd7d200913bbe810eb36d0008b435cfe6c38c92008f1c0e3a4509ef50087fe39104aa77e4008b9ec2a2e4ebeab0085298972933486a00877d1b7cb11dfe9007f43da314711ddb007bb47171770fe45006d219567424c24a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117554,0x83f065840ee316f0000000000000000000000000000000000007ff8d3b8eb07c4000000000000000000000000000000000000077458fd7dab8a04008f284638b8a056d00893cdd5a3448538008d39365353889ab0087412c765a58a96008b1bcc2817f24a70083fe68a0079f49b0087a3645a9423f1800812635ecbd0903e008385c6883389a51007b020b73a142eda0071f1df3a50a98c30063ee947773425d3⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117498,0x8b25fc0c500b0e900853a77ef32d957100893664b8a46a9cb00833de8c0f4940dc0087170eb260172cf007ff149f5447c8ac00838fed6617869d8007d051726be64fe2007f4b9167b337aa200737b83c203c8c7c00690801aebf8b07e00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118925,0x7b9055f17b4faa8007ba754013e0225a007bb458b645ec3ef007713bcd9c11525600776cb1dc8034c950077987d7105c41370069d4f1b5f434b7f006f1eb9619dd975d006f888488c1a83ee00871e8f13346fc56008130efd3a6856e30085290defe2d556d007f2ce8c553416ca008300620fc04ba04007bbd378d118b9b3007f50a79bcf35bd60077b42860b2574fe0079a64fa4ef1b94a006fc70feba71f99b0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,121187,0x775fd3675136384007773006f46be9ae000000000000000000071cbf5e92ce724b007338c6a638995d6000000000000000000065613a881f2c9cb006b27a93615ae090008308b669bf1e2ae007d1764b440cf7f100810cb9dc274ad01007b0d3fb87fce03b007dc3a26972aa99600777fb3fb5b8d19e007b236902fbbfa5e00736bc3fc5492ac1007590c2a72521163006bd53ef42a6fa460000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122893,0x7337f24e5563daa0000000000000000000000000000000000006dc0d940ccb82d3000000000000000000000000000000000000616c3d03b56653f007dd4e97ffb419d20077ebe4d2c160b23007bd545adff07cf60075d2d6930d174df00798436724aba2c9007345d2a8e5e77ac0075f138647f6e92f006f288c5bee3046000716ae8cea5b29ce00676174b6e57f0e20000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,124149,0x7993afac9f191990073a5937c6483b7c00778f6bcbabc004500718aeb0e03700b7007544d91c6fac1a5006f0c6bc147df9bc0071936d07373cde40069ae8f7507c2f03006d1659c75327f3e005db370462eb698b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2355941753343197757554712324654361309991425100498981071420843

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N33
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
