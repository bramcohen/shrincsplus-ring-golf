import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N68

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,68,30⟩
def factors := Factors.ofNum 4261 5115 4417

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d3414a05c20924700d3414a05c2092470000000000000000000d5414a05c20924700d5414a05c2092470000000000000000000d7414a05c20924700d7414a05c20924700cf919c87328b6d800cf414a05c20924700d1919c87328b6d800d1414a05c20924700d3919c87328b6d800d3414a05c20924700d5919c87328b6d800d5414a05c20924700d7919c87328b6d800d7414a05c20924700d9919c87328b6d800d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨45,65538,0xd5d573b1ce2c8e8000000000000000000000000000000000000d73202a51ad2d18000000000000000000000000000000000000d765f9588b5f36b00d910f6c831cb84300d509414173025f500d96c5a3600c0eb400d562350b946db2b00d9e5dd711e9956600d5d5f567ab62b1b00db432cd30ec18e300d733a57cb070a5900dba654c38bd452c00d7721959b778c6e00dbc58fc0c119fb400d310b080e58948c000000000000000000000000000000000000d72044649fcac40000000000000000000000000000000000000d777916fee2a06d000000000000000000000000000000000000d7b622d7dac67b300d573e4afc16a1df00d545f3cdf815b9a00d5f05c0643a8bc000d5b32871f1cde3300d74aceb16dd996500d720956205a209800d7b77d97494226800d7799c7a85d08ea00d91d48e6598af4600d7c5470f5188a7500d91f09c7ceb545b00d324624f693dc30⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨135,65538,0xd79ef5f1f06f64800d7565074985f1b500d7c3fab547080fc00d771fa29197441900d7d9c4f7643bb5700d778eefa4fa235d00d7ce1081aaab8f300d756d8d90e533f500d76ea3b3a4edfcf00d5833a17127d99900d39ad31c745012500cfc1a68060eac47⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨419,68833,0xd5f940dc3585cf300d5ffec260c69fdb00d70226b9320265500d537c5d454f692900d550035c144579200d55dd32fa8abe6000cf9f978747a20f100d1aca66c8024dfa00d312426c2eefd6e00db8abc3e0091ba500d759c3ff1a354cb00db6e193f6ac850400d73bf92197452f900db3c6e5e152b86700d703a4b09d4d4c800d9e78bd74b9a66a00d56696e515d91ca00d9205e563a66a5f00d336f098605c2cb00d3b010599a6d1b600c9c82a557f38d5400d5f5b6d4dfa95ad00d5fc621eb68d89600d70061b587142b200d5351152cb38cbf00d54d4eda8a87b2800d55b1eae1eee1f700cf92be3d7909f0600d1a639c798d8d0400d30f0c19bb49cf200d912bfb12f204f700d7578e0986535ec00d7ff1a694d2f6db00d739eca501cae8c00d7baee0e0bc7c7200d701dfacf25f12500d75674e6a367f8800d563e2638c1b56100d5954be0a5d652400d333ba45ecb624e00d11894ac38d8b1600c9ab104c5eb03d2⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨636,75890,0xd500950c2f3375900d50423a5e569e070000000000000000000d313d831fab0d6a00d3286d5448fa2ab0000000000000000000cd323c121ad48fa00cf20e53cf55313600db070f0df8c9f5500d5bd41746e89bd900d9b845e1f16814500d56d44105dd3c1800d9520f208c1e39700d506972ea1c88cf00d7c77d9c4b5ba4100d335eea5094397e00d5c24c9766ee3b100cf8ceb96048116900cf316dbee9032c900c714389a7be551e0000000000000000000d3f8ec1e1c2c26800d3fffed7b28509f0000000000000000000d30df2b06bd5c7900d3226c105aa57580000000000000000000cd19584bd88d17700cf13760fccbdd3300d770a126a25589300d5b7397f98a6b2600d735a0b8011639700d56813c833420e000d5dcd14a509ce8b00d5026f6306a50a500d54290934f7f0e800d32fdbc3a7dfab800d33faad13e4db8c00cf7ee164ff63ef700cba23d6f5e119fb00c5b86c4180528c4⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨495,81030,0xd1b4f1d8d78a7c5000000000000000000000000000000000000cfab35d66c32977000000000000000000000000000000000000cb042af7d6f097900d90d71aa1a8e60d00d3bd37eb9dc640a00d7a4e3c0e38e92c00d3536810b44193600d729181a99e3e2b00d1ba666f92e88a800d568554a298b07000cfc80548b0ca23200d3311b3968038ad00cbba3a25824088400cb788a5a7958de200c31c258c65d9147000000000000000000000000000000000000d1a7f8eb3731c96000000000000000000000000000000000000cf99ba0f6f8a2a3000000000000000000000000000000000000c9c8693cec82df300d57b451ad39c8c300d3b2ea4fea09ced00d52985cc22be6d700d34adc42d0d243400d3a5678fb1943b700d1ad5ace3fea3f700d300e9c0cae61eb00cfb628c88a1241300cfb53080bc8a9ee00cb96cd72e5ab13c00c9046c5f379e2d800c1bf008618e5b7b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨412,85233,0xd34696ff320280e00d16912c526df00200d1e5fe0acaf1cfd00d10291e3379cf8f00d1416ff650c775800cf33755f9db26db00cf66238db5c4cac00cd1267af6d8a8fb00cd08836401da76f00c76f201ca682eec00c530d012d39c23f00bd89b15bcca3105⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨281,89000,0xcb733d4cd73b9aa00cb7e1e83bd47dfb00cb8543c387e709400c7f103adcb51cb900c91f4f4c76f23bf00c9356b3f8d49fed86c13581d43d07d8000c360bcd8a51c29400c3d2624b2b25f4000d34adf3727019a300cf0767064464c9c00d1d10ffafd320d300cd65a2adbd508b100d11d62de205a76400cb8a2204ddeb6ab00cf1e10dc2c147fd00c94372d96aa50f500cb63c8485bb751a00c50bf7dcde9993100c3583614f8397aa00bb2892da2e970ba00cb74283f03c554500cb7f0975e9d199600cb862eb5b470c2f00c7f2c09a1fc69f000c9202dc2a12ca5c00c93649b5b78468b86c13afe517292af500c3628ee2effecfd00c3d4345576089a800d1a624627f5f65c00cf07f50b8c2973500d12a71cacf2bc1d00cd6665ef9fda0ce00cf701e65de0324500cb8b0cf70a7524600cd749c765e7e53400c944514f94df79200c9d953d9a4c1ad700c50ce0e2040ae6600c1c5bad7cbd9ed700bb2b734fca272e5⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨390,91727,0xc7d03d18fc796ff00c7dcf95b33e54870000000000000000000c542ef54ef9176200c570bdf7e309d670000000000000000000bf0d91b11c76a5000bff358db2c0682d00cfb70dc07d73d2f00cb5947fcf61092800cf2b8d3988ab10600c9c6b56cf35ad6f00cd653a58d90ccb700c7e5d531932225d00cb62f84c2be13a800c58f3b518addbfe00c7dbd2f91eb3d0300c15b086a9db444000bfefc2b8cb302f100b799da1469e83d50000000000000000000c7d228b49200a8500c7deea65a9a2adf0000000000000000000c544304155946ae00c57210ba01e39f60000000000000000000bf0a41338e69a9d00bff3f555130fee100cf18ae13e35377f00cb5abaf1e90151800cd814f1d1144f5400c9c8961bcfb819e00cbcd78ed12bb29000c7e7c9efa1092f300c9ce00217d85e2600c5909964e80c35900c739439d34eae3700c15b8294b85b6d100bf493efc041d99400b778722cb6f7532⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨471,92847,0xc526a6649f25b81000000000000000000000000000000000000c1bad71e3cf1106000000000000000000000000000000000000bbd5a526d4623dd00cd1506dd6c5b72200c7b1902600a796200cb762cc44f4155400c71adc1a703bff300c9bb65a7b8c7f6d00c52cd62536973c500c7b9c05a5b157e900c1ec2800d21e3d700c52c66af188841500bd85db734e43f8a00bd3c03bb3e8bb1400b3db00b408872cf000000000000000000000000000000000000c52e658d9c6fa8a000000000000000000000000000000000000c1c83eec3597843000000000000000000000000000000000000bbeaf957cf80cd900cf377c70074df2400c7bc506d451c52600cda4b7e5da7d1dd00c721d4f03adceae00cbf28d14cdac16300c5349a41d90b22f00c9f0b35f9859f3000c1f9acf0502fafd00c751c494f03d74100bd926c8322bfcfe00bf6352d2111b61800b3cc849fe3357c9⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨952,93241,0xcb82d0b798bce7400c51957a7df5ac0e00cb04083dc49ddbb00c36dd644082c1a500c93202a8822953a00c18322b7b9812d200c72c168fc9955c700bf342463a09b14600c386077b3d3998a00b9b5996167e9b7800bb96bd52c1370a300b122ed32c5dce86⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨598,98683,0xbdf7570010bcb5400bf03618f08862cb00bf0872105ed423700bb3fbca1d22c89e00bb6ee42c78c994000bb89c25f997320000b3d172596c003df00b5d4baaafb2719500b730d2ef30b220800c73f623a76ce2dd00c1b823e12e551de00c595500dd15c36300c10d751193082a200c3c10b4f376393c00bf0be55d40f19b000c19caa12443b28f00bb9acf0847130b300bdf35cd056065b100b75bf2188c9042d00b716234de7b1ae400adb8ff94b00876d⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨328,99790,0xbb41419b900610900bb4a0491f15caf40000000000000000000b7b18bb6207667100b7eaa2806bc6cbd0000000000000000000b1781eaefd8fa6200b34ecbefef8be5300c39ad6c7e56566900bf15bc8ae5c543a00c3024c9eb08351a00bd518ab4a32c38900c11d9c4ae5a10e500bb501dbee297d6c00bf0b582c518072600b9084b76d2c4c6700bb5d23503d279bb00b3ca79604c8ef2100b37c3ea8817034100ab11932d4eeb08d⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨384,99954,0xb7a673046f0d926000000000000000000000000000000000000b5325f1b572f805000000000000000000000000000000000000af443aa5a8baeed00c10772bd975295a00bb6123a0f86a61e00bf4b52c7e2f9b9700b9adea09a13f25d00bd70050bcb8577c00b7aefdb9864490e00bb5b533e9732f0600b551e49899a318100b7c77255119d14800b1069ead737f17f00afdf20eb1cef66100a73aa2ebfae4630⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨460,100228,0xbd56c945669539900b7c6bd516ce57fe00bbad8a1d0763c6800b713a2fbfe0413e00b9d9be7d402a53800b5116514d0c58cc00b7b668e2cc0ebbb00b19a229371df93f00b5100e6dd9ca33b00ad0ecd0f4ed152400ad1766a9da3014200a3455b36fe92d66⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨329,101385,0xb13cd8d0dab62fe00b146857419ef3e800b14ce009cee98f900ad85f1e992e450200adbff0cc44aac9600ade0fc59ca3fc5786a70834627b71c2800a90f8b7bc3b522000a9635f8beef833000b9bf3069dcd880e00b523f96d271781500b914379d9f684a900b35c209037dbce900b72a07f2f4d7a7d00b15134383a3f8e100b50a6d54f878ba900adf5f47ac81726100b1374d942b9c50200a996ad48abe0c4e00a94b39302de20b8009fe3c4f141d81d9⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨299,102326,0xad92623ec20429d00ad9d66c855973260000000000000000000ab06eeb6c18067300ab29e840f45ac390000000000000000000a3bc5faefe2b90f00a587893a787e1c600b71c27189a4201000b16eb7d6e2c2cd400b55c64adaf9a66100afb2765eaadfd5000b37743a5a0cd29e00ada511df7a1228e00b155773328885a900ab4129e85e1883b00adaf5999eaac3bd00a70ca734509cbda00a5cc792bad12692009d3ee51c9b3d139⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨358,102464,0xab07698714c7b7a000000000000000000000000000000000000a7733b57cb1b088000000000000000000000000000000000000a1837992d2cee3b00b36a5172768c89600adcff8f8e6f50fd00b1bc686c3465b9e00ad135b173bfa6c600afe0fb9d00ab77200ab0cc5342d13a8000adb9cbdc5df2f6600a799b7d78f0607d00ab199475607bda600a33637462667c9700a3271608f634897009975a242a35df21⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨428,102680,0xafd508648fffe8100ab297a7e243c07200af1ed7da87303d800a95ff24fe1427b200ad34b0ca15b98c100a75487e5c691ad100ab16c1cb47ffb3900a3f2a40a759f59300a752570d48777d7009f4683c5d5a7354009f5df1c04a9699d00958d50e5c39831c⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨297,103731,0xa38c5c16d00122500a39868e6852fcbf00a3a052ea950f981009fe070949cb0fa500a11379afaa36de100a127903bd14a0ce86994a7f76ea8d34c009b4ce976dd12a8e009bb1fca6b9f08bb00ad3133517813d4500a77d9689a55907a00ab709c6ca4c415d00a5bcd8ac860d4b000a9850b4e710e5d100a3a5b73a3574a1100a754ce18c45928400a1344f8287c219900a388d1446357349009befd87b25cb75c009babd2d8f6cc51c00932e89f8a0ee353⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨275,104506,0x9ffb7af9a5b54ed00a1049f1e7e4141000000000000000000009d47d1765d9875d009d7298444d437e700000000000000000009719799f5b9df340097e76f5eb07c47d00a98443d4d9b2b4200a3e07e80706189a00a7d25b971c0d10b00a316eb31badd18e00a5ecad3227f62ce00a10969235aa349400a3b8aabe5547ee3009d8f0805c6e81a500a1131411d1ea8bc00994c1dc07539be300992cbd501e6db23008f946ba5c968b5e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨332,104479,0x9d4f7aa23ee306400000000000000000000000000000000000099d3f7d9feccbe000000000000000000000000000000000000093efa0385e421f500a5f1777cae4cb0200a131ce9ccc7571f00a52b61275054b57009f64537cf43b97600a33e66c4022f9e9009d5635d3a0582a700a12009c55f578cf009b01ada9ea2dc71009d6b863e362bff3009586887aac347a0009587057c94a5181008be1692be2a485f⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104572,0xa3443f9e4ac4aa7009d8b52ecacb05ec00a185a95f1127a5a009bcbbd2fa63b0ce009f9ca940a5686170099b662450672087009d6fa946e73088000973df45f710ce220099bb2761658bba60091a484269f0ad4d0091d5456ed00b5220087e29de6800026a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105213,0x97049d75bb3822500970c0a6ae1f4cf5009710ff0564336c20093405b1353d519300936bb89599fcf9e0093843c7f2c0fdf0008bb3e322a207c3b008dcc3a678185422008f22cef713bb418009fa349cbd30053c0099fdf32fb521ad7009df39f5c6ab176c00992565cb8fba04d009d04e86ea683cfb00971447214be0af80099c5e9cf0007a6a009393a49a41f241d009706e904f9cb0aa008f494db84bcd9e4008f0e6ab3bc8ff8600856ea3c552782b1⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105423,0x93425e8f447abde00934b12a35b247bc00000000000000000008f9cb26eaf3d31c008fd2ade25ae65640000000000000000000891787748c56872008b21bae7ca55be8009bffcaba7f56493009736743aa6eba74009b3043763ab9038009564e3630ff420800993ea1e4fb329d000935108d8c47a5f200971a8c236a5cb8e008ff5fe07430731f00935c194254f09f9008b91f0aa6311d9f0089fb0a58c0b6091007d99560de0230b3⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105252,0x8f84885426ec90d0000000000000000000000000000000000008d01abf88406a09000000000000000000000000000000000000853a2ae3531a31d00992d22f9671433f00936d272a3360273009766adec3115aef0091a4bf354b5f30c00957838bc766c4f3008f8cce43c4ad6de00934cbf2a3686b79008d1f3f7cef4614f008f8b05000f887b4008764ae71897fc5b00832f56559bb41de007730f7496dd388b⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105717,0x955ff8c983d96a4008fa9fa8f7b3564600939fc040b0a0ecc008de569b409b159c0091ab7b0a7ce2db3008bbbd71c2b4cb8c008f67b942ec9000200892154440074a88008b71447c9cfcef400817287222f73a58007b269ad1cce5bab00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107814,0x879647a6d0d28970087aacd1441569cf0087b66b963965bcf00835c18b2d0720c70083beacc45fad5470083ef34f4f1d014c0077c9d6f69960dbc007d17ef413718616007d7f3915d44812f00918b58a5e83abe8008bda8fd146ea32e008fc69441eeebf13008b057f251e20150008dbc15e22aeed650087be565b2399339008b53459bc79de1e008506eefb0d77988008711406263b0f0a007dbc49536f1468b0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110633,0x838a3beaa039eeb00839ca08b0c71ff400000000000000000007f4ab67db72a6df007faa052ff36705500000000000000000007358dd40f94b454007920a8e8d1e1fd8008d9b1b48cb4276e0087e81e08fcc9300008bcb787fcfed3b70087049696d84319b0089b151e2adc08690083a8d592ec71a48008742d14a4377bd1007fe4c5918aabf62008319baa66e0434c0079ca226090016e30000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,112590,0x7f7f9cb5518f0590000000000000000000000000000000000007b60135345182b10000000000000000000000000000000000006f639cfedef86fd008993ddd6d28122a0083dbee6168fc4600087bb87c1a758f370081f2e961ff6c82d00859ab51e5018372007f8dee821aa46a500832ee50aa981bd6007bb6957d1a45dae007f100ae244cca34007559160f0b3e2230000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,113901,0x857f58257f60c6a007fc17e03894061200839f94b8edb3327007dd057acff8e5a90081796cd84029325007b67eb84edea43c007f0c217b19fc9ae007760f1f8cbd4e320079b2b44f925b808006ba920a36451e0d0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1111333554778862689324341836631842705843933077107259135477824347

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N68
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
