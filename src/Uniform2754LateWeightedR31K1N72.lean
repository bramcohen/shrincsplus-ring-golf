import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N72

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,72,31⟩
def factors := Factors.ofNum 4253 5065 4402

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d33e2603b32053600d33e2603b32053600d33e2603b32053600d53e2603b32053600d53e2603b32053600d53e2603b32053600d73e2603b32053600d73e2603b32053600d73e2603b32053600cf8daf849fe868300cf3e2603b32053600d18daf849fe868300d13e2603b32053600d38daf849fe868300d33e2603b32053600d58daf849fe868300d53e2603b32053600d78daf849fe868300d73e2603b32053600d98daf849fe868300d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨41,65538,0xd5d72243c34fa5e00d5d7e0a737bbbf80000000000000000000d731265772c192700d733ba6377b84b90000000000000000000d754dc8cbabea5900d768ac623784e8a00d91255b045eeb4400d50a95302be30b200d96e30af2e9837100d563fd467adccfa00d9e85d5cd09376900d5d8625d14f1e2a00db44f13cc8d7b7200d7355d3b0d561fb00dba918db6e9208200d774cc63639e78d00dbcae9c40d8d69d00d325ba35dbdd7490000000000000000000d71e3184aa5309800d71ea73b98267fb0000000000000000000d772703883aa16400d775a06aa08d6d80000000000000000000d79c2aa6bf78b9000d7b4aa572d93a3400d5721b8175fe47d00d544134ba1d1c2e00d5edfc956d35e8600d5b0aa12348b98f00d749427d2297abd00d71ef76e51d420a00d7b5941712e866100d777a658568068100d91c5c986a6356400d7c3a8aaa0abff900d91fd78c87940be00d338bc884705d94⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨52,65538,0xd73d844d47a9315000000000000000000000000000000000000d71f403003b0313000000000000000000000000000000000000d529b2fa7c4878100db392fbbf997c9c00d71ffce9c5326ee00db55119c9903a9500d737af62f0a01c700db65ad5c7f00ca500d73e7b47c7ab08f00db5d5a2bf17679600d7239831316ef2700db18ea5da5d35d900d55500e4718a35e00d76a9eeed074dd400cfcb249deeab74d000000000000000000000000000000000000d781b5e324e2a2e000000000000000000000000000000000000d75c7ae354f098e000000000000000000000000000000000000d56555b0b7c86a900d7ab92955ed8f2d00d75e1d9730d5c2b00d7d23de8d194d6a00d77ad7f8f1ea8c800d7e9a9f76fd812000d782e74b47ccea200d7df53396a048f600d761d9f64a11cab00d780a0c19400eaf00d59ae239561f85c00d3d92d809d669e400d10d79781198454⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨155,68658,0xd7cda9ebcf4a61400d767ff1582c91ea00d7afba130861ade00d74b034931bffa000d779e5b42101f4200d7133933dfe039400d72a1e9891ef65500d58542dffdecbee00d570322c6ddac8400d353251f0a66b3600d14d826240b970800cbff3b0bd4a167b⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨353,75406,0xd5155c81113dd2500d51a3b1b01bbcce00d51d6dd66c50c5a00d32664f16622cba00d341ea91c85926800d3519912420ce6c00cd319fb583129a900cf5a3e1df2d473400cfc33a35b98a46100db19f3530dac93800d5de4b5c653889300d9db285e60fefb000d58b57bc6a9e20200d97031250c3552e00d51f9ba260624fd00d7f6a87423aeb2a00d35b8c87be26c5e00d7010d2b4e1188d00d101bd4d1ad4edc00d112b358070de0400c76eb6356e8672200d5133d6203e53f500d5181bfbf46339e00d51b4eb75ef832b00d323897d1aec59f00d33f0f1d7d22b4d00d34ebd9df6d675100cd2610d19de7c6c00cf5476ac003f09600cfbd72c3c6f4dc300d787132e86ab78e00d5db034c457ecc300d74ab7928dd802800d58898820973c5400d700f7de4e6abe000d51d7c835309bcd00d56042cdca3b9d200d358b11372f054300d36929d42b79a7c00cffdb328431471700cd6822e61a2d90400c7589c9375c51a1⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨525,80231,0xd1ef95e01d8275b00d1f7db69ef0ff4a0000000000000000000cfe6863b3f4b79400d1083e1e638a6ce0000000000000000000c9f600b3c47098100cbdfd998409277c00d9297be31a9264d00d3ed3b957311d7500d7d61e6744b72c200d37d1ef7c5d1a1d00d75248114edf0c900d1fd92f4ae9ec4100d5a8dd15b4b356a00d1160f78807d49e00d3848b70e07831700cd4bc92be22933500cd01a19045ca76400c3d2fa1b2e2acc90000000000000000000d1e6eb6cd36a59400d1ef246760693350000000000000000000cfdaf8b418f4cd600d1025a08c2c82910000000000000000000c9c8f1fac0f654b00cbc78a8a053f31b00d59e629242a725600d3e61045837aed100d548c2f932442cd00d3774c0046a890d00d3da732dd33ed6400d1f4d363959f1af00d32b41e6533f67c00d11018c7cd43c3800d112a14f065a08300cd3f163304aea4700c960117993c08ef00c379b3fd81ecc27⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨489,83759,0xcf8cb4c43f41097000000000000000000000000000000000000cd720db30c5e475000000000000000000000000000000000000c7bb36d85114d0b00d70beb3a011fadc00d1b520299fcee6600d594a670302d1e400d141c2217b7102200d51320e505e125400cf9240c3aa6c0f500d3411bfeb40154a00cd8d7df1b12c2c000d105e39ac1bc04000c9765e0da0244d700c9487b74952552400bff849617d4c5f2000000000000000000000000000000000000cf80040a8c7acb1000000000000000000000000000000000000cd61a6623071ae5000000000000000000000000000000000000c7820cea250d51f00d3764c22df3c0ac00d1aa4a6e2f7380500d31bf348b882e9f00d139117a37262d100d1835cd04cb47f200cf857c1191e010600cfc6838adea778100cd7cb659175046400cd74acd7e9d43c400c956a869eea392300c5c3ecbb5e1a71800bf89f0ed1608df2⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨405,86862,0xd12c93d5853854c00cf4bd8e6cf07b1f00cfb6fc77f0acfe100cdd1f66a571142e00cf1c7509bd6fc3600cd0eb15ee62292900cd36bfef45fb81c00c9d85322f81bd7a00c9c4772a1e5e32000c53c6e048aeb7e200c311048eb19736a00bb64b1a5e8c8019⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨273,89918,0xc94372aa855ad8700c94d06d3adb07fd00c9535155ff4356c00c5afaf3a68fb44400c5f279614142a5000c70c43d6351db668ebf189d4aa4cb12200c136114d56b40ef00c1980549dbe769b00d127e6b9975e2c100cbd52f5b141c4a200cf9bba75899716200cb3b37a1ee26f2900cdf409a5914656f00c9579a90a14247d00cbf10157d03d2c800c71856e44f38ff400c93502c3205b95a00c1d3f8003a5c0a500c13aa6dbd2e3f4e00b914b10a29de49500c944404265ecac700c94dd46b8e4253e00c9541eeddfd52ae00c5b130ed32e4e6400c5f3fb140b2c47100c70d04af9a128758ebf1d56e9c2c2efa00c137a5fe2b4ee4500c19999fab0823f200cf77bf0100a237c00cbd62dad88028de00cf06faddc1c46b200cb3be474edcb9c900cd40f6b0888cf5200c958682881d41be00cb421a5922eaa8900c71917bdb42dd0500c798d8983ee649a00c1d58cb10ef6dfc00bf9cc30393291d800b9174a34688e207⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨385,92163,0xc595855510d7eb000c5a0a79c14b4dd50000000000000000000c31b7f722abe40700c3431430ed6b0050000000000000000000bbee3ba4a99dc2900bdbf3396b85a06300cd83031d0388d7800c92fc555cfc6e4600cd06ebd89ac56f300c78e603426b253f00cb386fa9a0bf54300c5a8668d44848a600c93629a0317f36b00c35d6b611cd490100c5a211a954add7700bf3415c93ab939900bdcc899634d466c00b5863fd6c0203720000000000000000000c5a08e2ce90f67100c5abb53508a3eb90000000000000000000c3256f7f9a0d04d00c34d13b454899b50000000000000000000bd0a92ca186c5ad00bdd5519c21fe85e00cfb0ca534a1bdf600c9371ddef199d6000cf26056e51d419900c7980e8aa080b5f00cd5d649ee94af5c00c5b377636da041600cb5ad9bcac5a0ae00c36774b41999f1200c7d38550243a07900bf3f4af0c744d1b00c101819e40a213400b57bbbe9bca8f80⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨790,92951,0xc30372d4d0483a4000000000000000000000000000000000000bf897ac7bb90374000000000000000000000000000000000000b9b4406a0564af200c9e7486e26c046100c57d20daafb6d0500c948df2a4725fc300c3f124f46af43f900c785f98c563ff2000c308dabda06845300c585daa5c55491200bfb451b8e80fe6e00c30bd1a7000f8f300bb624b1460b866800bb2c44afbe0dded00b1a6e56068ce278000000000000000000000000000000000000c3123c3f78ccdf0000000000000000000000000000000000000bfa70722d1a6ef7000000000000000000000000000000000000b9fe7067f3b48f900cd1075fbb722da100c58f7c3db86ddd500cb6fc5cfff6072600c5050d8e1421aeb00c9b41a78f7d3b2600c317bb5aab507fa00c7b3f7eab113f9c00bfd26a9a3fe729800c52b7f8b890966500bb8ab8c32bb71d300bd4fc92fa7c0f2e00b314a42914ad342⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨869,93146,0xc9541ec8c6a461e00c3002efd45127e300c7ca1069012610900c14f146bdf338fe00c70e782eb676def00bf66e8c544ed9d000c50b027c392e19c00bd2553e89c721af00c16008b7a3a310c00b7c56ddfab1a07a00b9773cf96dbdddb00af3e26d140ebb3a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨536,98051,0xbbe0a47bddb6cea00bbeedc29c34d5ac00bbf83299b2f43cc00b93d56c95dc80cf00b96a0edcdabadb100b98389d1ff869ca00b1ef513a9e19e3900b3e8eb3e12203f500b53d54a322a7b8800c52805762e7d32500bf980877e5a7a3300c37abdbe10b58ec00bdf878cad0c1ec500c1a93ea814f9ea300bbfe8f30746134400bf8f78e81b9932600b993b50e278a00e00bbf92331e55203200b569eda98cf818a00b52bf37db1572f600abe3349f075f349⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨333,98964,0xb93ce9a13e11a1100b9452e9359f37490000000000000000000b5bb0ea615aa11600b5f254540f67be90000000000000000000af95c8e22dc01b000b16265efc10449400c1876f47fe8075300bd0946d84ca61ae00bff11e02ddff02200bb461bc868f305700bf16ece033d860000b94aef50666a59300bd0aa3e0f67d03300b70b8561b65715600b967cdacd2e905600b1e2b32705294bc00b1a16840166c65600a9334dba5a4c4b1⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨389,99105,0xb5ac93f05b2d637000000000000000000000000000000000000b33f5f9e8be5246000000000000000000000000000000000000ad6298f3727a05c00bf030f7c118937200b95c1bcb452973000bd4902a08b8340b00b7ac79636e13a7400bb726cb2e557e3000b5b4db1161a5f2a00b963c8c4ffc631c00b35e7c15222bdd500b5de336d273dd7d00af19e47ab15a87600af0ce214350baf300a5687a901579dc4⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨461,99479,0xbb5b451d16ce24500b5cd90665a6c41e00b9b6da276c0466b00b51a6a06479cce500b7e99352b92d2bc00b31c248cda2296200b5cbd0e8bfd2f3300afb3472bba00b9200b323bc57888751c00ab2bc51ec55e0d100ab4060130067e2100a1802111f00dfdc⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨336,100739,0xaf518e7a7ee376600af5b9c7ad5762f500af623702a0b58ae00aba9166a2c14cdb00abe6a3798aaa64d00ad04dad0f9678ca8ea52d59ed346775b00a73250d5469135f00a78f1c971c95c4e00b7d11b1708248ac00b3301be65a47e5800b72165c45994ce100b16d97f12f0423e00b53b7a94f833d8000af66b6c1e0afa2c00b31e1390082c8b200ad0ffb6cc0cb31300af56b8bee7c1e6700a7c7e74fb6852e500a78016795c2ea6f009f215ae009589d5⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨305,101747,0xabb62d78b8b2aba00abc1d1c0af06c8d0000000000000000000a924cb3a3343b1700a94a5cf8b69d2f80000000000000000000a300beefbac5c3400a3c16c0beb75a3400b52ec7ee2f6cc5000af872497dc5062d00b375b0cc89fa0c200add2de58ad1d9ea00b196521c92089e900abc9eb4e53b12cc00af768e267bf50ed00a96354c8b83304700abe335ebd8411e100a531eeb1ccca07900a50fca1ee36a509009b82e219c70b499⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨362,101933,0xa924c09dea66fc4000000000000000000000000000000000000a5a4a7637e833db0000000000000000000000000000000000009fc8b6bc2e636aa00b18b097ea2726b500abfa30fd160dbd900afe77bf7a64879f00ab2e79f49fb3bd400af0a177c2c7be5600a92a84344a2bb2700abee9b93812748a00a5ce85a768b28c000a9412cd59f08bc000a169409c7bb712400a166c7e5bcab8860097cf3295ccc5361⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨431,102194,0xaf0559b2cfac61800a94ba1e03d0b4c100ad4173d3fa0c96f00a78ad86560a126a00ab5cbee303ed50300a582119677091e100a93e8f78d1c253e00a31f94d2e62385800a58a42f462e251f009d868c187a62fda009db2efe8b4b62fb0093fab7ea0cb12c2⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨306,103263,0xa1cb76975ac230300a1d91fec1b01d8300a1e218de8a124d4009f1c1e33e375c69009f44c8a50a8b3d3009f5bf45f5d560818e9798259b0162d520099966605783ad85009b07a5c8b22746d00ab5b6614d2fbd5a00a5b26e1fd92f05700a9a5db0162926f800a3fd9c61cbaa7dc00a7c0de6e49f7c6700a1e835c38f6218800a58dee9ec93a31b009f6aa86f2de3c6500a1d4d5dc8cd3ebf009b2ca47958af5fc009b0c7d834b5499e00918724b1289a17e⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨281,104050,0x9f2c3744a9446f0009f34225f1322eb800000000000000000009b8bc94cffe204f009bbdb0fbde6e1f900000000000000000009560fde06d494fc00972efe82b7a4fe100a7c36d8b024f60b00a3174ec2be2e94a00a7108b76923ab6600a1463d1ec34c10700a52235ffa25eb9f009f39a4b5703e1ca00a306888b6fb061b009bded9808cbedd5009f4e17aef5c06f60097998062d4aed6f009780caa6cdae3b6008f09b0628e3cef5⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨336,104038,0x9b94cb9fa8006c2000000000000000000000000000000000000991f7855473acb2000000000000000000000000000000000000933ce6f6597612000a5275d02d84dbf6009f6b07fe892009d00a3655177a88b9f3009da97b2678650a200a17ee8db45bee97009b9cabb8a843f8c009f5e1bf40f8448900993b73bfca931cc009bc1ba4781092200093ece5faea31519009501c1fc8480a0e008b43a22f11b1e41⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104150,0xa189208de4f6417009bdf1338add9866009fdabfbd1be6d5d009b18236bd0d5f65009dfa7da482c566800990dbd0e856874f009bc82a8a5f502c500958dcf9bbbfbd83009918392b86c4f1d009110e7ca8e4454200913c9370167b0eb00874e927db09fc93⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104789,0x9547e7d04c87ee10095510b23d7d19c40095572449ef5a09900919b09cf39e89ee0091d14b8915a5cd60091eff7af4409743008b269fe03df38a8008d308ca48754cfe008d7f53f3517b221009f036fd54b0adf500993b63700d9bc1f009d36aee94576b0d00976d0499175b6d8009b46fb8b261691c00955b2e2164571a300991fc0764aac9f30093019f30760cd65009554a8045ad1fb9008db14af904b24d4008d766a66a730a7f00850146f27582172⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104990,0x919d16568a585460091a7f563c6c821900000000000000000008f0d8e91d2dc767008f2fb783c3d59fa000000000000000000087815d517679d8800898501dabaa00e1009b42a2c5b76f6310095874049ad5714d00998187a3e3e73040093c45e88a5ea4e4009796ca65a4445010091af66cfd8878a200956caffd8aac2a3008f460d8cb2262e00091c99de87ab99e8008b0bdb66142589a008966e985e89387f007d35c5eedea3655⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104836,0x8df8eea782fb7ae0000000000000000000000000000000000008b544d8ce537adc00000000000000000000000000000000000083b59659d9ab1fa009781ca4b5da0ba70091d39103a6fbef40095cdaef5e491b0500910ed7a5f9b761a0093e7a13e6efbc7d008f01b5d1ab80ba70091b3764d7d89e63008b7a232701ee414008f0670eb63fb7c30085e1da3a4fafda20081cafbab8269f940075e40838a90f403⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105351,0x93c999b92aad7e2008f14b65ddb88d4000930f59aaf94d7b6008d3cc88fb237668009118a5018d5a861008b23df6add2d8e9008ddc388e545247e0087816930f7e9b620089efb2443681e0200810293593c7670b0079d4db3d833855300000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107508,0x870e6ccca23357400871beb7e386794f0087238f8d44882060081d69a614520aed00832cf57a74d5e1400834d48838be21ad00773f81bc85a8184007b86b573e704c70007d0b6f59e5c0a8100910445f1267d234008b3820c1d55eb94008f2c4661102415c00895957a86a0b442008d26dec0b5eff84008728c45edf772a40089c62ed01d114e2008361b4485ad1418008574ba992617a45007d360c6cb316bf00000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110366,0x830917eeaf3260e0083154617726073d00000000000000000007dc4dbf5a55913a007f22327e190674b000000000000000000071e155051a0b741007792e2ff4e04d48008d119fc941c47d800874485d37744c69008b32b701b38d54a00855bbb9498ba1dc008922a93c047803400831d5bf13c9ba950085b477bee3d486d007f4982bd78540e400818343723ec8ce200793fb65d546f5150000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,112333,0x7f04670a6e3bbfb00000000000000000000000000000000000079e5c93ae3c672b0000000000000000000000000000000000006df055aa8b0a37d00890f893cc75dc2500833f9f08fe71c6000872b0bb58ff074c00815035fbdfc4e890085163a9e96fa7dd007f0df4ee68a012600819d6b58ab398b1007b2d0bc7b380e1a007d78030d6d776040073e1a44dae823270000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,113656,0x85043fe74dd5842007f30cb2a2e06a0700831ae0ca3664194007d3be03dc05cb12008102047883526ce0079ecb1310eba9cc007d70e8f17caa6400075e8bb56107f25500792d6a1bba815d6006b28ada7074ba520000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 872274351519368424387081341796046283340948917773239165848708313

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N72
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
