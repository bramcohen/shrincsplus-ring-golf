import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N67

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,67,30⟩
def factors := Factors.ofNum 4263 5128 4421

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d3421b108878dfe00d3421b108878dfe0000000000000000000d5421b108878dfe00d5421b108878dfe0000000000000000000d7421b108878dfe00d7421b108878dfe00cf92a1d4aa9717e00cf421b108878dfe00d192a1d4aa9717e00d1421b108878dfe00d392a1d4aa9717e00d3421b108878dfe00d592a1d4aa9717e00d5421b108878dfe00d792a1d4aa9717e00d7421b108878dfe00d992a1d4aa9717e00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨46,65538,0xd5d4d88bf20073b000000000000000000000000000000000000d73195017a2fbf7000000000000000000000000000000000000d7654dec9d8d89100d9109f04b87255b00d508ec3c5c09b5f00d96be4928e0862a00d561c2f7dc9140100d9e53d8e6c443d300d5d55a41cf3696d00db42bc06f68703000d73337d90fcd93900dba5a51ec44662000d7716dedc9a719300dbc43ef9d27514a00d30b84498abdc58000000000000000000000000000000000000d720b1fef2c71ed000000000000000000000000000000000000d7781615d6b41c4000000000000000000000000000000000000d7b68b5e883d50700d5745ec4095ce6300d546730018b8ec300d5f0fe4e026a70e00d5b3d180ac601c600d74b38beb0a816700d72103310a8042400d7b8017bfd25c8500d77a2274bd8434500d91d8a926e8485f00d7c5b96ffff351600d91ede8ee5c04cb00d31f5c66b073449⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨137,65538,0xd79f057f972d1f600d75664ac8efff3700d7c3f6fd0079b5b00d771fc2706e338700d7d99837b5d412a00d778c86a314ee1c00d7cd90cebdb417000d7565fb87537ef500d76d7a988033a6700d580f944b3663e200d392a321000602e00cfb56b1c1e8bd7e⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨419,68863,0xd5f74327d2dc0bc00d5fdedc2fed34da00d701274e4f7916200d535a91263dbc8c00d54dde09bbaec3300d55ba8fc1c5d72100cf96281d933585f00d1a6a5ba698685000d30ee8cb8dbfb1a00db89f9de50bbb5900d7590cd0565577700db6d3058c00ffe300d73b1e0a863f70a00db3b5c1c3f1e2d400d702a51ea6d499700d9e5211ea8ed81b00d5646998d6a582300d91df3ea15370f700d3336053f030bdb00d3a4740461c5ceb00c9bae3002b2ca2200d5f3ccf0607e9ce00d5fa778b8c75ded00d5fed8652c94bd500d53304bfd87e6d400d54b39b7305167d00d55904a9910016b00cf89a7a10de313300d1a0657c26dd4ba00d30bc8ac6c6b14f00d912ecdfad25ca600d756e2997f6fe3d00d7ff26b1f41b87c00d7391ca276526a500d7ba94a5b9da08900d700ea02eda5e2100d755a917003160300d561c5464b4826c00d59301468afa81f00d3304034cedc20f00d111c9f71ce0fa100c99ea5151e625fd⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨633,75944,0xd3fd0837a59a8b700d5020fb2842e3a50000000000000000000d310c1502d107e300d3253dea132cd2d0000000000000000000cd2a8615356196000cf1bb5a910a241600db05b352da8a59f00d5bad768041ba5c00d9b59ef5032095e00d56aef24e956b6000d94f99cb47812bf00d504812d3b1890f00d7c35479f63f92500d332af8154ab15b00d5bcbbf3e69f5a100cf86c66f8b584c300cf288a9b55a9df400c70b44512df5a9f0000000000000000000d3f500d1f5dfdea00d3fc0dc0274be580000000000000000000d30b0647116259100d31f67c4aaae3540000000000000000000cd12708bff994c700cf0eb470fd90bc900d76fad20a1ebcff00d5b4f402bb8e8da00d73490cbaf2c09200d565df665853c6400d5da97f96d7227b00d50074dd359e7c400d54077b8055eb6400d32cc827db64bef00d33c936d6e423a600cf792e62f7277bb00cb97306ed9c797a00c5ab100c67ce420⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨494,81095,0xd1afc08e98c03fe000000000000000000000000000000000000cfa4d9b7539c24d000000000000000000000000000000000000c9f9f462bac621d00d90b11a0deafbd600d3b927eec8cad6400d7a0c7d16416cb000d34ff412d39a9db00d725cd3f6adaaf600d1b52b9db4f2c1c00d563a975843a40c00cfc16f507aebbfa00d32c21bd7631ba000cbb0cf0a92ae9ae00cb6c52abb2cd23800c3118dfc46c6434000000000000000000000000000000000000d1a32b13469c252000000000000000000000000000000000000cf93eeac336ebfe000000000000000000000000000000000000c9bc65c28711feb00d578e763406120f00d3af227449a71ce00d5276380375a99200d347a65731c5bd500d3a1d49ebfeaf3500d1a883e867695d100d1fc834fbc80b5000cfb0262c8a1b3d400cfaf3bf041fb25400cb8eac88b64cdd400c7f954cf01d0f4900c1af8b8f7039787⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨415,85301,0xd3435c10e713ae000d164b544a7322ea00d1e0b6184900a2800cffe5b59378e26200d13d7d8c3df221300cf2ee95f16801b200cf60faaf7901c3300cd0d88d2eef4f5700cd0396bdc1f29ae00c764bb7a06bbd3f00c52623f8632793f00bd78cc1f5fae266⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨284,89077,0xcb6c2929c80c93500cb76e1302eab5c900cb7deb62a635dfa00c7e527cf50f98b000c918b10cdb93f2300c92e6889dbbb6a284c1299865ef9e8d300c35574e41a4da2300c3c3e2b84b7f60400d345d10b79b8ef300cf03495dccad34800d1c97b29c64eb4500cd5fa12d6a50a0900d1184ae8b3e81d900cb82b735cedbc7600cf183eff438553d00c93c3063f28921700cb5a8b594dd5d5100c503bc0b93f177e00c349ba725caf1a900bb1a37b240ae33100cb6d0f71bb6c50300cb77c778220b19800cb7ed1aa99959c900c7e6dab15d813ab00c9198a7de1d7c9f00c92f41fae1ff41e84c12eeb8f824844c00c35738a9699da8600c3c5a67d9acf66800d1a04e0b705187d00cf03d4e641abf7400d12604c020064cb00cd6060d70304b4500cf6a1962fc108f100cb839d7dc23b84500cd6d9cff9564d7c00c93d09d4f8ccf9400c9cdebcedae646100c5049dee3b997af00c1b35f28ed1c9d100bb1cf835adb628b⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨393,91820,0xc7c55338c5e7a7f00c7d1d5dc90b7c480000000000000000000c539a7c0e1a622100c5668714efe26510000000000000000000bf021f2fd052ba500bfe158828c7c86c00cfaeadeb3a9e35100cb528d93528c1ca00cf257a49859188400c9bd3869d51ad4500cd5d55db72be1bb00c7da89c0fac215400cb5a25a8ddbb53b00c584661d2c13aa500c7cd9ef1acdb79c00c14f2767e89b72b00bfd89b271b3cc9800b783d615bf80bef0000000000000000000c7c735ec76047ff00c7d3bde383434890000000000000000000c53ae581002627500c567d643bf75a2a0000000000000000000bdfe5bab74b0b7100bfe20ad7c8aad0700cf13bc327ef03ca00cb53f92d974685300cd7a111c6dfb72300c9bf0fabe33bb6b00cbc3f8d41c53c7100c7dc7568b4df5ac00c9c33d8c575093800c585c05bd8de5e900c730759a4255a4f00c14fab275e7939200bf3a62f67cd965000b7660ae7185c80e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨469,92954,0xc51e6c7e4ff93f2000000000000000000000000000000000000c1ac5cd150d68d0000000000000000000000000000000000000bbc05ecc8fa3f4500cd0e95bfe80f8df00c7a746cbb2c38c900cb6cf8acdbe39af00c713b76ea82301500c9af9f9daee0e3c00c5247acaf4ff6ee00c7acca41d8da59700c1dc8909ca9c3db00c52233a8c9d610300bd767186c0d866000bd2bb9d52ed816200b3c10f16f89e68d000000000000000000000000000000000000c525e812d9785e5000000000000000000000000000000000000c1b94e99e856f1b000000000000000000000000000000000000bbd5481a0da0c1100cf30ac1d550b83a00c7b1ad7a189eb2200cd9af300a29706e00c71a74ff784d1de00cbe5ff794c28b8400c52bfb3bb1c1f5200c9e2cebca46bdb100c1e997809c50c2300c746c2aacd4347c00bd82acc52393e1100bf517bfe49fecee00b3b348c06fb9de5⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨955,93356,0xcb78a5422a5c3b300c5114edd9dcb49200c9f9a90d1d7ac2e00c362d107ff555d800c928eace774aeb100c1767a214bd1e7900c7224e7281b8cec00bf28bf253a3899000c37761369fda5e400b9a0dd6673a014100bb8108f37ebaf7e00b110b877b10d3ef⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨597,98840,0xbde4c48218646ec00bdf3b4e900428ca00bdfd84ab0170b1300bb32110ea48e3d900bb5f8517f91c00e00bb796b2601c0bb900b3b8f33ff3a354e00b5bc84c2724b4ed00b72169638961fc700c7359c41937320100c1aa4befdd87fc600c588302b417e28100c104723888826ab00c3b16239e88239d00bf0219f4b5265d600c18ccc7583da83100bb89da57f03d56a00bddcec709f93f5f00b74a826dee6ef0d00b70506b1d867e8000ad9c3d094878684⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨326,99951,0xbb33b904f32bae600bb3c2d68fe956280000000000000000000b79cc33d2448b4400b7d39ef3a7baa6c0000000000000000000b161eff797b3a7a00b33c32b9930de2200c38c1e08498cc6400bf0b8d8e75899d000c1f12904e96969c00bd447cbe652367f00c112260f7eff35300bb421004f88e3ca00bdff63f725c4bcf00b7f819085afdd9e00bb4c01aeb88cb2500b3b1dccb3da2aaf00b3639e37d4382a600a9fcdff04f9488a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨382,100114,0xb792958fcb2adef000000000000000000000000000000000000b5226c797fac02c000000000000000000000000000000000000af2fdbb970ccc7e00bff934e4a0dea0700bb525400603c96b00bf3d1a7c2fa345900b99b0b76a995f6700bd5f582f86ff29800b79aca79105721900bb4a7cf7b66458400b5409da078fb39800b7af2c14ef367ed00afee4ece007e9a300afbde304b9023af00a72331eda8c0945⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨460,100380,0xbd46e1fbbea9ad000b7b153cbee0090900bb98e73830530a800b706273c7a4112f00b9c1eaca8b4578b00b5033f4d273821e00b79f0532688e97400b1831690cfbae3600b5002fe1952c08e00abf9ecc24934e8000ad02a5a5332c7b700a32aafbdfb74381⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨326,101534,0xb12ac9368a8883b00b133f5b0b24a06c00b139fc1a5494ebd00ad6da9f0e79321100ada4668747c344400adc396b5a67dff384a5ea0fb24c28bad00a7f8de51afbb3c200a94abd931077d4200b9a837dba363f1f00b514c7cb49d068400b9059590a3ed84d00b3496206ba9869800b719915df6fc9f200b13e16f0311e43d00b3f5b5036fec82100add7612f432d34700b1234d938b1e7e200a97aaa25b1ba14200a931f5984fe5a36009fbb40276330898⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨297,102474,0xad797cab2cc414000ad83e564cf2ff920000000000000000000a9ea8d17ed9bd7a00ab1630a5e9c55bc0000000000000000000a39ac3c3855e1c000a56a6bebfe569f000b70c1faf7dd7a9700b159d0ad72db0a000b54830e1f0cdcf100af98ed806b7439000b360ab64541ff9b00ad8b242f1927ab800b13fdb52b838a1000ab2c1452124ecb600ad91e6c4af0ea1100a5f25bde721489400a5a76c2d4c1a4af009d231557f084841⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨357,102609,0xa9ebcb2a01f51bd000000000000000000000000000000000000a758d1d5ae40e6a000000000000000000000000000000000000a16458830d663f800b3540fc25b74dc600adb339e04bfadd300b1a06deb250d49100ad01d302f98fc4c00afc1adbf1b4b66000a9f5e034c7a084700ad9bc722074a6b600a77cedb44a5424500ab052fe575ccdb200a31e1f7801b7cdc00a30d48c5a67c68a009953054eb9a90d4⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨427,102819,0xafb5ec4ec9a78f700ab159ad0705b9c800af0b6648498c5b700a947dc05c849f7b00ad1f22de3d1175800a73c570d400463600ab0280fa25307e800a3cd2110474d0b100a7382b5969c2728009f2b29256d13462009f3d82de97f711d009565fe92f367cc0⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨295,103868,0xa36e2f5b742dbc100a37961073818ef700a380bb1e718bcd5009fb98c791499326009ffac1581bc01e000a10ff45b730693b84992c20e6c4f55c4009b2f77fb004404c009b8c13746cf363900ad1b7cd43a775c400a762455f78c5d3600ab55db8238d245800a59c4743dba8e8300a9680180cdcde0900a385bd5fedd25fd00a73a5d87528bd1a00a11bbe24fcb069e00a36848d624ee884009bc4c0a05a2ad8f009b830189b89efa300930f828e795c9eb⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨273,104642,0x9fd27aad10433e3009fdf37b4a2ea79300000000000000000009d2bbcdca66e2f0009d532fa7e464425000000000000000000095fdce23c9b429f0097ba469468681ea00a966c499fbf058200a3bbcd76c1b2b4800a7ae458759bebaf00a3012d1c3e86c5f00a5c58fc57a71350009fe8156a68c339f00a3947231fffbd79009d6d69df92b4370009ff66677d31ca8800992dfc067825d3500990ee2bd9a44f97008f69a43fc721bc9⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨331,104612,0x9d32def8c7d8cb600000000000000000000000000000000000099aa045bf69c4ec00000000000000000000000000000000000093be93acf4d977300a5c9455e836b85400a118feff6f72fd900a512c7db620842d009f46de40560e53d00a3239f730ff5411009d39136543218a300a1070cad1165a7c0099d5966d768c455009d4a6fc2d3100ca00956104bb4b9c3bd00955d92a68266528008babe6511802757⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104701,0xa32882c203ebd66009d69640c74cd27500a163d07ad14f465009ba397a5687ecdd009f78091aa62006700998f0888d9c8c6c009d4e0ae83bbc9f400972022b59589f9e00999098d3db1aed900917977946ff0d990091a10d3d1ce1c9d0087a9df08a41cc85⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105343,0x95d7d1098ddcfb00095e555aeac5b4780095ee5b248f384ed0093207e2b551aeee009347ca89407b32a00935e01de9312e90008b83453a478c710008d9b1dd74d030c8008f040a0d0764f2e009f7d771d3abf8b50099cfcc7757a1693009dc5e2c74b0adb300990a65f27831c24009bd90730b9bd3de0095f4548a35b39f300999a2e87191e2f500936bf814f6c49df0095d874df228f9b4008f2697f4490f218008ddda91e41526c1008542969fffe8802⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105556,0x93227a9cb29e65f00932a5f2c906b96500000000000000000008f71fb61aeaf734008fa2c348c07aafe000000000000000000087ee440903f1441008b01e503f402c18009bcf754c75edec80097190acc8b93cd7009b131fda990a0b200954289d6801376100991f820da8bd4d600932fc7684830d1f0095fc618611720ce008fc2ad4b3cbd948009337a5173636bcd008b666fc4c336b490089bd5910f53583a007d61496592010aa⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105380,0x8f5cdd744d9723b0000000000000000000000000000000000008bccbf03eba04b500000000000000000000000000000000000085150f58508902600990f9bbcd4756f60093493e9425ebc410097430dda10d5fb500917ac53a29c7c6800955230708f13910008f64570ef248a8c00932a514ea23973e008d0107627d2d23b008f60b75e9d3bb4a00873d0550efd09d4008305f2d557eba940077040a3726789a3⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105832,0x953c4a40be14048008f7eb1bed53d70000937524ba8f3f445008db37c5be64cc4f00917f058dbaa70be008b8d561a5bf734c008f41934e48ada86008902205b0cc0f15008b48e36741887450081469ad782a0aff0079f649c2b0f1da000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107915,0x876a9ce6042481300877cfbe4327df4900878762bdc12b0d50083356ab00ae0a0700838d5d2a963ac7c0083b8a9776287457007793910c07e4049007bed80564569b45007d51cb89e61c2c900916223f63168605008ba903a893fdf9b008f96c46d8cd20c70089d3d28317c550c008d8cc5be1f3a15d00878e7927309a562008b2e7308cadf1af0083d403fe3b6b5ae0085e4cade993eea6007d879eb4d9decf20000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110724,0x835ef7f1b98c33400836f67e0eae0a4800000000000000000007f2503f31410da4007f79f2fa04f07080000000000000000000732ffbc45b556490077fce2157521410008d6f4079b2825960087b3fa34d24feae008b9a109921682050085d0fd727fdd2a80089822c38353d3d900837a507a9e1946400871f1169d6d2106007fae4deb23c2bd90081f2dadc4313616007993d3856e90ccc0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,112679,0x7f54b3c24c62bed0000000000000000000000000000000000007b375651b56339d0000000000000000000000000000000000006f39755004a0b67008967dfa4c04a5440083a8065c4cbe79400878ad9dffd8c04e0081bc0472ebb195100856d1d99339fd71007f6179a250b348500830cb5ef524de62007b8456fc2c83016007de1060355c826c0075302dd695b07a10000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,113987,0x8554c1cb6bda685007f8f80111487f2e00837115fe6f5af4e007d9c45edb1cb05500814ec22b76625cd007b3efdf2f67a372007ddac5cb66c9dee007737d18486f8a8b00797ffe33800409f006b76bb6dcfa66290000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 950965118077607550359179492374691975093115898423184030504361198

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N67
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
