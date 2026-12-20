import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N35

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,35,30⟩
def factors := Factors.ofNum 5247 9686 5916

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d53034380049d1d00d53034380049d1d0000000000000000000d73034380049d1d00d73034380049d1d0000000000000000000d93034380049d1d00d93034380049d1d00d17c4146005c46500d13034380049d1d00d37c4146005c46500d33034380049d1d00d57c4146005c46500d53034380049d1d00d77c4146005c46500d73034380049d1d00d97c4146005c46500d93034380049d1d00db7c4146005c46500d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨497,65538,0xd5c2811fb6dd2d6000000000000000000000000000000000000d724cb0c27be70a000000000000000000000000000000000000d751e7079f61ecf00d9061deac3ed51700d3fd8f822fa4dd200d95ddb1d596f82f00d55431f8ec6a24000d9d246d616924eb00d5c302d5941350800db358999720a26900d7266de3bd5c44b00db91b901b83829a00d75e0708cb7b7d100dba01a7be77118000cff58096235d9b7000000000000000000000000000000000000d90811d45a35914000000000000000000000000000000000000d957146f8a9b130000000000000000000000000000000000000d98b40d13453c9a00d7521f9b58c8c6800d72adbf0a8ef1de00d7c34415aa1ac9000d78ef331ba95c3e00d92c953dc754abf00d9085e8336348aa00d98e877abd91a9600d95903a9d1521fc00db00d2bc80b1ae400d99996e8972843400d9ef3ba93955c5e00d1f31ca319d2bc2⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨747,65538,0xd96dada5fac1fb400d92e742d40d9e8700d98c580ed32f75e00d944fb170befd7900d99b83ad179be0500d9472099b25008100d9892f07238bfb200d921193213add0700d924fa5f8472b0c00d71b68d8411dfea00d341e3488c4883d00cf03522e7c48eba⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨451,69693,0xd78bffac8a5c94d00d791c95e9fbe96000d795968143c850200d5bfbca97b7cf3e00d5e89e05b0b505000d5ffe90aabe926300cf47411ea07c9e900d1e6e950cf3733c00d34b2fe798f794800dd4828b70260db100d91e57192c0c6ab00dd2b74ed986269300d900dc1111e74ea00dbf8290047151bb00d7982d7ed9f853700db7283fe15817c300d707587ae196d9b00d989fa3107fd3ec00d380e1269224d0100d30b3328e15afe000c92f364cb49663600d78cd727d1362f500d792a0d9e69830800d7966dfc8aa1eab00d5c0f9bc8e24cfe00d5e9db18c35ce1100d700930edf4881200cf4c85c34baf35300d1e98ba324d07f200d34c8110c3c43a200dbb0e4e81e26f4300d91edfb8a2adc0e00db8c5799411c23b00d9015a7daeaa7fa00db4eba9e8157bc400d79904fa20d1edf00d9ee6353fc701bc00d707f7046aeac7a00d907e5efbed40d300d382324fbcf175c00d14db6d80dc861600c9369cee2e00293⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨574,77467,0xd564c2bf64d587f00d56a71867785f210000000000000000000d35b89ab27813ed00d37b1edb2cfd5bd0000000000000000000cbd13e92ccc0e1200cf256ac7b20b14d00db8eb07c75396c800d74ef7b13d5e2d300db454d3a84690f100d70b15ce2e3741e00d9e146fd8db0c4900d56e5d101161d8500d9325eac08d638c00d38fe93252515fd00d711fbe02547ce000cfb64bc7e9a543f00cda12a9fd899b8b00c5562ea447781db0000000000000000000d5665cda5ec554500d56c0e1f443cb500000000000000000000d35d6bf259a7e2b00d37d0dd82230cd80000000000000000000cbda01862433e0100cf28035e740fce500db08e051f7e249f00d7504be6bd0a36500d9b21471a3197ac00d70c2f5b8b060dd00d9423040e0532f100d56ffb5b698f03600d79c51d61288fb300d391e04000006bc00d5727c23d3858cd00cfb923ed79f486400cd1b238787f5c8700c53dcda1e77b7ae⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨593,82919,0xd30fb167efce351000000000000000000000000000000000000cfe41c03bad4a90000000000000000000000000000000000000c9766ba5bcd512900d96f6dc76c244c400d52cde8649d4f6600d916fdd096e41fd00d3bc8e9f5fe987100d77a8dee28714b000d313a1cedbd4ed000d5b1ba58f23676100d1063b78dca122f00d34bbebf2be93ef00cb98f5e3a996c8100c9d91a64af43f7500c12e814dcacc9ab000000000000000000000000000000000000d3118a137c6deb3000000000000000000000000000000000000cfe7b010108aee1000000000000000000000000000000000000c979477f7896d1b00d7ea87e98fe629b00d52ebe4694eebac00d7764a05fd9ab6d00d3bf695fc219bc500d5fdc014cf4959c00d3157e341eff3ff00d525d4990483b0800d1081653896758900d1c4b887fc2513a00cb9b42b10c28c0500c944a923745b7b600c122544a2a1ad50⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨664,87161,0xd57c070ec22d07c00d1cb62e63e17e6300d512b8fcf37a49600d13fb9b16ab256b00d35c70acbc270cf00cf6b078ee3bb6c500d16c315086b0cc400cd2a9561bbcb2e000cdd8596d0980e7f00c723966f53f2dad00c53436809a462f200bbaafe605476113⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨552,91084,0xcb86c3a6f5bc0be00cb939c46756836200cb9c0c2616798a800c7c94a4852daa1000c90edddcafc36c100c926ec8611b621544bf7aa99c3115cf000c1fc6a55b1c3e5b00c358787ff767c1700d381e6639306e2d00cf306fed6e59a6f00d307d964f67c48000cd908fb9f9795db00d136964a8bc55db00cba1cba7fa7433c00cf22e4c0a82785600c9363096ecdb66400cb33e8056ce241900c38fb661320f2cb00c178e5fdbe7a63100b90e620e5efb01f00cb8a1d99b4d2bb500cb96f639347ee5a00cb9f6618d5903a000c7cf3bcf506a70400c911d6a02e8b53b00c929e549907e08f44bf9844dc828941e00c3031cfdfd8c47100c35d60531c1215d00d370f4da3ea74f700cf328d92a8ad38300d1fbd6f0302abb700cd936e161eea8fe00d12c9c3177ea48600cba5259ab98ae3300cf1ce170fb6325500c939295a6ba34dc00cb3714456fa7a1100c3949e3456b981100c17721146c3443e00b915d927ac99f72⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨602,94210,0xc7b115685388ee300c7bf054c2552ca70000000000000000000c50229433e4dc5000c530a81f2a40f530000000000000000000bd1c5f51743675c00bf4146fa62d0aa200cfce81ce5ef85eb00cb67d6e53b4b76600cf318aa8489280b00c9c891609ffc7ba00cd5ac1dd9dbacee00c7c8bb2718b678800cb3efb7a6fed3be00c54fb55fa140faf00c7712d0e624dd1500bfd70a1251ad32d00bdc73f2286a25bc00b540b66c79fd1280000000000000000000c7b8cd1fdb1750300c7c6d0dab66bf7b0000000000000000000c50892041bc26a300c5374dddabea0950000000000000000000bd37036c8092a6200bf4da45b09cf0ce00cfbb424a5cf051f00cb6d2213f3bc8c900cf26cf775700a2800c9cf99b85f0f7bf00cd504a30cfd3b0700c7d09439fa3713600cb384413e65eedd00c55681d1fe4c54600c76fea7fc8a686300bfe4542eef1ffd700bdc4e4c1c32aa1e00b54e4c331b2c798⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨650,95757,0xc3e65de8ca51c3d000000000000000000000000000000000000c13c71dbfc31736000000000000000000000000000000000000b9c61bda15df36600cd04ab2f7bb149e00c792da4dd3f9fbe00cb535a4c3580a4c00c5f7e77c79bc07200c97cabeefe3d75c00c3f2b9f6716407d00c75e1f1bd8d954f00c16af5ada7d257f00c39ff6edede554700bbc7ec0c50a0e3600b9fe8fceca3457d00b138a3d4e8e3735000000000000000000000000000000000000c3fdff54fca0994000000000000000000000000000000000000c150fa5c460eca7000000000000000000000000000000000000bb0d12336821a1100cfb68abf7268d3e00c7a33ba091a3d5600cf1d757d0b216ea00c706a6bb219c37900cd403740d1ad02d00c505413266ab37200cb26847b14b111000c17ffd70325cc2300c75de75eb49560b00bbf35f164b3c19300bdad7a481ae777c00b175c21b03a9bb0⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1519,96429,0xcbe2596507d3d4c00c3d9151d7b746ea00cb37b7c075f0c4300c326f0fa0851fc800c95a428635c5cf800c123213546c475d00c738486ba4ae21300bd9c40d05a33f0f00c35e8410de17ce200b7be90e3de9e8a100b99f261ae6deac000ad71740e18a2e20⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨888,115814,0xbf0fe0885c5cc3700bf1ab47616d2f9000bf21d0fc16dc9a000bb00c9dfe3600e900bb309e7a46f11fc00bb4bdf4911fbae744b1ac8d2abad3da700b3f9cfc3d85fb0200b5557289f46577a00c928c034bd86f5c00c366e1a6343e37400c73f2a3f499266800c1712e1c61d2adb00c5237d81fc96b6800bf26a94b8ee7e4200c1acef1b597532600bb5d2a84793253700bd7cb882a58388600b58ba2b8a2b361e00b3bd91767fda00600a9c6295da7cdf90⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨300,113297,0xbb19e33c5e5db6c00bb244e33e501b2d0000000000000000000b71e32622a957e200b752b0b0db4e4740000000000000000000af1d603fd26882500b136510a0cce3ab00c5206032781546d00bf58c4b29e9cfdd00c33cf6ce629b82700bd6b0c166178b3d00c12a0904572b1c600bb2b959ca566a2c00bdcc7a3706f774e00b775c0e7f97db5700b9cbe0d05897f7f00b1c9e419d9acaf900afd908fd81abe5a00a5ec9e81d1da7db⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨330,111716,0xb733a699bcf7ce0000000000000000000000000000000000000b35a4ac7dbe5d30000000000000000000000000000000000000abac75431106ce000c123c06bb2800d500bb5c6aeb19c655200bf45c356343f77c00b9758bbfbe99ae100bd39280fddc77d300b73c3af52c14dab00b9f1359e3700f3100b38e8a18aca5ce100b700ac82eedffa900adae42266b9860300ad0071c48c04a3300a1cc5af9f236f6c⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨361,110977,0xbd333b9a3a6338200b76d0e66a20417300bb5911dc826064300b589a3394cc8b1d00b94ccd969474b2500b34d15a7a46458500b704e824e7111fa00af8de90c09c95d500b1fad0124dd737f00a9409f4d67ec79a00a7e83fb68fc35a0009d671b77f79a044⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨329,111694,0xaf3ab531004a61200af467e8c60f0a7d00af4e3c431866ae600ab291c566d5e56900ab6160b033e9ee200ab8170173e83b4944a192503673ed30e00a511f134d6410ea00a575316f873162d00b94867d504a9a7300b381cec6bfe6e4b00b76d2004fc53d9800b19a870051aec8100b558e82de12df3d00af538263f070bc400b30321a2451b3cf00ab95c836d0c9fff00adc2ee799b1a58300a5b1ef7bc1eb60b00a3ba0b2de3ded340099ccf7a9a392cc1⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨282,112612,0xab4a6dee684487f00ab563415502149d0000000000000000000a7474354914ceb500a7849de8936036e00000000000000000009f2b1578dd2812200a152f81cdcc880100b558e087cdd50b200af9095a7fe8afb700b37cd31532f0c2d00ada7bfee67b0f9f00b167369e139d77200ab5e6c2338c63f200af136a5a064b5ca00a7ad9ca3872f9a400ab0ae2d6fd4d01400a1f6979be7cfaa600a10701cd99173b500970be21c008d666⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨303,112773,0xa7683801e26b180000000000000000000000000000000000000a389b3dc679072c0000000000000000000000000000000000009bcf3765358579200b16ae0fe8b0219e00aba267fdb228b5d00af90e81e74ece4600a9bb970267ce64800ad7c74fd57a97c300a7721a0ff9ff0aa00ab28248fdf8d25200a3c66681af1444d00a728c1dd7b55f46009dd986482916213009d265d69b0be26b0091fc0b14227673b⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨331,112869,0xad82d884d650f4e00a7baaa8c096846a00abaae04f74ccd5e00a5d4b0a0ecff41100a993c29b7d3699800a3846c606ca57e000a7355b1fb584d5e009fc3b8ce891c39300a3249bea4c28f5400995fa666223a5f400991a99c6e109bc7008d8d8b4082dd2e7⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨292,113909,0x9f6dbc1dcd6deea009f7b7ac71dbad95009f8481bbe43126e009b5131fee754154009b9112530e98546009bb577a8838e61a4491ca1b538b96501009530bac8c19726700959d95daf28026400a99dc933e4bb94500a3d3f5115b62c1800a7c2f1749f2443600a1e7e0eea43b49600a5a10be142b1694009f8aa82c43331e400a3323e0f8b3834e009bcc901aac59aeb009f03eab9f1a65040095e034bc13ceb3b00950205640a2ef13008b05b6224a709ad⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨245,114882,0x9b7f71c6bdc479e009b8d253fe007b97000000000000000000097740ba942819d50097b9b05e7ef1bd000000000000000000008f590d4f161c68700917d5a089f45f0e00a5b1091d0a39496009fe48ed4db91c0e00a3d4ad943a086e5009df64866066b52c00a1b10d37e3c654f009b96b5cbb9c9340009f451b66a4979600097e8391e1510fe4009b34935d13c6235009318cec4133d9cb0091368f2945a4aae00873375adedd4f7a⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨268,114965,0x97a221531d43b4300000000000000000000000000000000000093c1412cc1568710000000000000000000000000000000000008d0c9573418eaee00a1c5e2f7d834497009bf8c28c0ffdad0009febecbbc96f53b009b06778b49c6fc6009dc9ed252a95e680097ad9d2bc0f9492009b5dcfb2882339f00950317507ace07a009758de85f861165008f0c5c1d8300952008d5d9d616559a7a0083271228ae56ed0⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114933,0x9de289a3f145d5f00990aa07a717bb10009d058300124cd2c009715511d25ae7660099e62338cc19f1f0093c3e680ccf8f5500976e8c34e191075009103400eb5b9e1a009356f85a4a899e7008998f2ebf36c8a300894537c752feb2d007dbeb51b67c7514⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115574,0x8fb0dc9836e7251008fc02bbba35c908008fca632b3c00f53008b964e952c6cf3c008bdd063aaca3d90008d02804c1e223370083294122c2123d70085803f4374183230085f64bfba5ac5ff0099ff311310522c6009519cf3883b4315009912a6a656e7b01009321c02d5ec71d00095f6333692784e1008fd1273145a410300936dbdfb660ffdb008d0f1032a8ebee3008f38f79ee84a25500872095aaf0057ac0085252db2777f879007b3a053fef70f81⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115892,0x8bbe28508a1faa5008bcdc3fc73493a3000000000000000000087b24443fd31124008900b8a52ce572600000000000000000007f3c23df78c08bf0081afabc4f157ce9009703a0668938f6000911d7592bfb7d7d0095164dc344dc2ec008f2527d2c9187670091fe8f239bd38fa008bd8829511deb18008f7d205c9048f6c00891abb62e94bee2008b68a7d7a677e0300833f39b0c83cbc9007fbcae17256d12a00713f25176bdc1f0⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115602,0x87d09935a4bb53400000000000000000000000000000000000083e5d0ec6e783920000000000000000000000000000000000007b4997a16080ce7009303629114147cc008d1d2411bcfbf1c009117001ff5e4531008b263e6aee34890008f01af0f62fb6410087dd7b1b88664f8008b85115000b54a200851a3057a7e6cde008773288fad31c9e007dff654707cc91600770a81a5cedcfdd00691b6c3860cd974⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115574,0x8f040406d9260b500891dda36c1f7cab008d173919c3d475800872613b7d46fb260089ff6f63b999b900083d55293e71bbdf008775ff163bbcaf8007ff8f6429dab00600833d70c4972b76900778059a6d0ae49c006d26dd120a8c23e00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117028,0x7f7ce97d6dd52b0007f929c889a26e8e007f9ee5d13cd244a007b0c80a61090e19007b6286b825186ef007b8ce098fb6ea00006ddaeb4dd0519aa007322609cd810d1100738d84d74bccacf0089ff8003b41ff7a008517a80b559d29c00890d833f2e8a3d9008318ab9faefaedd0085d99431566dd94007fa744f32a33a5c00833d0c3d2f269ba007ba7a1f955fe35a007d97bc269ce26c80073ccdc3bd3cc31e0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119314,0x7b50b98959d52b9007b62e724d14f4d7000000000000000000075c36b007fef714007731ee0655b624b00000000000000000006965baafa916108006f2b6d97b6567b90085dc15521aefd460081021e66d554b200083eb0996d8254a7007df9a95facc00010081a3bbbf664ebcd007b6ef1e6b1e7533007f13f0c3a8f9c58007763560b622a3aa007984f5c53791be3006fdb3987f9b249f0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121033,0x772c3297775c2af00000000000000000000000000000000000071bb135f8886ef60000000000000000000000000000000000006570e114854c31b0081a85f68b802ac5007bc94b5f0c03434007faf5d7697b31030079b8fe22efccb85007d6ae60dc78970100773968b3f08a2470079d9842b9f30066007323922bce83264007561c1d6a489915006b65f59c36e68ee0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,122283,0x7d6f81c7f84b58b00778a3a57fce9a2b007b714bba8f5dbec007577378da353df500793169402abf982007303b25e80f9834007582561ee5e4b15006daa59f065662270071101e7af7fb6ec0061b8fc9452acc630000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 10480849010022425828309496485766516466190388059781522872306838

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N35
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
