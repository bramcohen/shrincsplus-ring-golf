import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N56

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,56,30⟩
def factors := Factors.ofNum 4291 5303 4473

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34d1917bca7bb900d34d1917bca7bb90000000000000000000d54d1917bca7bb900d54d1917bca7bb90000000000000000000d74d1917bca7bb900d74d1917bca7bb900cfa05f5dabd1aa800cf4d1917bca7bb900d1a05f5dabd1aa800d14d1917bca7bb900d3a05f5dabd1aa800d34d1917bca7bb900d5a05f5dabd1aa800d54d1917bca7bb900d7a05f5dabd1aa800d74d1917bca7bb900d9a05f5dabd1aa800d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨62,65538,0xd5ce330acde170b000000000000000000000000000000000000d72ce8a46ece3e0000000000000000000000000000000000000d75e16189afad7700d90cda185be679300d505458262723af00d966d7fcf85f23000d55cdd97b06e02200d9de63fe29fc81800d5ceb4c0ab1793d00db3ded2830884f000d72e8b7c046c12100db9e3feff852fb800d76a3619c71467900dbb660f5bf70e3800d1a9eb93a5308d0000000000000000000000000000000000000d72718b2a1a710c000000000000000000000000000000000000d780017ad0993a2000000000000000000000000000000000000d7bdade035a169200d57bc0d54504f8b00d54dd210b58085d00d5fad29320226b200d5bda14289fd2f400d751b0115af334500d7276caa13f1f4500d7c03b13db0812800d7821fbecd5dc0700d9221037c51ab2000d7cd608fba29c1b00d91eddc567c1d8200d1d537a318564a0⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨169,65538,0xd7a20aeceb1326d00d759374dc0e19a900d7c6652a7fcedcc00d77434cd06e264e00d7da70978c6bff900d77958eb0f2e83d00d7cae42960f831400d75349e6f93169200d76338c5681f92500d56b1892c90098800d33e8de7bc8d98200cf3c527596ef8c6⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69179,0xd5e4f9b7940ba3f00d5eba6e1441262600d5f00968c2386de00d52127d284e279400d53924f2278f3d700d546d01308749bf00cf3880e20abf2fd00d16b57c41ed3baf00d1dbbde4b5857a900db840fb7886ecfc00d75356660058f6900db6589d31690b1c00d733c5a21892ab600db31c18c2cc143a00d5f3062e4e8ea7600d9ce57e9beb68c800d54f7c7eeb43f1000d9065725a722f7b00d31043f30b24d5800d331f32c24d3c5b00c93a5d411ecf01300d5e2523542b334b00d5e8ff5ef2b9f3300d5ed61e670dffea00d51f298d6fa5a8700d53726ad12526ca00d544d1cdf337cb200cf2f72bbd2b4fdf00d166d0b102cea1f00d1d736d1998061a00d9182082ffa011300d751a8cb668567100d902e1e3b2d03db00d7323901bd3d11b00d7bc0e04ec5981800d5f05eabfd3638200d7511b36bd1dc5a00d54d7e39d60720300d57f3824e44e6a300d30e00697d2249000cf9d209c9fffc1200c9286b3233ea43d⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨591,76526,0xd3d4d01fc253b8900d3dbb1a8f9ffce20000000000000000000d1e4cabd2b4859800d305fced7793dce0000000000000000000cbbe3926c17a76200cdd1db7b2a17bd500d9f1acaf2acc0d100d5a3e30f50933ec00d99c370a59b045700d554833094c183900d937cbda9a4235300d3e0701840831b800d79ab31ed6d2b7b00d312dc2715e01cb00d58628a137e5e1400cf4a957b4c4547b00cda691b8dce9a8300c56eaca3800288e0000000000000000000d3ceeee4e0303ba00d3d5c892c0b9e620000000000000000000d1dca18b994e22600d301d3e0624631f0000000000000000000cb9dee46503bf2e00cdc051072eb08ac00d769ba9dc63cf7b00d59f775cdab0c9c00d72cca82cd4ce1000d550bf13b871b4000d5c86795009f5b600d3da81a7b72e9ee00d52df515c1853d400d30ea61f3c3790900d31fcad68e4dd4100cf416301d2e201500cb2cda89953d3ac00c52d7d4023670c8⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨480,81806,0xd17cf537f69f0fc000000000000000000000000000000000000cf66b6ded86f921000000000000000000000000000000000000c96fd4c6cba41d900d7e7d90a33b0c0a00d39189835327d4c00d778a933ce7c70a00d32e37888e8547900d7059d2e46e287600d18204843d58f3700d53602c71d618be00cf811ca4a4cab1000d1f77cb38c4761000cb55e31398f91dd00c9f4689a63f6ceb00c1624913cc89e73000000000000000000000000000000000000d1742fb32311500000000000000000000000000000000000000cf5b45e4f5ec822000000000000000000000000000000000000c9488c11c943f0f00d56436db77a116700d38a537e781dadc00d5144abf3d8f94400d32850ae917294000d3812168c7b2fb400d17931947006ccd00d1caf739722e6a000cf7567d6fd448e600cf76d953a1b323800cb3fefb8e58f6fe00c767c7af6902c0f00c1217a440925386⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨458,86061,0xd3256b83e99bbbb00d13a1ab3e962c9d00d1af6ce39c1ac8000cfbc34775685bce00d11865d8ef1a03b00cf02a682c5715d000cf3035c0183092000cbbcb04fac6f73500cba9dcba083ee4100c701dca5ca8445700c388772b1c9193b00bbc6730f3a4647c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨317,89949,0xcb28007cb87169c00cb31278ec5a157700cb372a6b5dbd6f900c7743dd5bcee25400c7b31f8ff7fc3c900c7d6f3d3ef366ed6ebf7ebfdd5d027b800c1d93031f94974e00c33c6ac7b5fe47d00d314c04c964f55c00cdb6bb11461ab6700d1800d450ea03bd00cd2584147dabcf000cfce3ed044ba1c700cb3b42d5e7a98e300cdc0c7a162bbca300c7edb037f93cdc400cb0304dfacea90700c36d44f9d3ee24c00c19532e0a19187f00b9411aca242fffc00cb28ba336b6b6cc00cb31e145789b5a500cb37e42210b772800c775918f36eb7de00c7b4734971f995400c7d8478d6933c766ebf8668b2a3a696d00c1dbad8a46b6fa000c33da973dcb50a500d1689307dd8f12800cdb7a213f31921500cff7805006a4b2400cd26213224de12000cf30a1c19441b7700cb3bfc8c9aa391200cd2af093fe398f300c7ef03f1733a34e00c9620299b027cc900c36e83a5faa4e7400c111825642f79c400b9446ed7f06aac3⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨432,92890,0xc75dca25dc316c100c768205426a03590000000000000000000c3c5cb2656e9a7600c506caa5e9a138d0000000000000000000bd3b26e0fcfa32100bf3e543a2f6192700cf5e45222f3c23000cb1204f4a14b89900cdd6b2cfb8dd97a00c9628e60300fc5400cd122f7146fdc8900c76f5264ed1f10b00cb06ce9b7be34e200c51eb8af12a4d5200c749826960819d300bfc4fdd5042a95e00bf11efa54d7ea0e00b59dc432a2027840000000000000000000c75f544be44db0300c769aec59a9d8330000000000000000000c3c7f712d8d76a900c507ee3a5bd39d70000000000000000000bd3b6cec82b84cc00bf3f90d933f7b3d00cdc9667f0076cb000cb1329df31d87b800cd354b0de87567d00c9640a7720a72b400cb6a04adc5c966900c770e3c3686418900c95de6dbd3e3f3a00c51fe4e7bb465e700c5bd06079c714ad00bfc676869fc360400bd74405ff8e2b0700b593b0ea5977ce9⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨454,94204,0xc3a3850588bdd19000000000000000000000000000000000000c127aa355e945d5000000000000000000000000000000000000bb08b5a12a0265e00cba340fded6558d00c746145792691e100cb164312188caa500c5a11c67b51897f00c9416c67dce7c3900c3ad22fca85bd4700c734acdf678c47b00c14cfa7eb92a92900c38ae906ad00dd600bbdbc9b4a90fed500bb4cf09dbf2590300b1d3e9df81ee08c000000000000000000000000000000000000c3adaa5def00cac000000000000000000000000000000000000c1305d8bdf1e179000000000000000000000000000000000000bb18df92983500000cde106b957379f700c74d4535380586a00cd3f42c3eb1aa4000c5aa5b97e0b350300cb70c818ca7c09600c3b7503f7e0da0d00c96227b7f215fb000c155c5c03015a5300c5c5188c20ce56100bbed37f8d7df5b700bd7dfeb17d2761200b1d08167e62a6ef⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1001,94711,0xcb1a492b348c55d00c38dc7f802ef83f00c974a171df46fd400c1fab3dae4dcab700c7ab0eec33ae60300c1031d5172830b100c593351fb57245f00bd8581f9080b6cd00c1eae1cb5639bd200b7e0f6327a399fa00b99ac06bc0be6d200af03e278fbba626⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨583,100778,0xbd401a54c162a2300bd4aa50fe773f7f00bd519182f0ec3e700b97808f7c462dc600b9b47ba59712c0000b9d6ece8664b7706eb1da56bc1e4f41200b3e83b0442a06c300b5421a11ecb755200c5ba9c9a9333fad00c12d3b7b7f46ddc00c51228ee7d8981000bf670a808d2f1d000c325b64cd4b6db200bd564911c22a15c00c1014f2a7c03c7400b9ecc806840d84600bd1d5f275b1c68300b571d48c45695e600b50b3a92306100800ab7a1824048fb71⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨307,101912,0xb97dd570316090700b98941fa0db353a0000000000000000000b5dc1dd5357ad6200b7114b1b8f817a30000000000000000000af68113b481167900b14b3ec5542853c00c309f710da40ee700bd634d673ee830200c146732fd95761300bba44982007ea8600bf5d06f10a6bc0100b99137a4543be7b00bd37e9ef465868400b728c28f60d758100b979f50be93719200b1d140e80da0ebe00b154d7397fdeb6600a7bf19a7a6795af⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨363,102061,0xb5d6fa37127f7a6000000000000000000000000000000000000b33eb4032f68fed000000000000000000000000000000000000ad2550e4626ef3800bf3e5794f1178af00b9a5e06f74fbad300bd86f51366eac5f00b7f42f05cefd74400bba463d6530f6ca00b5e187ff79a0f3000b97c05b78871b8200b3641c69b07bcca00b5d29588d4646b300adf1dcc621ff63800ad8d0c9bed16f3200a3e0cf8a03b495e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨448,102243,0xbb82ecc82c7a98300b5fbee244520b0000b9da03c695caf6b00b52c3e31523fdfc00b7faec4a56e621c00b31e77d43a3ca0100b5c1ec40e1de5dc00af943965092848500b304f9c662faa5300a9d5909575dd51d00a9ad335460bca05009fc5df785a8b6d5⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨313,103346,0xaf35d4f434abe4700af3ff80512eed9c00af46a06287024f000ab636e2b733ee6b00ab9c9714fef007d00abbd28b73edfbe16ea395b565acf0e6100a5bba199e5dea9d00a7267e827f06df600b7d88d71d7c7cf300b3317c09e25125700b71d86e2b7aa3f000b1635ae2f139b3900b52abb3bf007f6d00af4b298eafa948a00b1ff79e0ae0f9bb00abd1d37aaee052200af14a44c6108f3b00a752f95bcddd81200a5e48c357c1616f009d3ee69298a7ece⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨277,104261,0xab7161541df4dff00ab7c69840ed40b50000000000000000000a7c154f5fad037400a901fa78235e97a0000000000000000000a149dd3a0934b3e00a32e80085f7593800b51951dddc8b43600af67ab55df76e7700b3519021d3dfba900ad9feec5592ca8700b160cd2e7e83eca00ab84191384551e700af33fd4d66be12d00a9182a29b6fa25900ab6b87ce7e1066b00a3aa50dd39d760000a33f99a1698b7ae009992695cd74d90a⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨335,104356,0xa7c7168825f7e55000000000000000000000000000000000000a52c9534d3c166f0000000000000000000000000000000000009f0f89ff3bae34f00b1500041ceb035600abaa8e8c9c04e2300af938da9143495000a9ee88ad771740a00ada83711ee4eb7200a7d14a38f894e2a00ab769fb6661f99900a54fedd09f6b5ab00a7c0b16991fe7ce009fc9d8549fa0419009f7d886a6333da80095ba144f3032626⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨420,104508,0xad97789cf95f88500a9006a67a41c02b00abe85d02ee5f14000a72889ce529cc8400a9fed251841e29f00a514afacb02e2f200a7bb5bddb644b4700a17dca50cc3d71e00a3f74322913dd38009bb5c65204d0ca4009b9e755e3132e190091aa439f27f8b02⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨291,105567,0xa12be695724cadb00a135b1099a69a7500a13c1f34630c772009d5241bd75b42c3009d883e8b988e953009da7017399343ad6e958289ba8b613e30097a2141c8329ea9009914cc22e5c502500a9f0e002053213300a5343ffde7234bb00a925f34229b3de200a35f15dbfecfc1a00a72d2f9a41f8c5e00a14080ba2e8c88700a3f97b85a877a21009dba8695ae143b600a10d13ac056ce5000993e4414ffd5e310097db08c9c6d1781008f2dd111cb3e9e4⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨257,106396,0x9d6724579cf750e009d71cfeeceb7316000000000000000000099aea6fbe72474a0099edc8c2eaf530c0000000000000000000933d797ca03911d00951fab010f5e28d00a727dd7889f3a1000a16b58ca5bfb1a600a55bfe9f4d318d8009f9bf0996c1992e00a364bd38d2c34a4009d793eec78e683f00a131dd9f93d871e009b0be97ab639faf009d63cb02dc12637009593860fb678a4600953b8911fd72a24008b803508542b6b7⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨309,106387,0x99bcf0d2055689e0000000000000000000000000000000000009721f76a46fc99f0000000000000000000000000000000000009106ee8fee32c5400a362279ab873588009db04162c69a8c100a1a1627132f7631009bebdd04c5c4ca5009faee3c0d03903a0099c6d66f3512746009d76375a139055500974395642f88a220099ba3e296dbb1a00091b653257aff24d00917d3e49b59b0880087ac29cdb8e7447⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106448,0x9faeeac75351490009b04f62a975ee05009dfb3d891eed7ce0099287d4813b85a3009d04ccb49cc15dd00971037b59eef4710099bdcbb089ecf8b009372e7833dadc640095f46ed77d103be008da9e166c25f388008da12f77831c210008381c1ba99ec060⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,107122,0x932c3f312611b100093357804c38556c00933b9f83fef4f6d008f56afac08393c3008f8945f15436400008fa5deff92a0ccc00878130a209cdcba0089b5f85d66d6421008b1874269dc7ccd009d0436cd3ead4a000973a5d48ae094f4009b2f9035fd6e8a90095611d5cd7245bf0099336c0e87b3dcb00933fb2dbebe2a720095ff43ec7601be7008fb7d7ed04d729300931095ac7a49c51008b3f709dd27decd0089b791888a93e2600811a157c4edccb9⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107387,0x8f6b3237fb78406008f757b42774eacc00000000000000000008bbab636c2f5d52008bf7517238163170000000000000000000853d497d01a6065008732819fabd08470099326cf93380047009371ced10c14c1b0097656144e1f12d700919ff86d936152100956c789df62a41a008f7c89e9d7d5948009337d72ee0aa0ae008d0f833c9525fc5008f6d6e9cc839a760087a199cbf9ee27400872ae603d10cdda007d6fa41170dd0f6⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106795,0x8bb6c1054eb3133000000000000000000000000000000000000891dc44b665e64100000000000000000000000000000000000081b672bd65eb645009562c758979a4d0008fac775f6b6a7f80093a012a1926a764008de55a24ad666c10091ac3f46eaf7568008bc0448d381c2d0008f731716a7622d300893e7a5dc29898f008bb4c46523b9d340083a3cbfeb3bc3930081f381f9db9556900753e73ec0134f9e⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106621,0x91923011fe42978008be57b33fc27911008fd767cda74f90a008b127b9e737d573008de1a3a525fe08e0087f34675d1c96e4008b960eeb2be0c8f00854a005eb70cef20087b0584d538a751007f0ed33cf7bc7450079d7751405c85d2006d8aad3d0284f1a⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107870,0x83d44d1209c61de0083eb62a495729310083f874a978671e2007faf11ce11f31f000810fc0b5b3f1cb300812b6e10fc2239300755cacc5117e0f000799cb9d8333c186007b19dbb544c42cd008dbf49a0cdd322900890ca1223c3e8bf008d0180c22a8aa41008728e1cfefa97710089fad460d1e5b9e008500ae49279aed500878ccad6ecdae5a00813cea40d79d20e008360402985838ff007b467d947585d9d00717dfe16bd4ff9e00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109827,0x7fda838ad7cccba007fef7f9f292ffb100000000000000000007bb69b42174e08d007d13143a39e28ec00000000000000000007106a2feff00bfc0075a99711833a10f0089d71a25eea4b85008518ca4b8d3b04a008909f691a56d85000832fb2247d037a70085ff8924036e943007ffd6e4ec3fc9a400838c07e8c668806007d357bbbae44153007f7a61f9bfd799f007750f47e14639b40000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111101,0x7be408e1d44d40100000000000000000000000000000000000077e5a5fe8ad50700000000000000000000000000000000000006d0ed2a0a10f9a30085dd70e459ca21200811b2c325ee07da00850a82c0fdb3770007f2ebaffa78c8120081fad5c23229691007bf4cfcbe651358007f85e348a1674bf007926cfc8bcb0f54007b77ef79409212a0071fcc88044585f20000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112078,0x81d844f1b061a38007d170e2a574b692008104d8ffac9f67c007b269f6fc3faf82007de70b3c6e7c99e0077d9d0f2ca45c60007b679756924035f0073f011885a8be9f007731c764befcdd9006943c32c6890edb0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 47035883314875724434986338443581830715440766139516002216933608

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N56
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
