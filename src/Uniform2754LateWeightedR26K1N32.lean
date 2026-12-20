import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N32

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,32,26⟩
def factors := Factors.ofNum 5351 10066 6042

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d53c237305be85d00d53c237305be85d0000000000000000000d73c237305be85d00d73c237305be85d0000000000000000000d93c237305be85d00d93c237305be85d00d18b2c4fc72e27500d13c237305be85d00d38b2c4fc72e27500d33c237305be85d00d58b2c4fc72e27500d53c237305be85d00d78b2c4fc72e27500d73c237305be85d00d98b2c4fc72e27500d93c237305be85d00db8b2c4fc72e27500d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨580,65538,0xd5c0b41f70ddd3a000000000000000000000000000000000000d7238f41c494d62000000000000000000000000000000000000d7501d72fce3e6500d90513973bcb64100d3fb8d4d7db5a8100d95c77fcb63ea9700d552dad8638bb1000d9d06a0b876a7c500d5c135d54e13f6d00db344399cb4f04200d72532195a32aa300db8fe30180bb9b900d75c3d7428fd76700db9d13a660af32100cfc5d3525144098000000000000000000000000000000000000d9118b2d27e16bc000000000000000000000000000000000000d9635151c0b10b8000000000000000000000000000000000000d998f48d020ff8d00d75dfe71ece208100d735990e63edae900d7d31c44f9d46b600d79d4904579fd7500d937208b347d23000d911dade2bb1d6900d99c7510090bb5200d96553f9c778ca700db09ab18370cfd000d9a7daa072d022000d9fe9ad3d60f37f00d1d47835a33e9d5⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨847,65538,0xd97940d9111c8e900d938237dd95920800d998bb037c01e3d00d94f3a9be96585e00d9a80c42ae02d3700d9511b50b18f21c00d9947961443942a00d92930a4f5d60c500d92bc3028cb741d00d71f7c1cfc6ae6a00d32b684ffb0e95500cdd0405161bfed2⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨452,69766,0xd79431053849b0100d79a27eaab0abe900d79e12bd0ce004900d5c54317824376d00d5ef495e24a366400d7039da4aefdacd00cf335c6be21def800d1e19d04db3009b00d349ccb51d491f400dd50acf6340f66e00d925ada5ed3634700dd32ce3d4911cd100d90706900c991ce00dd01ad29c5d2fb600d7a0bdf44a3503f00db792ad46846aa300d70b368e7ff148d00d98d24b4faee24300d380439a2d8668f00d1e322352b9183a00c91563d0a1d5b4100d79530e4650dc2c00d79b27c9d7ced1400d79f129c39a417500d5c6bb03ac4ccde00d5f0c14a4eacbd600d704599ac40258600cf398de20c8349500d1e4b5bff062b6900d34b5912a7e275b00dbcd9610de1bd8000d9264f6cc806e8200dba60bc5218d87700d9079c906db7f4300db63a4667e5439c00d7a1bdd376f916a00db05934ca48381700d70bf28494f5f4700d9149f5a63f799c00d381cff7b81fbf400d13a2a4ea27827300c91d4ac40b8025e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨610,77608,0xd567fb363f0efb100d56dcadc9e2c0870000000000000000000d35b3f900c0d9a700d37b6f257c399960000000000000000000cbb1046725d4b3200cf1e0343b2544e400db9578e141ba7b400d75473248921d1100db4a184378505fc00d70ec4b38230a0e00d9e6b7cb5653ca700d571cd2c667c3ed00d93431ec3bf2bdc00d390a0d41dc1a8f00d710e32368f16d900cfafd0ce75f35d200cd7e6982d251c6800c52e8ae41bb0fbc0000000000000000000d569e439e3fe21600d56fb6d5a3e249d0000000000000000000d35d87d5aae52a900d37dc67cc164a730000000000000000000cbbc64e33a7563400cf2155790f61dd800db17fca669bcc5b00d756050fa316bda00d9c9d69b7b5a3e200d710125ed92172400d952b138ebe770100d573bb296b52af900d7af30d7a050ffa00d39301bb5006b3600d57fb2b4af59b0200cfb36dbbbe12f4100cd0d1dad1b886bd00c5236e053275850⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨639,83107,0xd30f0718cd5b651000000000000000000000000000000000000cfde08710d9750e000000000000000000000000000000000000c958cbc6c71128300d971df4406c806200d52e9e0065d10fc00d9181874cc7042400d3bdcbe57462b6b00d77a9308a9baf0800d3130485d195ded00d5af381d96239cc00d1036739916cac700d34616d349ef19700cb895d9946d03f900c9a6c5200466c5600c106e0f184d32de000000000000000000000000000000000000d311490bcea94fe000000000000000000000000000000000000cfe2a947a4e3431000000000000000000000000000000000000c95fc5fca424eba00d9009fbb7b4526300d530d836ed6b1b900d786989b02916a400d3c13848e802eb400d708f52faaedc1100d3154ae9698e96c00d52fb39d7263dc300d105cbea502731400d1cec45c0825e8e00cb8dedb5a41a59800c92d931ccf9a0cc00c105365a4bd8bb4⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨713,87384,0xd58956912aeae3b00d1c9d91f0473c8a00d51b7e98e14036b00d13da3571e9082900d365ee90a985ea300cf66ab1713e782e00d1736235ace358d00cd23d5d708a090c00cdd9cb2c413d03400c70e0b3dce3cdaa00c518fb33bb4f49100bb6b863d2ce5611⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨597,91342,0xcb7c52365e40bf400cb890353f8d704100cb915941159702c00c7b4173579f51dc00c903500a4400d1e00c91ad382eb9c7fe3ebf4f2da83b1833b00c1d05c2878c082d00c33bc624f4a638900d37cb305103aa0f00cf2bff6296e96ba00d3036608898906100cd892516e0e0d9c00d12fad744da9ef000cb97071578fe07200cf19b64bc6a438200c929bf408666e0900cb228f5e209739e00c36eef2995364b200c145fa8e3b61ccd00b7cd9fc7c83bf7300cb7f8f0e82807a600cb8c402c1d16bf200cb94961939d6bde00c7b9c874cc92c9300c90628a9ed4fa7900c91dac2294eb5583ebf6a76e2815bb1a00c1d95e6a725d83100c3404745f174b8900d37618b247a436700cf2e0c4ad6b67a900d30097ef3ee035a00cd8bec81fd9bf3000d12e25be57c0af800cb9a43ed9d3dc2500cf1bb41861ba28f00c92c97e02fb5b6300cb2e7310acaf94c00c373704a9204cb300c14e1b8923e549400b7d9e284cc981e9⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨636,94551,0xc79e73fb58fe1e800c7ac16fa1dcd0660000000000000000000c3e1e1146401b2d00c51df2e59477cae0000000000000000000bbf0f2dbe35cc6b00bf217ec16433e6d00cfc26d1f3d4566b00cb5dec68b13a0b500cf283e3c176dc7600c9b9aead934c8cc00cd4dd391eade2ce00c7b597c8649253700cb2f8446f24852d00c53c05be301dc0000c756ddbab68ef9a00bfab948f7ca41c800bd85a66b942e3b100b50ee34777fa2e00000000000000000000c7a5d00b721600600c7b38634f4ff2630000000000000000000c3edf705885866b00c524384829b816b0000000000000000000bd11c844aa940b600bf2cd560a902a6100cfbbb308b82665500cb6301ba19cc80800cf25d45ac724d3d00c9c06c2541e140300cd4cd8cd271a8fc00c7bd14122a1173700cb3194779a2ad4600c54270320cffd9900c75fddee910209500bfb7c48ec9cfe2100bd8e6bd274bb4d800b51aac2ffb0ef41⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨673,96189,0xc3c9511552df1e0000000000000000000000000000000000000c12299ce29b7017000000000000000000000000000000000000b988d2a35401e9100cbf40c71e0a0bbe00c781af1fd2ce02f00cb43bdcdc412c0900c5df68b42d9e4d200c9682a52bc10ffe00c3d54372f5b621c00c74728531a1201a00c14f2c2839288ce00c37c6bcdb4ecdae00bb9649b61869cb100b9b1d22b9d0d14100b102774e8324667000000000000000000000000000000000000c3df1ee5517acbb000000000000000000000000000000000000c1355321acbb702000000000000000000000000000000000000b9d489ca4e8eba100cfb03b61cef1ef600c790efba0aec06800cf17d5e8042355700c5f347c101b2d1a00cd3751d5539f91c00c3eb368f02d387f00cb1ac9d314e0e0700c1625e1f06c07f600c748d40ee70b5ba00bbbd0bf252a901c00bd76fc72c2d875f00b135be16ab43e6a⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1595,96918,0xcbd36601c521e2600c3bc565003226b600cb2c445f63dc8b400c313265af4c3bb600c94a9ec05092bb300c10c7436068051800c7266421c5a2d1500bd7476e6a912ee300c343643d83eac5600b7806d69bef283e00b961445be350cfc00ad27cf2a2d7feff⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨937,118080,0xbf02a6cbae787ca00bf0d3dd7931ddac00bf1432613e798b600b9d5ba4b8f86c5500bb17cedac144eef00bb316aa63beacf33eb163e16fc22018b00b3b4ccae2f426be00b52821be38dd8c600c92f5189d9e0d1e00c367803732d250900c73fad00f3accb800c169ed76b2f3f0a00c51cf84930fb76a00bf18ef72c4f4e8900c19761506f398df00bb41aab8bfd468d00bd5a9f158a1256800b557b457dceb44800b36d5d75b572c0000a963ce5e18d711d⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨297,115269,0xbb060ab6ca3a22d00bb101028fec438b0000000000000000000b5ff62dcc57b2c900b73080dd430048f0000000000000000000add3d07caea457f00b1083594e516e3800c51ecc0410a7c5700bf4fff129f2282f00c3358336fe3370000bd5af65a2b83e7900c11cabfcb4ed5da00bb1711625ffaa3900bdac5392d06740000b7511faf97b583d00b99be54654806b800b1891536bec0ebd00af7c5bc41334fea00a58285ec56aca8f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨325,113534,0xb718082d0a8b9f7000000000000000000000000000000000000b3301147a106c51000000000000000000000000000000000000ab5c8455862f75200c11ad31d4f6da0500bb4b2cbd86256a700bf366ccbf10eec500b95c9ffc4045d1100bd2452a4b1d7a5800b720242966b14a100b9c4e2307e3353a00b3601e64a16fee400b5c459b4ed9f34e00ad6a735009642d700ab99b069fd5160500a163de1aa01c611⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨353,112688,0xbd22e715f4c9f6200b75317e80e8398d00bb4179207c7b43700b567642d4b9c1da00b93018bead57ba700b3294fee272fa7300b5d1dfc186c44a300af5839bffbd64a300b1b647a63e73b8b00a9033171f45bb3400a78032a5c706b51009d06631ce383e97⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨312,113342,0xaf12fcfe8a5649800af1d824ba3ee39e00af246b2dbbac6ed00a9f5eacf799f4d700ab2ba25e489761000ab475e747e31da73ea1386f703ce4d7d00a3b6abf9d4604e800a52b922aaff98da00b93050b20b5e44800b35ee69da3ccf6800b74d1db9fbfca7a00b16f3ac7ea1cfff00b534ca0ee1c890300af29204e91517e600b1c525c5eebb8d000ab58f7ea5eb933500ad7b684a989767e00a55caced57c49b700a3519823d5fcf2800995a769275c0a00⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨261,114217,0xab1b31a0fd7e53a00ab259104b52ab7e0000000000000000000a70eb3817b47f0f00a7434a7d53e479000000000000000000009dcdfd006a1f53e00a10d0b3403452eb00b538f34031de7dd00af650074da3c85300b3546760138e7df00ad739da0386658900b13b425442b85ef00ab2ccf392287b8900add889432bb9eba00a766724afbc523b00a9ba7087345971400a190eafbd3bf293009f929a9531010a200959090be68fdc8d⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨286,114335,0xa72f140448c84b6000000000000000000000000000000000000a340c6d4b061f0f0000000000000000000000000000000000009b636e52942270400b14274681bde9a800ab6d6435549e90a00af5f1088e59d5f100a97d5ea22eb730700ad474c99d0c8c0900a737a90b0d85bc800a9f2abf3002c3b600a3744e0dff2422600a5e539450d4c85a009d74bb194f1e303009bbcef80a5d1ba2009175ac9644eaea3⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114376,0xad50b263d34ad3b00a77adefbf90537800ab6e56ec52b627500a58b2bbeb72df2800a954b1652cc7c0d00a34114bf9581ec100a5ff931d2e1d6fa009f6b46d465aadca00a1d6d5ad7fbabf500990b9fee8c80d5f0097932961f32a831008d09c1e0aeac438⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115093,0x9f2bde706bb8d85009f36bf0990b415c009f3e015695f9207009b135b5f2769e64009b44e751c23c574009b60e9d12dd3893009173ad3402fbd890093ee3a3cb0096740095445e30b95f62200a95d8d950983b2100a38850199717cd400a778b6fd18de15000a1940fb6b8ced7200a5580fc400c379a009f42cff698271c600a1f154f3877c6a9009b72842055a1098009d9d77aeb37110a0095755db50c7625c00935b4d6ab5513830089721e22cbd087f⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115504,0x9b2e0657c7d823e009b38f1534e0d03d0000000000000000000971e80e5a953cff0097554422a7e1a5400000000000000000008d8144245fa61b3009112203cacc973e00a55be1806a7c965009f853a561d6391900a375b0dadedea03009d90087b213cfca00a1561098dd509f4009b40768686e738e009dfa61bb0f326ad009779447acb3e1db0099d3623b49a09a4009198a8f2a2c4fdc008dfe35f134ff25b007f4d484f9f4cb7b⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115279,0x97343cfa8e5c5a1000000000000000000000000000000000000933b606351e5463000000000000000000000000000000000000898ea847a2c766100a154a0fb8fb523f009b7cf51e6bf183c009f6ef72befa96c500998939648414e58009d521fa2020fdcb00973d19b72b4ad700099fa9de8d6652f50093710cc9e21a8040095da97bf23d64de008d43c0e3341d9b70085130f70b43a23400770fd4fa2e7ccfa⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115243,0x9d4e85fc3de2fe00097762a92729d477009b67e8ddfdecd580095813689b03634500994921c58e1a8a4009331e6e20893b3a0095deb49c441c008008f4467fd76b44c50091913f48a9e01a50085d08ce213d8693007b15179213c1c6000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116612,0x8de7f3e8d6c148b008f021eb3ad2690c008f0a20c7d63f4e2008953f8615b21c090089c27ff6a93f02c0089f8ea68dff0c0b007d1f0246804373b00815ef8006c17a200081e07784dc943a5009942e36268df662009367515d71a8c4600975533ced76faec0091693eb6699457800952bb7ba48727ef008f0f95a9a5c57fd00918fbeba03445da008b0da57f49d7ab1008bfa47d0208b258008316833de1d1a380000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118773,0x89a9fc357aa5eb00089c175233736853000000000000000000085190d4c0238b6100857fb4a4d6292a5000000000000000000077b05fe0e0d85cf007d69e873ccf15f4009527c275fab9ead008f46826175ff7840093323d070aa4003008d40c934d5d57d40091061eba43ea8130089d100a1daa27a5008d57e6095131cb60085beebd7e1137ef0087dd97439017453007f1f318cf406e690000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120404,0x85775ec7e7fa7820000000000000000000000000000000000008110719423ddde100000000000000000000000000000000000073bdd9e1d94167300910410b2ce5ebe8008b1d63e0c7cf9e7008f098d209c261e000891439fada0ce80008bbfa9a6bb9630e00858845cd6f736f6008923813867a9f68008169a670d400c300083ae545d44a73250079b0a71909d9c750000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,121619,0x8bbccb577e836650085e5f28003f5d060089c11531bbd2a3f0083d04b082e656630087742b038e550250081410a5de57483b0083d60ae418862b8007d04667e1d6c7d5007f48f47625b695500710a809be37ce0d0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1327799340787420196283594301376057288570863125159011299683074044

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N32
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
