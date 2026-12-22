import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N63

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,63,30⟩
def factors := Factors.ofNum 4272 5185 4438

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d345afa23d4f15e00d345afa23d4f15e0000000000000000000d545afa23d4f15e00d545afa23d4f15e0000000000000000000d745afa23d4f15e00d745afa23d4f15e00cf971b8acca2db600cf45afa23d4f15e00d1971b8acca2db600d145afa23d4f15e00d3971b8acca2db600d345afa23d4f15e00d5971b8acca2db600d545afa23d4f15e00d7971b8acca2db600d745afa23d4f15e00d9971b8acca2db600d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨51,65538,0xd5d26cd4e1096ac000000000000000000000000000000000000d72fdffb3424be7000000000000000000000000000000000000d762a60ea1ead0100d90f4017c2f91ea00d50798495581b9000d96a0e4ffcbccf700d55ffaf52ff79c600d9e2bee68a1de9200d5d2ee8abe3f8de00db40fa6816fc13400d73182d2c9c292800dba2ec87f387a3200d76ec60fce0460300dbbf1367b30acb500d1ee5d998e4728b000000000000000000000000000000000000d722acc447bfc73000000000000000000000000000000000000d77a82647735519000000000000000000000000000000000000d7b898727a6d9be00d5769da9ae6f4a200d548bccc7cd42e100d5f3fb1cf97a37400d5b6dcaa6566bd900d74d2e475718e9600d722fedd6b6af3300d7ba78a44b7f74a00d77c94977e0a6bd00d91ed61e4f36fab00d7c7f1b5f650b7e00d91e7cf816e21b500d30baf9077e2fef⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨147,65538,0xd79fa3fe430f49200d757056725cf86a00d7c4522536bd40000d7725b72c9ac5f300d7d956a0926481e00d778891be6489ed00d7cc056b704000000d754d235d0580fb00d7693d83ed1907900d5786e88aca135500d372dc0bed6c98500cf86a12e0b18af6⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,68980,0xd5efe1f98071fbc00d5f68b75ef60a6500d5faeb933d2bf0800d52da73fd0327b800d545c01c38a088500d5537b0b05e251a00cf720b0e4cca1a000d18fb7ff9b1938700d3021f7880146cd00db875510dd3845b00d7568946847aa0e00db69ee2d1fec98b00d738073752ae8df00db376d4c44ed53b00d5fde6b39e8398100d9dc138300cff0200d55c317e4e8a43200d914c49b536f20a00d325c7dd069ac7c00d3781f4d52419af00c987f3681a2eadd00d5ecb9471a892d900d5f362c38977d8300d5f7c2e0d74322500d52b41ce936c39200d5435aaafbda45e00d5511599c91c0f400cf66df05167f4a200d18a21fafff3d0a00d1fea8ec650371d00d91425d2ce731b200d7548d57e11b38700d90027af9381ea600d73631595f8ad9100d7ba083cdd32a1800d5fabe01389ac9f00d75326dc8a9dc6400d559cc0d11c400a00d58ab8a15ba4d2f00d322fcdab90813c00cfefb5ebf0c464100c96ff2e84f30bcc⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨620,76157,0xd3ed592a87902fe00d3f45a49438b9430000000000000000000d304fa7a298a0b100d3191b895ded7c30000000000000000000cd0d1db00e3d19100cf07ef83cfc86ef00db009aac117c10900d5b1c4b8b4e0d5700d9ab9f7389829d100d562213ae7610f100d9464a69497462400d3f92e35441817200d7b3837726d6baa00d3265285f6caee500d5a786e109b80bc00cf6f592a739d02400cf06c2c8bd551cb00c5d36537ad03e5d0000000000000000000d3e624efb73da7f00d3ed1cb4b70b2850000000000000000000d1ffc759d3bdf2700d313ec2515224ab0000000000000000000cbf0633b999bac700cdf93a7d164640e00d76c98643d93ce400d5ac6f8d580b13e00d730f2f8091d51800d55d8fb875818a700d5d2b73e282e07900d3f1ea41e1a8e2600d538d1e9c41d0d300d321138713671d300d3310dd202e80b900cf63801c117f26600cb6d2dcbf6c1e8f00c57915c5a8a2a43⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨490,81353,0xd19bfe1b7be26a5000000000000000000000000000000000000cf8ca634a369e80000000000000000000000000000000000000c9c390ba39a47e600d9020caf2dba4ca00d3a9b93cd6cb4ca00d7912964064398200d342d2de48d42c400d7194709d0b671900d1a1452834cd4fd00d551e395eac7a3c00cfa860b4f7eb80b00d3193af5b878bb200cb8d1f2eccd8fca00cb3ea52318305ff00c1d483c72c2b52a000000000000000000000000000000000000d190e7417cf3de2000000000000000000000000000000000000cf7de7146724c2f000000000000000000000000000000000000c98efda0ee6cf4900d5704ef15241c5900d3a0c9de379482200d51f90b0fc7e24a00d33b74384d51e9200d3949c0f808e70f00d1961deba60c33300d1e8b361fd927eb00cf994da6184fa2f00cf98e09337f232000cb6fe450525e21600c7bf478bbaee0ee00c1764600f26d603⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨429,85575,0xd3375947315e70300d154207ecf72dac00d1cd046f3894dc600cfe4997a3bdf88500d12eba1dfca7e5d00cf1da89df34000500cf4da1212124d7500cbf62dd916ab12800cbe2313a428a3cc00c73dace9fdeab0900c3fcd48bbbb206d00bd3b2a615ef2a86⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨295,89388,0xcb516cd82d9846700cb5b8893f29acb600cb622c20938eea000c7b893948341ba800c7ff967570db7d900c914064494908737cbffc9678074cf3400c32b79d55790ff600c38dd089501783e00d332a8bc0c308e500cde7631cd2409ad00d1acc6b4416958400cd48e6254c9167f00d10508ab9eb7ec900cb66b204d1eabc900cf024b8cb3d8ea100c920dcb3349f31a00cb37e3b8094c72d00c3c9ffaa0514cb800c31562838b2b2f800b9ce172f337992300cb5241b62890c5300cb5c5d71ed934a100cb6300fe8e8768b00c7ba21112f1ef6c00c90091f90e5c5cf00c914cd02ea7f2557cc10306e3a8a3dc100c32d08b4046cbb600c38f5f67fcf33ff00d18a58e846f13ec00cde8678c1142ee000d1155e3c1a76fc500cd49985dc43d49000cf53750bcf4425d00cb6786e2cce33b500cd5350764c8e4dc00c921a3718a8dcfa00c9a32eebbcbad8200c3cb8e88b1f087900c170f2326ae635a00b9d2b2c4c9baaab⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨406,92199,0xc79c5d725dac5ca00c7a806305018e4a0000000000000000000c5170b14370683b00c540638907043f30000000000000000000bdb12229db2fb9600bf9f20f8681f7f300cf8f16b63a0204900cb392f0d78be47800cf0e98ca22baac500c9998034bda8a9b00cd3faaee55da80000c7b02302db5c47d00cb39184c25aacc800c55bed2aaef0a3900c798c3927fcffe300c12344993cc718100bf856467da7576a00b736355b658f0830000000000000000000c79e1e6a51c9d3e00c7a9cc146f8b7120000000000000000000c5183b9dd02567100c541a40190ebe7a0000000000000000000bdae0aaaf01c72e00bfa01a46f4a288c00cf012a41d25829700cb3a7f256b667a000cd5ee3723227f8400c99b3420911d16e00cba05d26694ff6a00c7b1ec41864c32100c99b00c53633aa100c55d37bf924bb6400c70fb3c2b63149400c123e6d8e694df300bf04dbfdf6bada200b72438eb857c84c⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨464,93392,0xc3ff926a804317c000000000000000000000000000000000000c176d3bda9e4cee000000000000000000000000000000000000bb73b597605239300cbecdef44ebfd8f00c780bced000c47900cb4a889591a307e00c5f205b9eaaf49b00c983b12cdb2cc9d00c50559a08faea4f00c77ca259001f02500c1a2b4f95a35aed00c3f93c978b51d2400bd3e48953cc9b0d00bbe3e6219b1ef6f00b3646b799ad4eb1000000000000000000000000000000000000c5064bc988d8124000000000000000000000000000000000000c1821102e4020c4000000000000000000000000000000000000bb86fbd75301f9c00cf1731fbdc6be4f00c789d8d376b405500cd76790db3a73c100c5fdcbcce3f7fa200cbb73ad259af96300c50be0b88acce6000c9af3bcde4eb21d00c1ae0d2d3691f4a00c71e3336c84785800bd49324e937a2ee00bf121ce8a162f6600b35b7e91384abe1⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨967,93829,0xcb52dcd31d4c08a00c3e6efee977fc3200c9c440d26efc0b800c339fe15498a65c00c9074e01c5700e600c147cab5d2f4d0e00c5fca560660962d00bdfe18a7fb125d300c341fe16ebab09900b956b36a5e0a15000bb33eb3392f8a0600afa3a2a25ee2f75⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨593,99501,0xbda129466e0dbdb00bdae5224fd12c9a00bdb6f6b8b64142500bb00de0d2f05db900bb281947147ccfb00bb3e73c559eeecf00b361f2aa7cac77d00b566f7383677d7400b5d59c0a6a1afeb00c711ca1d0a38e4f00c17785b4a7912f800c5582a04ba0f76000bfc6f07d01818c800c37844506fb2e7900bdbcda22ad070dc00c153470dd1ec82f00bb4ca30f56d5e3a00bd8c99780dd537b00b70ca98891332f600b59a6763713792e00ad38f61d668f3d1⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨319,100625,0xbb030c7cdab49e200bb0a61dfbcd588f0000000000000000000b752db533fa412e00b7819ec42dac2ba0000000000000000000b11531e51fbfcbd00b1f634d514284f400c356ae6839dd7ea00bdcd2bb6d4ca36600c1aac8983c8af7d00bd153ec2d1a707400bfd1a53502eeda900bb0f7d226ee2ba800bdabeb2d1f55ded00b7a0bb7bcadb15700bb0f48102b4336d00b35b5b11e2ac1f700b312247fc4f53c200a97c96b0590d62c⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨376,100784,0xb74bf4e1dd4e60f000000000000000000000000000000000000b3d490b5cfd774a000000000000000000000000000000000000add41f4899203fa00bfab626428ae5b300bb1d2f9ee9da01e00bf0a39e6008611800b957909ff01355500bd23eef89a5efb300b752f378079ccff00bb0edc45ec69de600b503b05b17c8bfa00b75a0f99064f2c900af832024b98be2700af4e0c5e1722c0b00a5aa5a9e0535576⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨456,101020,0xbd0e850e54a9b0900b7656ce74d410b900bb4ff76d4ae809c00b5ad056abba3d3a00b96e0d3fdf8a12900b3a310b517103cc00b74d33243b31dcf00b132dab4755153b00b3929643a4f1a5500ab80a97ef82c6b500ab7b2ccaa54c57800a1a85904f493487⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨316,102157,0xafd859f475cfa9a00afe72e323d239d200aff0eb757eb4f2500ad1a90f4328182e00ad45f513ccf204400ad5eae55a4916e07ca568b3f56253be600a778bfb0110175300a7efd2db11f0fc500b957b523025f57a00b3bf1af4b57965300b7a4e8e34aeb58c00b307f3bce92bb8b00b5c0a0dc92f0dd500aff78e1a26f187f00b38a2c65280e5bf00ad6e5ea779cb83e00afbe769a6355e0100a91c596774a60dc00a7bb9243cc05184009f36d9d8e65ad2f⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨288,103088,0xad246006c1d509300ad2caa4b36aa4700000000000000000000a973666d4f4087c00a9a6ffab1c9e71d0000000000000000000a32b1981872683a00a509feaba95684c00b5a96560014d69400b1118e816bc5ec400b5029085d29b62d00af40fefe048c25d00b3132fbe9525b4600ad326ff809607bc00afec96633e9ca2b00a9c954e054e01f400ad2edebf01ff19400a570ae055fa26f100a52de8ec3253d70009b9326ba9b14dc9⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨347,103205,0xa975bc921e37fd7000000000000000000000000000000000000a700dcc6e229cea0000000000000000000000000000000000009ffe2248bdd83ad00b30833be082c99b00ad5149d11fe7b9500b14164e1235361c00ab8ca8a358ccfeb00af57e1d708c4a9900a97da2d9175651e00ad370a3a645c13a00a71cd508095c37c00a98312abd2e008b00a19ea3fedde147200a17641de146c62a0097ce0112368dd2e⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨413,103382,0xaf4d7a7dfa42b7500a9a5e6bfe43413400ad94b88814f3e0200a7eed15e3fcb7ff00abaed8dce2ff79b00a5d8393a550f96e00a97f4a2b382aafd00a352350dc87d7ec00a5c5ef426dfe438009da7b7cd562f179009db302623558f6e0093df6077ab21175⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨272,104400,0xa30c4dc6735184200a314a8abfb6dca800a31a25701b853e3009f3da604e759ba0009f6d791e43dbada009f88b911acbbdd27c97a2782dffae8880099a942ffe2cce7a009b16369b644017a00aba7bbe1dba2a5100a708589a3b6f0a400a9fbfe18ad1533a00a53198fde22852600a90943050f57a8700a31de27ee3ef16300a5c9dce531979f9009f9a03c1dd7371500a301193882419de009b3e59ae2b36360009b0a6eed44b58d600916d9245515ce91⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨255,105126,0x9f50592cc15f820009f59bd7e4f7670300000000000000000009ba8f8b293e4403009be25711bf3e83a00000000000000000009561b006ba7c83a0097333de98803b7f00a907322d4f8f98c00a3454e6d32985a400a739fcbdcab451f00a176c5460954e5f00a54881f76b752a2009f60475c44b8fbc00a321f322b92de10009d043f9a6b7be00009f626b440ba5fa50097a551df715491f009771bf6f85a6cef008de471c8d8b8fc1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨313,105032,0x9bb43f4783ffeef000000000000000000000000000000000000992ab582c1c822600000000000000000000000000000000000093325ef86243e4700a54998ded691bd3009f95057987944dd00a38a4f95c66ea0b009dd4b5f1db0793c00a19fc8ffe3e1129009bbd46f45393bfc009f73d95f819a6d600994a1cdcb7f97a5009bcd250bd12fff50093e6d52b174979b0093d57b8d99a086c008b1b8326dc92406⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105041,0xa1a479fa940c714009d00656c151b789009ff6b1242a5b6c2009b286d2d60003a6009f0833c37bf1e9f009917f1a32cbdd68009bd1f170615bb8c00958fe807b446d680099141e72dd90f10009100d9e1e6290a0009114bc888c453d7008717cc2c06b2d30⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105627,0x9537910072ce0440095410cd5c8c3ad0009547610c8c18c0d00916d845a84387c40091a40f3dc03742a0091c2e4c0090c9c300894d52f30a35f95008bcea2f4be05018008d317664fb27858009f024af4913000e009939c564e41f512009d319d9de9db8c3009766177af4c1fdf009b3b7c28b0dfd7d00954b920162df5ff00990d5a9110550400091d6456fcccb8b800952aa0672ab05f0008d607cf4170bff6008b8c1ba2d41b8a4007f5034c1b51501a⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106223,0x916560287b192b400917003f2b8b407800000000000000000008daa27d7bcc6797008deb32d8a83aa9d00000000000000000008527860df984e2b0087e5b9b2cf79267009b283eb1574297500956697dba35593200995cb3c29cf27c90093975bde4106383009766edfd630467b009177507c723de1f00953542dd50f2887008f0ae907705133c0091642f1f4f9561d008972ec01d176d590083e5f31ba892aea0077b4b6a070c0250⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106492,0x8d9a001fc92ddfc00000000000000000000000000000000000089f4e13542763150000000000000000000000000000000000008129ab4eee5a50800975032d37844cd50091967df620fb30500958a62447da18fb008fcc033ec63005a009393832142c2027008da392134f00c7f00915654706f4a010008b1c5f4d0f73660008d74ca44e5ac3ba00851c2f282446fdf007ba4c698a29e49400000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107436,0x9376c777cafa6c3008dc377e592e393e0091b212115497e8b008bf6b63305065d3008fb0b1612abddd10089b8cf4e5129241008d59ded19eddebf00870730147972c8800893ccff590fb61e007d59f21d9eb68b50000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109979,0x8572be5ce3d930e0085871febad87562008592aa1e664f29100810de3493807de00081678f3c53a47e7008193b4e14c48d0d0073ab770c36555ab0079055cddcd5bd5e007965cc7452fee1d008f8d853036cb3ab0089da273fed1717f008dbe229576a9f5f0087fbbd8f199da9d008ba2fa54ea1ba8600859a870ca726f0100892a21e08ec9e540081af98b6ed1a0430083813ac2907dcbd00799ecf991c72fac0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113391,0x8146fa5af48376200815863ec9a13d1b00000000000000000007bb2e3ba219ec9d007d2c3b2f38ed55f00000000000000000006f41fc1ac267dcb00750d82552e405f0008b823bba20fad1a0085c6b0c63a9e9dc0089a2d9282130e430083d44551f4744cb008777c7aef283788008163ee75552d9bc00850036e35740d52007d5f34505a66bc4007f651468ff84acd0075abbd7559e864f0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116105,0x7d1e43243477f26000000000000000000000000000000000000779d40b8416f1350000000000000000000000000000000000006b4c0549471e42000875d88b5cc74d2f0081974429443f29c008571c62447256b6007f983ebd215e34c00834233d3c0a182a007d2afefbb0ea538007fadb63d7e5816e00791614d93b43b4d007b3cf21b5eab67b00714231240ee98810000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118081,0x832d4f83697ee30007d5c79e87f5434a008138f2dd1810dbd007b56286356d0f06007f09d9ed0097a500077e3483c2995104007b55451045f7098007386a5325ad0db50075df9b4eccdf31400678cec4debd84230000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2415328313417552301249408034510894948352756641656635652980209983

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N63
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
