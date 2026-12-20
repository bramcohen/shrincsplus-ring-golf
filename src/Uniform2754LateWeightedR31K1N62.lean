import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N62

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,62,31⟩
def factors := Factors.ofNum 4275 5201 4442

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d346b0ea93fffca00d346b0ea93fffca00d346b0ea93fffca00d546b0ea93fffca00d546b0ea93fffca00d546b0ea93fffca00d746b0ea93fffca00d746b0ea93fffca00d746b0ea93fffca00cf985d2538fffbd00cf46b0ea93fffca00d1985d2538fffbd00d146b0ea93fffca00d3985d2538fffbd00d346b0ea93fffca00d5985d2538fffbd00d546b0ea93fffca00d7985d2538fffbd00d746b0ea93fffca00d9985d2538fffbd00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨53,65538,0xd5d113f898ab2a200d5d1d25c0d1743b0000000000000000000d72cdf38f678f1800d72f7344fb6faaa0000000000000000000d74e2dee194aea200d761fdc396112d300d90ee8859a06d3b00d5074375f1a58b400d96998feb3927db00d55f893463301ad00d9e21fb1ccd00d400d5d25411ea4d66d00db408a8dd4f69cb00d731161c910d7eb00dba24019190bb1200d76e1dc4c22abd600dbbdceb143b85e000d1e462eb4f238290000000000000000000d722cae1ae2f85600d72343c1c2b1c700000000000000000000d777f72b834163300d77b3d48064eeba0000000000000000000d7a01946c9c076900d7b9415dce7ff6200d5774c458be7a3600d5496aa65647bc500d5f4e3927e4fdda00d5b7c411d314d3200d74dc7370a88a1300d723961bc14b8e000d7bb3b3df55bea900d77d511de4b9a3c00d91f41486da55de00d7c8a6c14b8f2bc00d91e7e6391a451900d306e5645b22c33⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨67,65538,0xd7328a3da0a11b1000000000000000000000000000000000000d71276665246604000000000000000000000000000000000000d50ce66ddf090d200db3064631f90a9300d717cfb6ff82d5200db4ae421a47d83300d72e36018fa28db00db59d0f4d148a6200d7337e2a89dd8b900db4f54291f4ab3a00d716c079e922c2600db07fb3f7183fba00d537931c090ae5900d7208a49f657a9300cf515ca7c204ba2000000000000000000000000000000000000d77f48fbf5ede41000000000000000000000000000000000000d756bee6ed59caf000000000000000000000000000000000000d54c56e5d40007f00d7aac18c79f861000d75e22e9fcc3d2000d7d08833032da8600d77a1482a4a597900d7e63c56b72107500d7807eb6f8d632c00d7d89c6819f827c00d75c31366d1901500d773635e663eb9800d58286c9ba36ffd00d3823bbd077649a00cf975d86124d193⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨180,68956,0xd7c2b3a5f69ceba00d75f4075a10613f00d7a2f7e57fddcb200d740bb7bca94fd100d76b1a5320d01e900d7074f75063ed0700d71951836c9200600d56ad5fd24007df00d54d6238e53bfe800d3244a63b2054cc00cfec6b155adc63300cb52a1776d7b609⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨340,76054,0xd3f7ba053e5e87400d50085a6ff36fbf00d50394f20f3084300d1ffb96bf79511800d3198409f57922c00d328220347e8f2a00cbbd090e54a110900cf15f75a94fc65c00cf7072647d961e600db09ba70397cc6e00d5c15eb034ffdc300d9bb17d6c724f2000d56f0183e6c7ce300d951e5331f5830c00d505aa99142927700d7c1b6d90ca60b000d33168890828b0400d5b62e6dff4c64500cfa7d25d71040cd00cf75151a5be593f00c5f506924e346c800d3f4842f51a863900d3fdd57811b7d4500d501fa0718d572600d1fb834006e5cc600d31768f3fd2180200d32606ed4f9150100cbace8080f7006d00cf11ef1903b023500cf6c6a22ec49dbf00d77ab212f479b5800d5bed364449e17e00d73cf1f39335f6b00d56ce55f10a360e00d5e4dc31d51891900d5040fae1dce15900d5442c2c9dcfb5d00d32f4d730fd10dc00d33d1a812c8d5a600cfa3ca1bdfb7ca600cbf8fe345973edd00c5db34fef9b1231⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨487,81104,0xd1ac1798191ff9100d1b3b1998e5df7b0000000000000000000cf932995eb1107c00cfb8c9b5d9ddf270000000000000000000c965ec0571d039000cb71e595206f85800d90c0df0be40cae00d3ba9b27ebb35b800d7a23b56c976b8b00d3512d78f6c59ba00d7279e49f915cae00d1b8f35fc43485900d56a17b793283d200cfd19a98359599100d33e15cd4614b0b00cd0631098ff61ea00cb622ebdba0415f00c33548f6e604dab0000000000000000000d1a5df8e09b98ca00d1ad700edec7e870000000000000000000cf8b25e5dcba18900cfb09acdca4d5760000000000000000000c948ac10de8f5c100cb6207a7045517900d57fb58c6480a3400d3b54809ba4ec6100d52ca1021e15f3100d34ce8a8f58bc3000d3aa4270a88fff900d1b2ab5bbfb9b8900d3064df026538e900cfc9504353eb9a300cfceda367fb945100cbfbc18e1825abf00c7f26a1ab96754100c3012a932c0767d⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨479,84660,0xcf48192e4408284000000000000000000000000000000000000cd270fa318b9941000000000000000000000000000000000000c734a632e047ce100d5cd3e82d812fe900d176aa980ed3b2f00d557fb43e9c7bce00d110007d604335300d3cbe26d62e8deb00cf4cfafff935b6d00d3063f538c7209900cd3ed2a0dcf911700cf9bb825982a2ed00c916e81d89739de00c7b44043767d06a00bf3e589280f32c7000000000000000000000000000000000000cf3f7365e3ea8d8000000000000000000000000000000000000cd1c3f0d43f2507000000000000000000000000000000000000c711155fc51f72a00d34b1978f96a1de00d16f005406ec23600d1f0339d0e2b8b500d109f20f53b1e8700d14ccef6abaca0c00cf4446c9e268ef800cf7db40f528bb9e00cd33be57314159400cd2d7b7f603904a00c9030b727d967e000c534eb0dcb4d69000bf004582eb326a2⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨438,87718,0xcffd707632e64a800cf1285f0d3c37e800cf6fa518a6ae9a900cd7cb35deabe56200cdd495facf902eb00cbb1b560de66d6400cbf3b509aa48c6d00c96df91ee0046d600c95bb452598c3c500c3b6cbfc6b81e7a00c16145475dcf75900b9a8a6d878c8104⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨299,90804,0xc7ef4fcc1c750bb00c7fea8b0775dd5200c9045e895f4008900c53a3ba062ad91a00c56dfbd9b2f54ac00c58b7881f2db8747abd602ee20ad50b200bf9e2305966568900c112fc177e14eff00cfd8a67e90223ab00cb75378206f0d6e00cf450bc9237b2e500c9eeee32f1557fd00cd840c686e6e39300c907cd89267be1600cb77730b8c58b3000c59e2e9d63cf90800c7b8055659cc0d100c13c8cd2ee8718600bf7c3149a96134600b73878c8afa1b8700c7f089556740e7f00c7ffe239c229b1600c904fb4e04a5f6d00c53b593c64e0eac00c56f1975b528a3d00c58c961df50ee057abd66b6ebba8320300bfa049061d9b6d600c1140f17c1aff2500cf30c39715f068f00cb75fea2c565fd000cda5c9c82988cc200c9effa0c607492100cbfa2abb307cd4d00c9086a4dcbe1cf800c9eed5df5cafe2e00c59f4c396602e9b00c728f63b708458000c13d9fd332221ac00bdfb9e9237a3a7800b73b9374c8c1e01⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨372,93166,0xc52881a608eb8ed00c531292e41e2caa0000000000000000000c18842f789141e700c1c3f9bb6463af70000000000000000000bb348a6a249fc4c00bd1e80b559b82b400cd28c61f6d2b0a500c7cfc91a724f4c000cb8e07fd4c1166f00c72b9f9876168de00c9cfe1bbb44c38a00c5372f81d69ec7700c7bf3750c0b764f00c1ebc3b18c1445100c51dde0452a272200bd922a5991ddf1500bd12c6f5250016600b3b10b915488e080000000000000000000c52fdfb7c2b14c500c5388ae00c29e2e0000000000000000000c195337fecdf6b200c1d101298705a9c0000000000000000000bb46c2c8632de0300bd2c313f303e01a00cf50ce18da5cc0a00c7d9da3a361cfdc00cdc3b8812ebc1fd00c73230ce722436000cd073a1346fb10600c53e93abe9a153f00c9fb8a3edd3621e00c1f8d9a7560098300c7446d5ed7e7eba00bda00eba7d1b85c00bf37d75b6625c1600b3aca6a54e5582a⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨813,94078,0xc16a6754e269b56000000000000000000000000000000000000bf054b744e8f4cd000000000000000000000000000000000000b904c9bc4934e4e00c9659aa71c704e600c5164b0d932874f00c7dbde8317947a000c3652a9f9fbe26700c7145a819ec22bb00c1728352007f5b500c50c42bb2e0298b00bf24b554ee40f7300c15f45ab517f8e100b9b7106af75b5ab00b94e5de824fb4c900afbf57caa3c5810000000000000000000000000000000000000c17d1de22c6523b000000000000000000000000000000000000bf175ecee64c0f9000000000000000000000000000000000000b92cceb601dddac00cb95d72b76fe54900c52252e7f3955aa00cb0e076f5b2d5c800c3754f21e70b11600c939a156eab44c900c1855906ef61e3d00c730721b7d8f62500bf37252a3c87c1f00c38ea7891555caa00b9e5f7c55efe77500bb7b7802dd3852200b123994f191a657⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨906,94332,0xc7e3cc1d139229c00c162868d4fd74f600c74100fd389275700bfc7da38ac605a200c5732527b5bd35200bddac24004c767900c36396eb5dfe61100bb72698acda84f700bfbe00ca54f20fa00b70263ac92f921c00b7936f0bc93e6cf00ad35c028347e47e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨530,99719,0xbb3053d1298ebc300bb39e09e751548600bb40264b824c08a00b77a62c036b671900b7b371404c6f09300b7d3f3d5f5cee9f7ab108afd1440c11000b30aa7695fe1bfc00b35e22bd1f112a700c391338f6db772600bf11ef6e39bcac600c1f7775eab6a93500bd4b7173d7975b700c11326858545e4f00bb446c3b333507e00bdf1d5fa2c2ecfb00b7e8950caef45dd00bb26cbd3756896f00b3913a2b384801500b333595b40eab5000a9c64b9655c510d⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨318,100628,0xb77c46d80276ff900b786f51ef0405670000000000000000000b3f542bcb1800b300b51cd41cb823ade0000000000000000000ad9846af473d0e100af729c361c85fa500bff5d912aa73d3000bb510527a7ac72700bf38a744b7691a900b99597e9bf6dea000bd55c58c02d470d00b78e64e8d4b25bf00bb3b5bf3ff1514100b53393365a6622900b792954a2f3ec3600b101889f81341cc00af90bfddbcb394a00a715d2b8a6600f7⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨373,100714,0xb3e92ee8d775fe1000000000000000000000000000000000000b15a51bb981adde000000000000000000000000000000000000ab56f2f489ba11600bd3a42a3426555000b7a2b54a3fd678200bb87e3a3448705000b5f90ba3e36302900b9ae76b46ccf28500b3f36ad518a3f6a00b79046187ddf6f200b17f9f49f04e33200b5000e83f1f098a00ad1ca0f6db6fec300abe726e3cb5698400a33409f6819618b⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨454,100990,0xb98f4a2ab365de300b5075234570a00e00b7f008446121d9a00b33c2e970fa84a500b70e519455b5c9500b134f6e18c0b66900b3ebfc7b924ee2100adc401a4161a7e500b128501315ee13a00a918ad32f3093bd00a91243333b43a21009f305e4f1f0d26c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨313,102215,0xad5b78460fd54b500ad66672135452fb00ad6d95569ba0ec900a99dcf3ee8861f400a9ddb9dfa88ee6500ab011289b4c1e2b7aa304a3a50b290af00a5116e8518d20e600a568512fbc7149000b5fbf297639161800b149b2eff9f281700b536cb0e88887ef00af84f7584d534b000b34ae3a05764ec800ad7279b2905df2400b12216d99b15b3400ab0ca09f7007af700ad46c06da532ac100a59d7de22e60ece00a53fce927e6cd45009bbb5f59b09b5d9⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨286,103226,0xa9ac7276c3fbed200a9b8a735fe6a13c0000000000000000000a70e8ae4b65107200a73472e267052c000000000000000000009fae89b2a51de0500a18002b2f0b083100b339dfdcf80882900ad92c076b2e6d4f00b17cf5014ba482a00abd7c6214846e6000af94909ac18e6f900a9c126f41d237c800ad68eb2c23149d900a74dac85caf162800a9b951cd729e58400a30acaf6ee552df00a1b0a65a39f36b500991dc6a352d0286⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨348,103398,0xa710801dfe861be000000000000000000000000000000000000a3745185abc05750000000000000000000000000000000000009d6c76902e41b7100af847f3ebe2601000a9eebc59a27c12300add79810de494c700a9223d17d6ea37100abf730ad994a7f500a7164cc6a1d2fad00a9c56e1fd5c999e00a39d4beab4c532800a7187606e7d0ec4009f29b719c88a121009f09179b10b8258009543d4d57408245⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨419,103609,0xabe7e1838be2c0a00a733ccd17b7a5f600ab2751b8c4a22f500a56805e775421b500a9395d52b5931f100a356370cfe45a4600a7158c6c5f1e17d009fe70a9c4f5c3c500a34645d7bdc7ee2009b2c7c795068eb1009b2ff4e51519a7b009149bf961a96400⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨280,104667,0x9f8155ca696750d009f8d71dbdd02483009f9565e51b2da5f009bc3c0a298df5e7009d044fc3fba8524009d17eeb0038bcab7a9520d8c7269b6d700972937c673dfe9d0097863c4a7271bbf00a933e05cac969a600a37efc1ec1dd74700a77001f23457a8e00a1b951838a637ee00a57ecda929fcd3d009f9ad1085f8c3a600a34885f3d2506e1009d24620dc1cdb09009f6d1bd80a16f210097bf29bfa0509f100976d8902315b4c7008deb7f59950087a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨261,105446,0x9bde6431a581a63009bebec03079e10c0000000000000000000992ab6c32643389009953cb21c256cc9000000000000000000091e32fd7007d9e80093a75eca2aafdfc00a57b84f8f8afab4009fd37d04065ea5d00a3c32b28446cfc5009f0c3f64a82266a00a1d5cd6908b6dc5009bf557ce45627b6009f9bf5adc3c77bc00996f1f843c9ef01009bf2065f52b2b6c0095242c8fc2d20c90093f3fc2bfd3b1de008b40f975d4d813e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨322,105405,0x9932fbc691394f8000000000000000000000000000000000000959f4f65e2db93b0000000000000000000000000000000000008f9c9ddcfd807e500a1d701afa14089c009d204fc4702a0df00a11898c235896a1009b4c2928a3d8f65009f2645f46a1cc39009939707ffd270b1009d053d3768606de0095cbffee268f43f0099400b5c054d9ac00914ba07aa7d333b0091367d4198c557c008770e0a37cef674⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105469,0x9f296e973f496f20099693898ae30d3c009d61f06cfc1971400979f7dc59b4227a009b71bb2c19672a40095855b5c921948800994333a410dc4280093128e12845b2670095795919c7357ff008d563d0d3eb268e008d67c2361dd67ba008361745162030ff⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106114,0x91bfa585962dfab0091ccd63f3f3efe00091d5a3b427278c3008f0a5a99de2beee008f2fcccba4d3593008f44f811bd90da100874d4e4b97eefe300896bd6430cc17fc0089cea12ded07ff7009b74d87e0e122b60095c3b37cdadfb870099b7e433874a9ed009500fdab5f3ed500097c4fe820162ee30091db780367e78c10095823020b6fe696008f5245d1c4d0ef40091afa53dced65aa008b06a4e9ee03c1400898efefa8e781f7008107e05fff4ceed⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106334,0x8f0d570d38ac3d0008f14e62ea1af0f000000000000000000008b4dedd25bec2bd008b7bc25fec1c0ce0000000000000000000839ef11940d94ad0085c08275156779b0097ba6cd3d955d1a00930b539743b88e90097046fa5daff49b00912fe9c6f9c93eb00950cfcdda549a0e008f1a14b8873c6670091d40afeaea781f008b99c2823102845008f17a08ac91d72c00873a9b43d6e57aa008569cdf9f63dcce007905aa746e56586⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106133,0x8b3dc82b23e3640000000000000000000000000000000000000879a32d8d270ebc0000000000000000000000000000000000007fcb7ea41f89c560093fc2e05d6be772008f32eec1f17b2e900932bc89ede55169008d5df00b6805c490091366aea465368f008b44cf491456cc3008f0de699cb948860087cba151f98eb4e008b3854e2aa4b8e1008311b99153e596b007d85f1fa76f0287007169cee7130ded3⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106522,0x91226cfd4b4c1d7008b5e43cefd24e0c008f542bdfe1a67e200898b69f75d0eb62008d59db7998427fc008764865475c2f97008b1ec08e38545410083c6c5b92dff77600871f9440dae8a0e007d0e378846830da00755daa612319f6700000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108530,0x834073d74a9935e008350efc679d753700835a451da4bba93007f0b9de0f7ac7e0007f59171d0ec2881007f7f3b6306f1d0000734de42d064e5a00077984c85e5d8cfa00791779a48b935a0008d4000f17dce51600877eecb6af820c9008b6d3cd78ac82e10085a28444c4768880089613085ca91351008360a129f7e99d7008709f3e472aafd5007f9753fbfbd740000819f6722c63ae7300794401daa539a770000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111292,0x7f323b424aa6655007f40da2415ab557000000000000000000079f29434f361b83007b43b1c2c8b220f00000000000000000006df7008f18f33720073a5066c35793cc0089474e3ced7ec7700838380ca9a98a2c00876b5bfc8d32eff00819a989f599757d00855366fe1b5fca4007f4a8d86cdd8c2f0081f29b4acd3bb02007b718d95d85a7e5007da72cecf3e5ba200754e1b2c6469cc10000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113236,0x7b25ba36fbc5c0d000000000000000000000000000000000000770639c74be807c0000000000000000000000000000000000006b03570ebccbdd200853cadc5d37a563007f74240f4b3e6850083598270ed41afa007d83309020cbe4f00813cea67ace6bc6007b30fba06dcf58c007dcd1cf092080850077494aa95c5bfb900799512825d2037f006ff75369735c86f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114538,0x8128328918e4c03007b5a59f8361ceb0007f3f1474ea9a4d80079633692456e13d007d1f3119ca3158a007710162a80381f40079931f27d7f2abc0073055e67c763c5b007541ecfd7a0ee2c00673608fc32fbf960000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 168931416760925990763188279872385365352738174767655921242078426

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N62
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
