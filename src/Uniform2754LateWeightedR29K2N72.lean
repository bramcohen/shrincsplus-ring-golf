import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N72

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,72,29⟩
def factors := Factors.ofNum 4253 5065 4402

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d33e2603b320536000000000000000000000000000000000000d53e2603b320536000000000000000000000000000000000000d73e2603b32053600cf8daf849fe868300cf3e2603b32053600d18daf849fe868300d13e2603b32053600d38daf849fe868300d33e2603b32053600d58daf849fe868300d53e2603b32053600d78daf849fe868300d73e2603b32053600d98daf849fe868300d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨41,65538,0xd5721b8175858a900d544134ba1634ed00d5edfc956c92cc900d5b0aa1233f643700d749427d222951600d71ef76e516f1b700d7b59417125310800d777a65855f7c2e00d91c5c9869fe51200d7c3a8aa9ff333b00d91fd78c870b66b00d338bc88431e629⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨35,65538,0xd77c7b6b781dd9800d77f0550aad440800d780b025d33c67d00d7445802d6fdc7000d7519fa40b3d1f800d75930b41368c4a00d337ea6987aa46e00d51cc25c74aff2100d562aa940ad89ed00db7da8c3f4c18b600d75edcdd038ac5f00db9ef8d7a90843300d77b0b865b330a300dbb1bb0e5331cdb00d781d2f22ba934000dba451c709c5d6600d75dfde4d6d0c4400db4a1003440f48d00d58d73364d81e2d00d75156f2dd8f5a600cf1b4725ab5f14900d7774ad6ddd29b900d779d4bc108902a00d77b7f9138f129f00d73f530836f8cd300d74c9aa96b3825c00d7542bb97363cac00d32803bfd57874300d514cf079b9708b00d55ab73f31bfb5700d9048a1ee90062000d75a58af99744ce00d91ba879ca0dffb00d7761a2c2843fd000d928f01992ec8f500d77ca25d915df6200d920739d9b41ac400d758f8ea36cbca600d7c479a9ca8a0f700d5857fe17468f9700d3b5ef2dae74cfc00cf083e19994d8bc⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨42,68926,0xd70e4ca00c2daf400d710bdb806a4be50000000000000000000d55f8ce984b4e4700d570fb2cac149c20000000000000000000d140fae3d40d35200d1ea0fa3563559600db9fb8b32c2c7f600d76c61548b46c8f00db81c858954017c00d74d2877b11e7a300db4e137405d8c7f00d7126a4fde6b6b700db0276ecface6f300d57c490fdc9587000d9324b83ec8620b00d3374ec2270075000d39bdcd5b5c5df900cbb3bb2b5d8ef200000000000000000000d705099c6d2256f00d70773061ca2ee00000000000000000000d54e405002af47000d55f7b10f0754850000000000000000000d10771db330c0b000d1ae13b009f39bf00d91e8af078e188200d76264225429c8600d90aae1dbd21cca00d74366522c8e60c00d7cf264883c6df000d7091a6255259b000d767b7faf3b816e00d56aa8449f8a86600d5aad15c407085d00d31890f1b0dc53800d11798eeefd5b7f00cb0bb2e07f56a60⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨40,76230,0xd51de0909a31680000000000000000000000000000000000000d34872fa70a3c90000000000000000000000000000000000000cf4ef5b575cce4000db1f517754b47cb00d5e6b95f8a922f200d9e17b529083fff00d58fbd4f391dcd700d972be06217584000d5207dd04682b6c00d7f6f46c1da2d1f00d357a609337660600d5fe9f3108ecb9d00cfcc9944e4ce77700d13d282e446d67a00c9241dd5176c674000000000000000000000000000000000000d50832c00c36325000000000000000000000000000000000000d3237489298a957000000000000000000000000000000000000cde0e059d6fb10800d78eb2467120a6b00d5cd4a65024fe1900d74f51a214b98f000d577c8aa175f2f300d702f6f3ccdb15200d50abbcbbbc670000d560d90806a658b00d33224745319f7c00d366fa712b63d9c00cf6745ca63495c300cdb1e314552fdd900c74a07aca46a63a⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨158,81584,0xd59fad25f2e96fd00d3c11e8b527668200d5481d0d9b9760100d352f72ddbaa6c800d3d698da5bebf8b00d1b2da72bd8e39400d326b31588510f800cfb555badfd31c200d10d83a418bfa0400cb99b2a0431a54800cb1f33bba94a03b00c3758f6b3adf1f6⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨382,85643,0xcf2addb2a1e49e900cf328f543eafead00cf379ced3480ef100cbd00d9ef7e274100cd06f291e33206d00cd1890dc90772e600c558085dd4d18df00c795afca759ca4c00c90a4179a7b852800d5cc2ae66d3d17d00d173f8e37350d3600d551cc0eed61af400d1091789fc13c9b00d3b8806dc499fc400cf3b0e3ef308d4f00d1e2f21b094ee6100cd23beee53af57e00cf65b90672933da00c931108fa79137200c7f1d639bfe183f00bf96756ffec692a00cf2b98e74baa9b000cf334a88e875e7400cf385821de46eb900cbd1984446507cc00cd07b7e48a690b200cd19562f37ae32b00c55c3656826464200c797c6c6cc660fe00c90b4cf7d31d08200d5232b6e98df21300d174c2c1901a3bb00d3adb4e6f7d0aa300d109a91d431c1d600d31953004a0530300cf3bc9739cced1600d136b7526b0f24b00cd248440fae65c100cdd1db1f443649400c9321c0dd2f5ecb00c731bb1e5a123a700bf9b50a1ff43f05⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨441,88387,0xcba256757024fb400cbac2f21d32a8150000000000000000000c94bf41937ce77a00c9732e89389b42f0000000000000000000c330031b4e9155b00c5204bc46a9b00f00d3574614a51cd5000cf1209f6103ada000d1e89dcfebeb1ba00cd7a6654563350f00d134fad715f65de00cbb3056fa80c96c00cf4d0becbc77f0a00c98d3535460baae00cbfa05d8e3eb28000c58e149c3df038d00c530443e38f27e200bd0882920b957f10000000000000000000cba41207e2dcc9f00cbadef0886fba7d0000000000000000000c94d3d0bb0eb78200c974874d7a6a20d0000000000000000000c330294a84f4d9900c520b140767566d00d1b35fea6dfe83000cf133269f7f9c3c00d1377d16ebb5f4300cd7bf92dd81e00a00cf8b522c370044500cbb4c84967b34ae00cdac9be2bbfb77f00c98e980360dc67e00cb47f0262d1a8fc00c58eac8509807be00c37c6352c92088f00bbdba0057a64494⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨482,89702,0xc922261763f366a000000000000000000000000000000000000c5dea7659f36403000000000000000000000000000000000000c10f2a0765127ba00cfe34b852c1a31700cb7f8bf1c2d957500cf53274754853f200cb05177ca5e174900cda6d1825e6e86900c92766618e8eda800cbc0e62dab8f2cf00c705da48c6a9eaf00c94b5a7c2c2930300c1c597658e6024b00c18665115b3ec6300b92b3ee3ad3475e000000000000000000000000000000000000c9237ac9e6f5779000000000000000000000000000000000000c5dfb9adc334acf000000000000000000000000000000000000c10a3e18b25ddfa00cf32ccb3a9c27eb00cb81c45e3b7012100cdb0d9bb618318e00cb067f66120e66a00cd0eb67732efead00c928bf6eb58c4fb00cb210a29601375f00c7067178a5b0f3a00c7ada82315fbcb500c1c10c0652d6c2000bfe96d8e807c09700b9096c0cacd2f6b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨499,90678,0xcf7084d8bd4292a00c90b3db807e5cb400cdfefe8412bd81000c7668dd8dbcb49900cd38a3e9f1d76a300c58b8c9c874c76b00cb41068c32f04eb00c349ca79cf4697700c7b830d3e39804800bdd2e2e34982ab800bff34995cd03d4600b52d1c21cde65fd⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨772,91983,0xc1cfa3a5673d05200c1dda2dc26b605f00c1e6d4365be889c00bf3a43b62377c8700bf68e623cb8d8e100bf83787e50f8c5000b7da3e8c965d65800b9e93607b814ab200bb3cde97dd4f9d300c9bdda8a7318b8b00c55e424f2a0b50b00c92fbe30344322d00c3cccaa555cc95400c769d8e7d71940900c1ed178919de9ca00c564e2517f2256200bf945505e98e90800c1c9fe8c256483900bb69187d2fbc57300bb0f9eb448a41a800b1f7ea701fd58e700c1cfa3a5673d05200c1dda2dc26b605f00c1e6d4365be889c00bf3a43b62377c8700bf68e623cb8d8e100bf83787e50f8c5000b7da3e8c965d65800b9e93607b814ab200bb3cde97dd4f9d300c9bdda8a7318b8b00c55e424f2a0b50b00c92fbe30344322d00c3cccaa555cc95400c769d8e7d71940900c1ed178919de9ca00c564e2517f2256200bf945505e98e90800c1c9fe8c256483900bb69187d2fbc57300bb0f9eb448a41a800b1f7ea701fd58e7⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨418,92830,0xbf265d1b63d452600bf2e64f3e6d182e0000000000000000000bba7f4f91989de200bbe042a77bb4d700000000000000000000b58b27f21931fb000b7608ca1e18d9c600c71a1de7cbf7f7d00c1b98dad8b4dbdb00c57d42b0f7fa7be00c120500995ca07f00c3c4a78fa8c3dd200bf33fb97645dead00c1c5dde9cab4dc000bd02d94afef309d00bf3c4021a25b85300b7e0318537de8ba00b7794a1c4a0830c00af39fb98c23059e0000000000000000000bf265d1b63d452600bf2e64f3e6d182e0000000000000000000bba7f4f91989de200bbe042a77bb4d700000000000000000000b58b27f21931fb000b7608ca1e18d9c600c71a1de7cbf7f7d00c1b98dad8b4dbdb00c57d42b0f7fa7be00c120500995ca07f00c3c4a78fa8c3dd200bf33fb97645dead00c1c5dde9cab4dc000bd02d94afef309d00bf3c4021a25b85300b7e0318537de8ba00b7794a1c4a0830c00af39fb98c23059e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨485,92798,0xbb8025de79d45a2000000000000000000000000000000000000b92b2715f6f690b000000000000000000000000000000000000b35787071a2fcfd00c362ad113e7e7cf00bf1597c73088b0400c1e05310ff4c82f00bd6bc69c2cbbaf900c11ef8c7b1b3b7500bb87f9c7fc5e81600bf2324cbe56631f00b94a25f119e4c3b00bb9a9d008ab0a8500b515cfc55f6fab800b3d9293251c4e2000ab6cca7f6b5cbdb000000000000000000000000000000000000bb8025de79d45a2000000000000000000000000000000000000b92b2715f6f690b000000000000000000000000000000000000b35787071a2fcfd00c362ad113e7e7cf00bf1597c73088b0400c1e05310ff4c82f00bd6bc69c2cbbaf900c11ef8c7b1b3b7500bb87f9c7fc5e81600bf2324cbe56631f00b94a25f119e4c3b00bb9a9d008ab0a8500b515cfc55f6fab800b3d9293251c4e2000ab6cca7f6b5cbdb⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨572,92660,0xbfc09757cd93d9b00bb5f503a0fd154a00bf2ffffb130554900b9cc8a2060ddbd400bd6a7694e12326300b7ed8b2dad0ed0e00bb6ad001613b17a00b590922dd8f706500b7e8367298d2db200b120039ec91a11b00b112f2f21969e3b00a77a18ae8d11d3a⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨349,98122,0xb5456b17220f74c00b54f319710a6ee500b5559d290c6e18e00b1a04e2a80d46b900b1dd5fc2bed85df00b30015c8ebd44ec8eab26b8d764a195400ad2e704728a866600ad8b03463e1686a00bd968439f76eebd00b917dace74ad19f00bd0374a5562dbb400b758e3f546eb62400bb2194aefc575b900b559fce9eb66b6200b90c170fa85b5b200b30b2012ab3f9a100b545b7bf7f72ad000adc3ab41e70a61d00ad69c2cb726906600a51c5a7aab23732⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨326,99337,0xb1a2826ffe1451600b1adc395598d98d0000000000000000000af1bd542533249900af40e3b38bfe7820000000000000000000a7f1f8c4bf90de400a9b81cca5f0bc2600bb076f55f1d020800b565d946eda4df900b94cd22b035f22d00b3b50895db1950f00b771e52a1fdc6ad00b1b598662b3ece200b55bc63d95852ba00af5985ee95e952a00b1c7899b755133e00ab2cc97e296ebcc00a9fbaa27fa200b100a17a024b4feb0f7⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨384,99614,0xaf150960439a82d000000000000000000000000000000000000ab945deca1053d7000000000000000000000000000000000000a5b7eae99681c0f00b7553b17d76f67a00b1cb5ba13285fb500b5aeacb8c1f3cb000b118a14a130127000b3e04002da5ca8000af1a919c2253c3600b1c7228e673d4c300abbd6938482cc7000af2c49315f9fdc000a75f3fa9a2881dd00a74d4b566fd165f009dbf3ae0f4797f8⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨460,99916,0xb3bfcff7e8dbfa900af2a44be30d077b00b3198b63c94ce4500ad6aea29bc6470f00b137e19fdc2374000ab69e54f162687d00af226007291586700a911f7b4e386bda00ab6cbf689fb8ff800a375802f017d74b00a38ed4d99a583320099df9579cc332e4⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨333,101009,0xa7a9b41020ff52c00a7b6826a4f16aea00a7beeb8b13a9b6600a50aa999075021800a5316738f824e3e00a5477a265af87518e9d7b9cb473d8779009f7f899b39dc30d009ff32845e757d9e00b12711405d2828d00ab8302bbc1379e200af6e1b90510591c00a9cfaceade3359000ad8d76c6e0cdf3000a7c4a67477e350b00ab66b8ecb96335800a5557c0691025d700a7aba8dcc3ff7d600a11cf573a371c01009fe1b5497201ccf00976d1100b6b10a5⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨304,101837,0xa51305729befb3200a51a62da5cc85d30000000000000000000a16eeba5251753400a19e2454f421d5300000000000000000009b44467b3cb3ae1009d1a6693a2f029e00ad7bf4148b85e1b00a7ecb1e7077740e00abd47c3d6f2543600a725b1e5d88b03700a9fca44143353c300a51f82d1a05aa7700a7d42e37ca92e8600a1bd86d8896669f00a52da80f8630868009d7fc6c0b0246a7009d55879066e6e4c0093e9e027a06e632⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨362,101879,0xa16eacbe04d04020000000000000000000000000000000000009f07a614990944f000000000000000000000000000000000000992081437b9bc7000a9ec5a055c4903000a53cd3a572625b400a92ff33c77ac8ee00a37ad0b691b0af300a74bf25a523584100a175eeef71d9d0400a534b5781fe43f1009f21eeea17625bf00a19188e0e1852e40099c6c26222d3fb50099c447afc64a1d20091255dfe08360cb⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102037,0xa74465c8f264da300a19d9a04566dfa600a58fa170df3de51009fed379b11936dc00a3b244640998840009de3084965fae5600a18d7cb2aef104f009b68a9ba883a092009ded80eabe342100095ecbd73438547d0097117302bc8d9d5008d27b78c0f87c53⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,102702,0x9b217b4bda012d2009b29a9dcd2207c0009b2f1fabbadbd9200976e254ffecce4d00979f5600acd1ddb0097bb24e91dca56c00910316fd1fbcf6e00930f7e4ecc7294f0093569cb00e15cef00a3a729f83ccd865009f0d1083495dd5400a3025a5d724605d009d3d5a727bb454f00a114bff77178849009b32bd57dcf9129009dee5b1dca8060a0097cc9ecc53e2580009b26bb4080d5d5e009383b80020752e000933d05a0a102ede0089c2f2dec1be58e⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,102938,0x977a1cd61000b52009783c1240ad3663000000000000000000093ff2ddb5b065e500951e4fb7ee1987900000000000000000008dc8f1b73337ef2008f94b97b626372200a10d28316d13e52009b55f3ff889b6d5009f489c55b351afc009993e9152b31c5f009d626ca16a6f40100978a5b995397153009b451366816808e00953267dd19981a40097a4e83264bfad900910c457fe8fdb82008fc6f69dde74685008735f5843ff5f96⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102383,0x93e745148afde38000000000000000000000000000000000000915c55a8daedb8a0000000000000000000000000000000000008b4b108eefba14d009d4e52ba09e4e780097a901b417fbd12009b9a36e5e79f7520095f926d41cd8d380099bdcff7b47228c0093f0beed406c26800979c952c811e78500917efdef6f1b040009509ae575ec0b69008d20a36ef0d9c00008b9d3e0641946ae007f692dc7dabbbdd⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,102338,0x99921c1643c02d00093feb04bfd272660097ec5f11bc59e6e00932e6d4e66ff111009708f0ef5e174b9009123f5a031259270093dbce8db29589f008da3294099fc08c009114e6f334521310087a2615e9ee4b780083fb6b3f821fb0c00790de00dc410f0f⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,103686,0x8d215d229cef1e1008d2edcdb1065a70008d36817ef22f8bf008924956b5c124dc00896bfd99e03f33900898f2546fb70b27007f1544f6a4cbd8d008340c897776fc490083b5694cbbda52d0095d829567af9e9900912a2e88c50edd300951b7b96835a8b9008f589825cf62140009325659c8bfe124008d3bb6b5f6d1954008fe957e992425bc0089a55ad6d17a621008be2272f3c622490083fa5c64e366898007bf49bb9191d76a00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,105701,0x8932fe142fb4ebb00893fab2be2085310000000000000000000853894ecf005fa8008581001734b45ce000000000000000000079a1b3bdedc8a08007f4ac83047128a80093053d76d1061f1008d47502609d51a800913334e5e4db449008b71ab9cee190dd008f3636218599c5b008948177ee465f9c008bfe3a90af913e70085adb1a9824b95d00890a4e6383a6d68008105752543a343a0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107032,0x8545aa4db96159b0000000000000000000000000000000000008163128404d62b300000000000000000000000000000000000075aeb8abed1874b008f152b25317a3cf00895970960cbff67008d41e2a4780678500878117f49cf92d2008b40b65a933170f00855029631da8edb008904bdcc45eee680081a80affa268d3100850d7b5e23713fb007b8b7138ae6151b0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108152,0x8b1dcafbf18c4e70085629dbb5aba776008947b21d4e4c2c3008385658722e35d400873f5ad70896e23008148d2fa0b4fc330083eefef597027e5007d6efa58b478831007fbb583eb5ceb5d0073017571160a1370000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1806398739716139904573340532141185966307558566812350689316691622

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N72
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
