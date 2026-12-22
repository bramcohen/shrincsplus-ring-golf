import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N62

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,62,27⟩
def factors := Factors.ofNum 4275 5201 4442

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d346b0ea93fffca00d346b0ea93fffca00d346b0ea93fffca00d546b0ea93fffca00d546b0ea93fffca00d546b0ea93fffca00d746b0ea93fffca00d746b0ea93fffca00d746b0ea93fffca00cf985d2538fffbd00cf46b0ea93fffca00d1985d2538fffbd00d146b0ea93fffca00d3985d2538fffbd00d346b0ea93fffca00d5985d2538fffbd00d546b0ea93fffca00d7985d2538fffbd00d746b0ea93fffca00d9985d2538fffbd00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨53,65538,0xd5d113f8ba1fdb900d5d1d25c2e8bf520000000000000000000d72cdf390d2783d00d72f7345121e3cf0000000000000000000d74e2dee380a0ba00d761fdc3b4d04eb00d90ee885ac284fb00d507437603d816b00d96998fecc2378e00d55f89347bdac0600d9e21fb1ee24fda00d5d254120bc218400db408a8deb9309d00d731161ca7bc11000dba2401937b6a9300d76e1dc4e0e9ded00dbbdceb16d4dbfb00d1e462ec9c7a9bd0000000000000000000d722cae1c36d23c00d72343c1d7ef6560000000000000000000d777f72ba00e6dd00d77b3d48231bf640000000000000000000d7a01946f0cb08000d7b9415df58a87800d5774c45a506e3c00d5496aa66d630a600d5f4e392a057e6600d5b7c411f26702100d74dc737219e95600d723961bd6892c600d7bb3b3e14ae19500d77d511e0186ae600d91f414882e2fc400d7c8a6c17299bd200d91e7e63ae715c400d306e5652ec4f78⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨67,65538,0xd7328a3e0debe3d000000000000000000000000000000000000d7127666c4d3dea000000000000000000000000000000000000d50ce66eb4b01ec00db3064637d7d0cc00d717cfb7586896500db4ae4220e3719700d72e3601f36314900db59d0f5464febd00d7337e2af73932400db4f54299ca56ab00d716c07a5bfa1a400db07fb3feed39c700d537931ce197dae00d7208a4b87102e200cf515cab2d031cb000000000000000000000000000000000000d77f48fc802440a000000000000000000000000000000000000d756bee77e258fe000000000000000000000000000000000000d54c56e6e1bef5000d7aac18cfd86b3f00d75e22ea6d3bbf700d7d0883397573b300d77a148322d3e7d00d7e63c575b4c67e00d7807eb78321fa100d7d89c68ca22ced00d75c3136fe428c000d773635f16ba03500d58286cacba3f5500d3823bbf35d5c1a00cf975d8a5ae3a04⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨180,68956,0xd7c2b3a9245436900d75f4077e7bf1c900d7a2f7e89231aff00d740bb7df7a9add00d76b1a55f66b4fe00d7074f76fd0092500d7195185da171a200d56ad6005dd293e00d54d623c801d95600d3244a67f592ca900cfec6b23bb3109c00cb52a18bdad8d29⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨340,76054,0xd3f7ba11763a30f00d50085ad240a02a00d50394f839db23800d1ffb97cbe3074300d3198412932a2d900d328220c06dec9500cbbd0948e692a9f00cf15f76ba80971400cf707276e28904a00db09ba75569b60900d5c15eb922b421700d9bb17dfc2ecdd300d56f018b9f58c0000d951e53a91b69d700d505aa9f42ceb7400d7c1b6e45e4523800d3316891dc3afaf00d5b62e7c7eb5ed700cfa7d270a4c2cde00cf75154638cc33600c5f506a27e8673200d3f4843acafffc000d3fdd5839cd9d0500d501fa0ce43e09100d1fb834fd12ea0600d31768fc1ca943b00d32606f5905ddf600cbace83ec480e7400cf11ef291f8500900cf6c6a345a0494000d77ab21a39eae0d00d5bed36c9c9aa9000d73cf1f9fad8a7a00d56ce5664ca2f2700d5e4dc3c7c37c3600d5040fb3ed319ce00d5442c34c08531b00d32f4d7b65ba11100d33d1a8ba85e3dd00cfa3ca2e1c3e5d300cbf8fe7372df00900c5db350d9b4d9f4⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨487,81104,0xd1ac17b1ed331a500d1b3b1b38a004080000000000000000000cf9329b6492d59500cfb8c9d70b13c2e0000000000000000000c965ec64c4fbbaf00cb71e5cb95af3a100d90c0dfd72d06d100d3ba9b3d92ed89e00d7a23b6bcef895600d3512d8a8f4015300d7279e5a40c525d00d1b8f379daf081600d56a17ce62e7fa500cfd19ab9eee401b00d33e15e6c92744600cd0631272532b7c00cb622f14eba8e8300c335490da516ad60000000000000000000d1a5dfa59c30ce200d1ad7026969a64a0000000000000000000cf8b26033b310fc00cfb09aebf1c08380000000000000000000c948ac6479bfbf200cb6207d7517166d00d57fb59e878e77d00d3b5481d7d7f05a00d52ca1112b6c76700d34ce8b90899e8b00d3aa42880d4893b00d1b2ab739125b5200d3064e00a15869c00cfc95061fd0c4cb00cfceda5bb36763300cbfbc1c2ebe115300c7f26aa1030bac100c3012b117e7c691⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨479,84660,0xcf4819658450eb5000000000000000000000000000000000000cd270fe42434a14000000000000000000000000000000000000c734a6f59489d5b00d5cd3ec0464a63800d176aacba4ba78600d557fb745d1af7500d11000a5358d49f00d3cbe2b4436626300cf4cfb37757000e00d3063f81c736aaf00cd3ed2e30700fc500cf9bb883fe8cc9600c916e887370bb5f00c7b4417e39b4a9800bf3e58c8076bdb7000000000000000000000000000000000000cf3f739751de0d6000000000000000000000000000000000000cd1c3f479a42fd7000000000000000000000000000000000000c71116162431e8000d34b19a4f4fccdb00d16f0082356207600d1f033e2b110ece00d109f232fb900f800d14ccf29d25044800cf4446fb875122d00cf7db45284a608100cd33be928ef6a8800cd2d7bc4d8a11ec00c9030bd5484016f00c534ec03be48b3500bf0047132915cd6⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨438,87718,0xcffd712437494d300cf128649d53251a00cf6fa59e0fb93f900cd7cb3e2ce7182b00cdd496b7561c94f00cbb1b6122217a9000cbf3b5f5e2d94a400c96df9e80d2d7f400c95bb536a130f9300c3b6ce5e825219900c16145ae7ab3e8a00b9a8ad910ad0f12⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨299,90804,0xc7ef51f132301ed00c7feaadbd2e7d9200c9045fa11c581d300c53a3dc29fdfbd700c56dfe1862bd00800c58b7ad0d8279cb7abd6030ce453f40300bf9e28636bde46900c112ff24d690d5500cfd8a7f2bb052df00cb7538b316aa81100cf450cdcfc7ffbe00c9eeefebbae6fcb00cd840dde5db0c6300c907cea24ad733000cb7774c854228ce00c59e30f6923e24f00c7b808800e9899400c13c901a118bed000bf7c345b410460f00b7387abe6c6ed1800c7f08b83e0a963d00c7ffe46e81611e400c904fc6a7394bfa00c53b5b6767639b800c56f1bbd2a40de900c58c98759fab7ac7abd66b8e18c4d05e00bfa04e765f5670700c114122e504cea400cf30c4862e32a9100cb75ffd9aeef17d00cda5cb2c22c0cc900c9effbcd16d9a8400cbfa2ca00588dd500c9086b6ba213d5900c9eed82473c68f100c59f4e9b59c203100c728f852a5409b500c13da3238b4801e00bdfba25916dd88400b73b95771959519⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨372,93166,0xc52884a05ff7c3100c5312c302484c2c0000000000000000000c18848dde39032000c1c3ffe083b85420000000000000000000bb348caa4ffb53d00bd1e8817b99ba4200cd28c83e613273a00c7cfcc8be072e7b00cb8e0b11d9081ed00c72ba207f76837f00c9cfe5d163be73c00c5373288eaace6400c7bf3c126919e2e00c1ebc9ff8b0506600c51de23806b773b00bd9232a7f9df16200bd12c9166f1a56900b3b10f9a64b2e710000000000000000000c52fe32346ef90000c5388e5337c8c730000000000000000000c1953a33392de3500c1d1081c4c2ebbb0000000000000000000bb46c54a411288600bd2c39871fddb8100cf50d0810b3ec9f00c7d9de42b0dd48f00cdc3bc0019567f400c73233a12c2774600cd073c64a51d5e400c53e9724599badb00c9fb8fa4c4d728e00c1f8e0c36cffc8400c7447223a55f62a00bda017f0316033500bf37d9c63dc6dc200b3acaa8a7ac48ea⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨813,94078,0xc16a6ef20e21cdf000000000000000000000000000000000000bf055316e483f2b000000000000000000000000000000000000b904d69bee6e38500c965a02c59f7ce900c5164f82cda40ce00c7dbe673c76a38b00c36530df138c5e800c7145fb79939ca000c1728afe2e3abd200c50c48bc671a6d100bf24bd34779b38800c15f501ee848c7c00b9b72490be95a5a00b94e75fce6ee0da00afbf93e2ed33907000000000000000000000000000000000000c17d274a329d6a5000000000000000000000000000000000000bf176846ada4eb0000000000000000000000000000000000000b92cdff8f253e5d00cb95dd6f557a83d00c52258774278b4e00cb0e0bf0cab422500c37556dff369ee700c939a740d51cdda00c185627fcb1fbca00c73078ec10e2b5900bf372ee46e7293b00c38eb365938dd9000b9e6113294f70a000bb7b93572bf45a100b1239d4c29d6081⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨905,94331,0xc7e3db9a8e0487400c16294e7adc519b00c7410c15501bb3900bfc7ee37163bbbd00c57333a53bef97600bddadaadbc1f55c00c363a78a8ea5d7200bb728282442ba9a00bfbe1d95eb901c600b70280566c194ec00b793c1d46bceb1300ad361f2dfc62077⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨529,99717,0xbb306f246264d6900bb39fc6f79d8b6700bb40426f25adb8200b77a932ea14e76c00b7b3a5873a2842d00b7d42a4dd9b5d237ab10912a9591425e00b30ae0da2210e0300b35e6570a11386200c39149419f4b7cd00bf1200c903c098100c1f7967cb90b5c000bd4b8953324b8ad00c1133ab936d8f9a00bb448897205cfdd00bdf203b56119ea900b7e8cce88a3019d00bb26f29e3d8a92500b3918289a560e8200b333dadf00fc2b400a9c734d5f8e79df⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨318,100623,0xb77c7eed7cfba0400b7872e062bc9f170000000000000000000b3f5ab9c8f2820f00b51d0bc6047cf160000000000000000000ad98d80c16ce7dc00af731defb26fcf400bff6033d38a500500bb51279b847fced00bf38c6041df639400b995c7cba8921e400bd55ee1276823fc00b78e9e6112fc20500bb3b8ac53b540ec00b533ccfd706762300b792e852845d01700b101d41fb7ac46800af9168e7a2236f100a71678fbbf7b341⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨371,100708,0xb3e9a815d825bb7000000000000000000000000000000000000b15ac656de5d933000000000000000000000000000000000000ab57d00f5eac6ca00bd3a745c3a26d0100b7a30083f9775a600bb882a21fe7c03600b5f972868b4f7d800b9aed196b6cf38e00b3f3e5379f557c700b790ad229f44c0a00b18018e0b3ec8f800b5006766c441f9e00ad1d368c395276800abe8d3aae8d683200a3359ef616b1dc5⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨451,100979,0xb98fb95e9a479eb00b507a64046946ce00b7f0a4eb712c52700b33ca0a6453620200b70eb5c8b6c03da00b1357d3b5a6cf8500b3ecdcd4e2ffb3800adc507976838f1000b1290ce5fc7056000a919d791f5295ab00a9142b9589218a8009f3320ed615ce31⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨308,102194,0xad5c9ce2d660a4500ad67907f0b7c6e100ad6ec1d3c69456b00a99fc978d6132e100a9dfd92430e949100ab022cb980756517aa307bb2a8933de500a513a0d14a95c6800a56adfd8d4e365700b5fcfb6e328819700b14a76fd92571ba00b53782c66749c3400af85fd2c97da7b400b34bca52a4fcc0500ad73a8504f8127500b123129b542607500ab0dc18186e9d6400ad485b56ea83ad300a5a04512272591a00a54406da25ce381009bc33eb05ad4353⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨283,103189,0xa9ae999a1b66d0a00a9bad6ede3f154a0000000000000000000a7107863313952800a73681067dbe12e00000000000000000009fb48191791cdce00a18474f2585c45e00b33ad51acc402c000ad942bc254f4da400b17e4bb91eeed1e00abd9ae487b0251e00af96424b3997d1200a9c35c98e42accd00ad6acc91ed9883900a74fd00f150f29f00a9bc7e19f8baab400a30d6d31641fc5e00a1b7a4b8f0c3e74009923925033daa67⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨347,103341,0xa7125ae51acb4d1000000000000000000000000000000000000a377b7ed24356a30000000000000000000000000000000000009d724283539c40400af86269714e83bb00a9f12485ce778f100add9e892419fb5100a923dc8da40c15100abfa1e8f962ab9b00a7182d99769c5fd00a9c8aca775741b500a3a0e2dd8ff3f4b00a71b23bf7881fd4009f2db83e72b72b6009f0e3b6ae4fecce00954a45c09af432f⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103537,0xabea890a63d649000a735aeb2ebb7b4a00ab292909d9a993800a56a8ad4f09f88000a93ba868259971e00a35911dd38db77d00a71803a9f2c7635009fec38eff8e6f2100a34a0cd2045ebff009b311fa6922c2f2009b35004d4e5e09300913501424fc4e6f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104256,0x9f885431391189c009f9404d5a16c918009f9bd1f934b4823009bd666b4f51a0dd009d0cc46c355fa22009d1fbe432732835009522a216ea8969d0097411dd589ad9c30097993204ef498fa00a93113d28ce130c00a38020622ca102000a76e242c51ac9a300a1bc6c0bf6e3e1900a57ef37a79de4b1009fa0fc8a9b7ad0a00a34ab6f7b7eba48009d2bab2da782070009f73ba0fe5546960097d10f1a217310f00975083c1c09a0a2008dca43fe5e3a70e⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104537,0x9be7e03606fb8bf009bf52d0f98a85080000000000000000000993868c6e6d393e009961385ae503bfd000000000000000000091ea72e6d2f85f20093cb30fda1ec91100a571a685d293d42009fd0e7e5e3d536d00a3bb6ae9a64c57d009f0d3df2f26594000a1d2de18fa64f40009bfe4baefd278dc009f9e6f485f1a3c200997bf129302dfed009bfd820b4440f98009535da7fa841a910093d234a39dcc2f4008b2ff9c1578a669⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103981,0x992d95d4cb0e89a000000000000000000000000000000000000959b13c32945af90000000000000000000000000000000000008f587735a54d2e200a1b715faebbb1fe009d144a26980cb9200a108ba1325157f6009b4221d2cb09329009f1917264e7068e009933df1612d41c6009bf8a115abc85320095c7d0fbf5161420099364c4a0c9c8a600913ec5760c1336b008f90e8e7b8fe1c2008324d9f5d875a36⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103866,0x9dfc94be835c1e600993fcc068cf50c0009d32414608870f6009773eb71bcfd05a009b4277a8d5a22ff00955d92ae3df904f009919460e166f69f0091e17f907aad4a8009538a4f00b7624d008bacb2fd6017c5d00879fea9e3acb00c007b84499201b815c⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105147,0x914e53b6f5d5f6500915e7d5dadb0e8d009167a41e13ac07e008d41c87d39d09c0008d93cf4736ac1e3008dbc31602f89573008316678971cff1500874744f8fe4c7990087bec60f21dbbbe009b20617d86a66cd009568cb1f44f21ed009954eed4e43c7d2009399cedd4ca5d0c009759881db3eba9500916de06bbe41f65009517d4b92572a86008dd5b47cdaf554e009104b9592cb35d3008902b63f719cc83007f69cd05a2b7dcb00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107112,0x8d583fdb719a086008d671c369e9dc510000000000000000000894d27251f43b3a00899f2509b43582300000000000000000007da3697c8352ede008351785251ea5c20097351b1bb9f78f000917fb82849c911000956628365810375008faa4a4c9fee9c5009362790fe797689008d70faca9aeea2500911b98a3655bbbd0089d1ba9eee95629008d1ae5aee21dd8100850b0dc7ed480810000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108395,0x89640d0989eaa830000000000000000000000000000000000008574566795f007000000000000000000000000000000000000079b07c0f5ca93a700933e5cb4335998b008d89372bfc22a6500916c930c6b88935008baf92d1d46997f008f64851ccf4fc9f00897013f67f90054008d1af0da8dcf75e0085c15452ae8f3e500891af491fe081e3007f9370097e0ef730000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109408,0x8f3f931d99ec6fa0089892557c325e00008d69d9674f1efad0087a9c4e579fdf8f008b5afb917cd5f950085606e4ba323b45008907ae340af72ac00817df6a52e836e60083ce2fa8c9fc80b0077028341057b4f60000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 5595449740305031569495571068398278274153424936390843035589559068

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N62
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
