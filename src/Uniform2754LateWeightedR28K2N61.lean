import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N61

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,61,28⟩
def factors := Factors.ofNum 4277 5216 4447

private def p28 : Recipe := ⟨0,65537,0xcf998aa5fe974a300cf47a21e6545d4f00d1998aa5fe974a300d147a21e6545d4f00d3998aa5fe974a300d347a21e6545d4f00d5998aa5fe974a300d547a21e6545d4f00d7998aa5fe974a300d747a21e6545d4f00d9998aa5fe974a300d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨43,65538,0xd7154690440789a00d716000fdb42a0800d71679e4590b4cf00d753c86b8c3310b00d75992f5d6ec16b00d75cdfb105a286b00d72c42b28ef612500d75afa0f0c53cb100d7745504001591c00d951613b6e7738300d546ff3da7c14ca00d9bc560682fac8500d5ae3e5e85b0e6b00db222287f22153500d716cce4dbac42100db753a79a67f46200d75ef7ba449ad3600dbcb9e24b9606d800d783d989054601500dbb619e267a865c00d18c65a54ffd1c800d712417fc53dd3a00d712faff5c78ea800d71374d3da4196f00d74fd38449a5be800d7559e0e945ec4700d758eac9c31534700d7272db7e45e8a900d755e51461bc43400d76f4009557e0a000d5d5014ad3d99cb00d54397d6205e40e00d734e93e18724b300d5a9b0f4a3b376100d7936bf6459213200d713c7d45ce28c100d9034a65cf5eaca00d75b02d3020d81200d93d3c7544ce5c500d77ec48e5aae79900d91a02fee0d30cc00d159e3c14fcef20⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨68,65538,0xd74f7b0d97bfe1a00d751271c726c1f00000000000000000000d71bf76056eb85e00d723be036fd01af0000000000000000000d38a6f2b1e8863800d5096938357ea0000db5f615039101bc00d741671d486784c00db773e2088c374f00d754acffc078f3f00db7fbe8b2a64b5700d7524b8555a824600db6a0907c167ae100d728bac899ac52b00db119eb3d78579500d5386b4576a49f200d5f7cf959c10ca200cf39d02b6d63c200000000000000000000d746817eddb72bf00d748291596abf510000000000000000000d711eb413f0e81b00d7199d973a152bd0000000000000000000d35e62a4c95d45200d3e53530d1c515a00d7ee90505f62b2a00d73a3b95776c60100d9087ba612c818100d74c9deb93ca74200d90ef178994a39600d7494a72fca74bf00d900487bef66c8a00d71e8d7a7c8ce9700d782e51610f2b2200d5212206255dcdb00d354f5d419640af00cd47c97e5edff8b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨52,70019,0xd5c03ba8620d682000000000000000000000000000000000000d5260df44e5b011000000000000000000000000000000000000d16b45bcf6bf62100db63a5f7385c1b300d73663d4df420e400db45699a4d2245500d71790ecc10756700db14dfcc0063a1700d5c335378f9721800d9a31026eabd60900d53011ab43e4b8c00d7e35c03b9e4d7800d1dd642498e695200d36cec021035ccf00cb1ffa2cc508e94000000000000000000000000000000000000d5a42cb80cd465e000000000000000000000000000000000000d50a71f74d90f8a000000000000000000000000000000000000d110b8eb66dfeb400d7f9513f311ea9700d728f2ad04f2cb000d7cfc6442b3cdee00d709af3cf9266e100d78bb6bde6ff7de00d5a7134aac8db4e00d72c9fc03477c5000d5142cf7883ae9000d55accce2c75f8100d17dce65d34f7a500cff1d2224620c7c00c946bb99d86a90c⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨182,77450,0xd74435238c930e500d56051e698b0f5900d70d72bf1fa9ec800d5192dbeaed68bb00d59986d7194330b00d382579fe982fe100d510bda8b9e8d6700d1a44da85f1accc00d309ac61e0abbc800cdab3bc0b88e2c000cd04f151bc19f7500c54c7625d14cc28⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨368,82999,0xd118f758212b08500d11fcd3fbb34ede00d1244a894b167c400cdc63eca4c9de0000cf00d6e243bcde300cf11c586f279e1700c731ec9aca85f2000c98ca2466014d5200cb087189a8ce09400d78ba2860bff7bc00d343ba1877cd7c300d72be98feb2eeb600d1dd4626b1fad4000d595a07717852c300d1275989bf70e4f00d3ce14ccfbe917600cf1c8422e6f64df00d16355174f097c600cb30e9dc0e354bc00c9b0ddbfe2b027d00c156f1d87cbd0da00d1172bbed12847300d11e01a66b322cb00d1227eeffb13bb100cdc2499196b39ec00cdfdb88bd18f7b200cf0fcaea9784c0e00c726a36c9376b6600c986fdaf448d37700cb059f3e1b0a3a600d51c724249bd1f400d341ef92ddf9a7600d3b167a35c1473000d1da97d3a21e89400d326469a30c8a8400d1258df06f6e23c00d151a46619f1ce800cf1a89868c012d500cf069d7b6e9f2b100cb2e179080717cd00c72deb6c5f38afc00c14ac6ef6e37eee⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨425,86812,0xcd8f984361e21d400cd98b32592ea5d90000000000000000000cb412e4e8e8bc4e00cb67367519ed4fc0000000000000000000c502e697416d18300c70b81592f2c02700d538a6c6272075700cff6caf593a0bc100d3c52280846452e00cf61b33791329e200d3241ba34f708b100cd9f0477eaa4fdf00d1404730e295e2600cb806f791dcbcd500cdea6be371342fc00c77b7fb475fcead00c5f8dac68be805100bda763e41dec2e60000000000000000000cd89ca7ddb54c2700cd92dabf3b4cc1c0000000000000000000cb3a91b9bd1fb1e00cb607142c8f070a0000000000000000000c3dce0b94ec79f000c70067c136d18c100d1c2fadd399113300cff0e0321b125c700d1488198201cfc200cf5d4dfa1d6a46200cfa90b2fdcf69bb00cd9924d3e6715f300cdd4cb59234ab4800cb799080eba268600cb698684b37477e00c76fddf3c257b6800c37024122aac9c500bd676bf9c7b95f0⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨475,88987,0xcb135acd6a075a1000000000000000000000000000000000000c7c2ea2481754ac000000000000000000000000000000000000c1c0511570d974800d1c2f0366e4052200cd67210cee5dd0000d13efc2e23edca900cbeccafbb08348e00cf904f5c1adafa200cb184f9928029d300cda9a2e6f02693700c7ee8f1e32fc72e00cb35b07a938b0fa00c3945335b24ddaf00c334defe6a5c2fd00b9bfd0c2344af8b000000000000000000000000000000000000cb0c3d8c70daed4000000000000000000000000000000000000c7b286601c0ae24000000000000000000000000000000000000c18efbf531b5aa000cf45c6a0207bffe00cd5ff9fb51e176f00cdcf54871ec201500cbe21a317a5eb3d00cd23bd5036e751400cb11248787b5a8b00cb3809ab7e6406500c7ddb8157cd39ac00c7c97ad5b51a2f300c378bfe6f35f4b900bfba244f76f032100b96ac6630191ced⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨445,90668,0xcbbd023c0e44e4c00c9d753bbcb592b500cb3656b9a2a51a000c93b1dc81ced51e00c97bf7f27a0420900c756db0e94d834900c7845c0f65985a200c512e343895599c00c50372ee1474ed700bf408183af7438f00bbfc1d64146f16400b52eb3b7c4676e6⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨299,92699,0xc379183a034e8c700c3853a192b409c800c38d31f22e141f500bfd2cd7e1f3139300c11045ae2bb994900c1266b9638b2cbc78b90052b7015c5fd00bb2dd0800ee437700bb910782274dd0a00cb7e65407458f5800c72b6766bb023fb00cb0171bc1b06c7d00c584322fa3ad63d00c92bec9a57d0bac00c3929fae3b3cc2600c71b242306f80da00c13479819121c6200c344d56658a089b00bbcdbfe9adbc26000bb12827248ee16000b1be631278befb900c3808476330f3e300c38ca6555b014e400c3949e2e5dd4d1100bfdffd2686a040a00c116dd825f7118400c12d036a6c6a4f878b926401ceb1d70900bb3a3c91001327f00bb9d7393187cc1400cd8ec7a70f5525700c73057fd951049700cd0c7993a24f3a100c58ab1aec1cbd3c00cb38c66594c3f4300c39a0bea6afd74300c92745d7672c7e700c13b1155c4d949d00c552c06b133caaa00bbda2bfa9eeb16a00bd1e45791e7e09800b1e19ab58aca2cc⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨623,94315,0xbfbb9b42009360600bfc8f48195f77320000000000000000000bd20ba45a02474a00bd4d5e89ed9aea40000000000000000000b5ab315fcf8970200b7a04408b94861500c7cc00dfe4e566f00c3659ca5660546c00c730a6ac642c9dc00c1c808c23908c0f00c55e159486937c000bfd240ab77687f400c34cd8ef00c1e6600bd6b1f31d7cad6a00bfa3849ab1e92a300b9248d18bd0c5ac00b7760e7f8835e0600af1d81711bd8d780000000000000000000bfcea865d95718b00bfdc2d96c9d42a90000000000000000000bd3273894813d1000bd5f9f1dfb556330000000000000000000b703b604bcc488000b7cc77b1cd87e1e00c9dfb6897cbc1b100c3720fce254a47c00c93db450971767400c1d8b5b1ef1481d00c76d15913bb79db00bfe597b0c7a282f00c55b1bda7e5235500bd7db5a3736487900c1b57e3132b89fa00b93bd2a990665d700b986156e8f13ef300af66ab4c93ba159⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨710,94764,0xbd0c15f64cc18b7000000000000000000000000000000000000b97e1bbbce7aa72000000000000000000000000000000000000b36bfee3550af7300c50e33ad13fd08b00bfa346fd85a952500c364e4c600db44700bf0af2dfec1452200c19afb972f49db000bd123b49e7743f200bf8b65f2198d67600b9acd8e76c31c4700bd000a7ef36d17900b53c76ba8a5180800b3cb883798333b100ab386a780d6d14a000000000000000000000000000000000000bd1f5b7aec2ed8e000000000000000000000000000000000000b9a3cc0d1fbb3b1000000000000000000000000000000000000b3cb29936c0ec9200c719c773e67048100bfbb43198b3591800c5742f735cb4a9800bf1b574873627d700c3ac978ed1988d000bd25aff43db61e400c19c56f85115aea00b9d3d1322104bbf00bf0b02f213eb2c200b56f50892eb2f5a00b5df38b5ba00ad100aba8159028ee109⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨808,94767,0xc34a96a532e4ede00bd0b1001aad906700c1b4950badbd9b300bb566cbe68b672400bff5d141e7d197600b9637acf36a108b00bddd7db356ebb8800b714a91fc5193f900bb283f3617490a200b180987c0c0297b00b3048d6643197d200a7bce16a35917b1⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨472,99948,0xb5c6d3fafc842bc00b5d5264111b5df600b5de8e286d586dc00b3196d83638812600b344154ea5eaaf800b35c6341c12a1ef78ab825ce9534bddf00ad87ec0476bdb9900af021e5c51797c100bf2e3aa1b6cb30200b99babe9059c51800bd7a5de28b8a52b00b7f0e5bcd66668300bb9c795b51e89be00b5e4f6a5884d62900b9740098459c74000b36bcf7ba4c04c300b5b644661fa2efb00af2828da37bd1d600adc0b0006d8676000a54551a11bd808c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨315,100783,0xb31ae03e1d53a9f00b322ddd9bd3b23c0000000000000000000af72d576904607c00afa5d9b5af663240000000000000000000a92a551769bf18c00ab0f3ddefaae0de00bb77708339e07bf00b5f7d90d83d8d1f00b9d30243341ac9200b52e9f8e0a214aa00b7fd5bb4cc82ce300b3286e35b0711da00b5d48a9a43c47e200afc7c97803797d300b32967759c59e5c00ab7a502611fb15b00ab22a3451453eb700a190a1d556cf39f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨369,100856,0xaf6a2f8ea5b0c30000000000000000000000000000000000000abfe1b8992ec835000000000000000000000000000000000000a5f37054a08e3ef00b7d3eab2f9eb1ed00b337812b5afa77d00b72347c9df6d74700b1770eec5e647bc00b53f3a473a26adc00af71d111cdf171d00b327e4d2d97bca200ad1accd9ba3205a00af7886beafa9a1600a79f92d001c611500a76002d6addb1be009dbad89f306a92f⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨449,101132,0xb527d4035b9305500af85f573537e93400b36ee99b132b80200add364ab40e25bd00b18efe10d92ba8800abc7639eb1bd66900af69e5ab042684e00a94b7af1d259d7500abb17f25b6bab0800a397e9bb15d301100a38b64457fac1660099b496eb5110d24⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨305,102354,0xa7fdd4be747995100a906f904c12437500a90c43b4b2f44a800a52e32f86d6025a00a55d128d7349cc400a577c7c02f8e932789d7a5ae2b0289a5009f8cf2aa9d71ee900a1059c320898d9600b17699f6e5f0d4900abe6167bd4b261a00afc9b21dee917cf00ab1e3aa5bd14fa500ade637707bcb84800a90fdea52db908f00aba8f436c048b5d00a588ba643adb41000a7dc395640b309000a12c40006b15aac009fceec8c4453f1800973f8b4894a2c1d⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨281,103349,0xa539257f53461f100a5421d780e136440000000000000000000a189e5077b4409800a1c163e0f3f580400000000000000000009b380792c7158fe009d1671fb55f894000adccc733cd2570400a927941c8e7525400ad1741397eec6ef00a759b5dddb8911400ab2801102338aaa00a5485c3e30e8b4900a9076938c93320300a1e652cdba42b7900a540e0e531f1548009d83182d4679b9c009d38775e6a7590e00939b471f1f5a55d⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨345,103497,0xa18cf9d2060f7d60000000000000000000000000000000000009f0e5ad3e4ced4700000000000000000000000000000000000099075ed7688502000ab1be4258c6069f00a5698a4e1439bd600a9583d8dbc8535800a3a7adfe22d2cd900a76ebf5c95982f700a19578e0642d92500a549d5d9e7a1835009f2c4bad6992cfe00a196e2c5d38fb6c0099aeea8440cbe6600997d3f661cf1426008fcf4d71d0e9b5b⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103685,0xa762f3c155e7a1200a1bff55fef82c1800a5ad58434d24ee100a105b9cfec4ad4800a3c702ee90bf911009df0bd5c83b20a000a19252ad0944ad3009b608f3d58d4a8f009dd7a044f345db60095b07cabc4f205a0095b171d4fc87b9e008bae020a05cb02e⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104401,0x9b18c365f96f042009b212d674b1a757009b26cae0d450e4900974ebff35d7f80100977ed5b472ad05e00979a04a9cf85b19008f979fb2a76497c0091c4fe56b90cc2e009320eb3e6fa9dfe00a3b723d81d9278b009f1455366d7227f00a30716740b19ade009d3f1d19d10663b00a11283ae7d485f4009b2a82d1acb1781009dd88333845e95f0097ab1a07c61b620009b07e6bfb8400e200934882885f667960091d4e1539c527f100893dfb3b0a89de0⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104683,0x975b4b6964f0ad6009764d4d304f3dce000000000000000000093ba40a2e53a30d0093f48c738f4d9f500000000000000000008d564d3d28e137a008f427b7416fba0f00a1089f98874f0f8009b4ca83a9e429c6009f3ce9aaaaf88380099809744763214a009d4ce3d298d8e4b00976b5f0f2470fcd009b2688406a3df1400950d5ca6bcebb360097682456140e8e0008fb40b8fdcbcbc4008f439b3c2554b7e0085a44f1bc1251e2⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104125,0x93ab7434657ebf70000000000000000000000000000000000009121e0d5b0bde0a00000000000000000000000000000000000089df42f462446ca009d38cdc367e9f4e009789795a0f5b1e9009b7894bafbc705e0095c9efc66b73a4b00998ef73f34a3d5a0093b46e67f738af200976509bac80142d009141bc68ffb7cdc0093b503d5dc0b8da008bbe7fe795d347f008b14ae7afa78e5e007d8c822524a3ca8⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104001,0x9968d35ccce6b960093c594e7936e68e0097b1ea160dd28f80093075065f547a4e0095c7f1618fe3461008fedb2a0f7ad08200938c923482406ba008d5293c6aac0c63008fb6c20fee19ebd008729c6ca64c2551008319bd1600150a6007703655ad2c4eae⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105273,0x8bd65d67bcaf5dd008bed30f609d693f008bfa1d99f3adf1d0087c275d5b6140b600891ae8ba232ff1f0089374e3649be35f007d820aa000072e50081c67737b4e09c40083363db6ff9dd8f009597a899da73b38008ffdd2e3e4b0f080093e149ad863ad74008f2117a6dfcc38a0091e6d3e697427b4008d01760557e987f008f8923dd086e79b0089493eb8f2bb379008b6c32ea2f5c99e00836750a42969e4f0079e35568361730500000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107231,0x87e2c7f8c87fbee0087f7b8c8a5b7a59000000000000000000083d0c65dcdaf45e008521f47c2905f3a00000000000000000007922c8675d4bd9f007dd4a17dc5a4ce50091b3761bff46048008d0e30f141c8e4a008ff7ebc5c27bbef008b2bbabdd785a0f008df1d12c0e64f40008902d06b7603e04008b8d38388086541008545783dd2bbdab00878a63c443c4c51007f72e2d6366d4260000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108508,0x83f1f68465cb17900000000000000000000000000000000000081033f280e227cb000000000000000000000000000000000000752bd89e672010f008dbf1356a7df19f0089140116c5ca34e008bff5c06ec0790200872e83a16a1ac280089f334fe49fb4c50085016f4bfe84b9f00878b423b7b7055f008139392920b5eb9008389f44dfb13a7e007b181e62e63a74f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109511,0x89bf7a0543582cb0085132ac281740140087fa2323279e8c8008329a4efc73314e0085e4a2995c5e656007febd2231259fe900836f99e1c5c8156007d09b9ca4dc9352007f417d5cc85c79d007166758eb8543290000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 941947317739336571676061254824217372471403208285271346044562178

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N61
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
