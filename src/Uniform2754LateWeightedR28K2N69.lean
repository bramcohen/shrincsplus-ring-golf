import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N69

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,69,28⟩
def factors := Factors.ofNum 4259 5102 4413

private def p28 : Recipe := ⟨0,65537,0xcf909739ba7fc3200cf4078fafb9968f00d1909739ba7fc3200d14078fafb9968f00d3909739ba7fc3200d34078fafb9968f00d5909739ba7fc3200d54078fafb9968f00d7909739ba7fc3200d74078fafb9968f00d9909739ba7fc3200d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨35,65538,0xd7138a2db69d5d900d7143f9f6c67c0a00d714b6ca43b5c2000d753181f44a96fa00d758c2429c79b4400d75bfc8771ebf5200d730c32a16edf3400d75e7524da3193000d777423c4dba35100d94e0fe4578a3fe00d543d7f001f02de00d9b875945d405fe00d5aa9f9ee63750b00db201f5d664564400d71507fa5ef7e8c00db73c178115af3a00d75e08d9850326500dbcc729373784cd00d7866feeb60adc600dbbd61ba0175aac00d1c506817b757dd00d71007ca011d54400d710bd3bb6e7b7400d71134668e35b8a00d74e7dd8702ee6e00d75427fbc7ff2b700d75762409d716c500d72ad541d6afccc00d758873c99f36ca00d77154540d7c0eb00d5c6389bf92388000d53fe217ab7980200d72b802f44a097500d5a555014bfcaf700d787d2f48cc706900d7118596a977df600d7f92ae0298ac6f00d7596e92b0889d800d936d5345b4cb5c00d780820675ccb5e00d918cc3294df50400d189b4a2ecdcfc7⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨56,65538,0xd754cfdd1976f2400d75678f747f2dfe0000000000000000000d723467cb86ddbc00d72b042fe8f42160000000000000000000d3af02a6cf9dcbd00d51be9a1bcfd13300db623593a97785a00d7442bb1186a87c00db7b2c53ea5bda600d75882ad3565ea000db85306685fb1b300d7579b584ea898800db7188dfc64fdfd00d72ffafd3ff228400db1bd413b56624a00d54aefa406228f100d72ab0e691cb92100cf8efaf0a2286ed0000000000000000000d74a26d050685a900d74bcab8e22bacb0000000000000000000d717347547c9d5f00d71eda8ad66ae220000000000000000000d378b9d2d0663f100d3ffb6e4ed0157300d7e797443a8770b00d73bb735f22f36100d9055ea2fd2d98100d74efcbaa9f114700d90cb9828e00eef00d74ce9900dc65ba00d7ff97bb617ecb500d723c25bd5f9f3300d78862c40ecd72500d52e5262f0ed32600d38bf01901a0d8b00cd93741fdc8843a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨44,69822,0xd5d635cb61478b3000000000000000000000000000000000000d53b3dccc23d3e0000000000000000000000000000000000000d1aaa5867ba80ed00db6edb013616fd400d74090a9e31a26900db514c8690981dc00d722502359d024700db21422f70b8c0900d5d9398492a59dc00d9bc1029bb04a6400d5456de6b00055900d908a95574377a900d3103a14fe4010200d3d75557af4e75e00cb95b3b7218928d000000000000000000000000000000000000d5b3839e61a9136000000000000000000000000000000000000d518748d05d3791000000000000000000000000000000000000d13474b1d69db7000d7fdb943125878c00d7304416a87b09d00d7d60a5ba3ba24c00d7115a6bb94b3e300d7942c5eb6c7fe700d5b670d005dd69b00d7375844cde077c00d5224d931fb5ef600d572f335327262300d1a41dbcb24bb6b00d13a2177ced1a8700c9b2fa4d530062f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨169,77097,0xd7506d2b293462700d5710ea6b32be3000d719fd65b2b6e9800d5287ff4fd9b90100d5b25753761d34600d39c2e6888bbc1700d527bf0ea0b14e600d1ca9687832119500d32d781203b31a900cdf67b84035cb6200cd6852c4123f1f100c5de65c130e04e6⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨392,82444,0xd1376cd3265b5f900d13eb7c3dacc81b00d14381eb03261e700cf05aefec5499d100cf261b6f9e26b1d00cf3894e9f7e6eef00c7939468f26cdfc00c9e8613a72128ba00cb41f6a1ac277d600d7a96830a4a02f500d35cfe65bedaa6000d745287334e69e900d303b446257d51300d5bd670fa71cbfe00d146c549ae4e7a900d5030ec7584d61400cf444e122fe15c100d1a06dce247199500cb718fba55eeee200cb2ec110f884bf000c1e3bc60064e0e300d1351c74dc527f300d13c676590c3a1300d141318cb91d3e000cf0313656dc53ae00cf237fd646a24fc00cf35f950a0628cc00c783dd51435048000c9e085ae9a843fd00cb3e08dbc06057600d52b0648179852000d35aba8ba03f52e00d3cb4f9dbd3522e00d301ff34d519d8000d33bc872877b35b00d14474eb64459a100d171c472a1cac4800cf41b278d85cf9e00cf2c077bec7a36e00cb6da1f46a27c8300c79addfa7385be100c1d093fde349ff1⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨449,86074,0xcdcca026f8803e300cdd69bffecbf9040000000000000000000cb81137b166057500cbabaf32e6682ad0000000000000000000c55de946c60863f00c754b26b8cb52e600d55b923af9827f700d1186e39eadfc8b00d3fcf610b77b4ec00cf8f2f3f2ec8a7200d34d1879f81bb5800cddd888c3ce29ae00d1756df1491e6d800cbc7e90b7fb71cf00cf28d890440ffc000c7da7a9dc5d63de00c760ddcf08b7cb800bf311a5e4d3cd470000000000000000000cdc4d2ac0e21b7600cdcec0d233378ec0000000000000000000cb77ea666ce828d00cba25098acc277a0000000000000000000c53feaf822546c000c7447d78a7733f000d1ea17b80b7da4000d1149145d418d0600d1689da1a2fdda100cf8961ddf81cd6a00cfd998f58b181db00cdd5a40958f341200cf0aeedcef41dfd00cbbe687ac0c5a7800cbab01de08da46000c7c98811fb175b700c3e99727bfb0ef000bdfb0fbf4df5577⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨484,88169,0xcb4936adf9a9249000000000000000000000000000000000000c9171681a8dd7b3000000000000000000000000000000000000c3354809daec54f00d303f02f9c63abb00cd9f9be2e73f13b00d173ce2d846b2b500cd20ab20074048600cfd9d29296e589600cb4ed33bf95868a00cf014d77adbe18700c9302da0e5063ec00cb8390bc5148f4800c508a1d0c73a5e200c3bbd0ebfeac2de00bb4f99a17aadb91000000000000000000000000000000000000cb3f3c78d144e6f000000000000000000000000000000000000c90b40b7ddf0f6f000000000000000000000000000000000000c30fcd43d8a2cd300cf6f1fc3553381600cd95e6c7352d82400cf07e505ba445bf00cd1951cd8e34a6200cd516b7d8ea0d0400cb44c6922021b1e00cb7086ae1e8cfea00c92408f9ef6237c00c91764944c4f93d00c3e7979ba75176800c1355bcef5abae300bb093f2868ffca8⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨417,89862,0xcd0406c25b9997700cb1937b2414aa1100cb6e8fc0882dbed00c97c5c4ca9f4ae400c9c7a5dac7b1a7100c7a56ea5476a7ee00c7dbd522f5643e700c55c3eec93b07e800c54a442d172fd7f00bfbc0ff515f09c600bd74be388b4715d00b5db3f473b46bd0⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨298,91883,0xc3e178c8a434bf900c3f06277831502000c3fa2dcfd8c66a800c136bae764a5c9200c167f966091a90600c184086842a95dc88b9799fa0778e1de00bbaf1c1bba4edcd00bd1c4945a4fc07c00cbd6513ba30c7eb00c7719924d48356500cb3fef60d40378200c5e4e1057f8395d00c97a6cc54243eaf00c5006d064f57cec00c76d9745f76a42600c195d67cacc3c3b00c3b835d2c2ab98f00bd4659b11c3d1bf00bba375bbf273b0a00b36624c1ae0916a00c3ebfd17c9ff5db00c3fae6c6a8dfa0200c502590f7f4884400c1404ed60b40e6300c1718d54afb5ad500c18d9c56e9447ad88b9b2b53097074db00bbc275603c0022700bd25f5e7e5d4aaa00cde8845059d3b2700c7786ee90fa0bcf00cd4c50bc2b37ba800c5edf46d8e0222300cb89118ac45c5bd00c505af2de23d1dd00c97bbce8848537100c19f6a6b535ee0d00c5c93ea7f2840cd00bd5006535d15bed00bdb3b102404d7ac00b3840151e4fa5b4⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨623,93436,0xc12604c5d737dc300c12e6e2061c32440000000000000000000bd9073201053c4800bdca35eb048cdcd0000000000000000000b74802ec989591800b932efae9db8a6a00c924d0e847d4e7100c3c911bcc0b76e100c7882fe897a5b1100c32727b48528b0700c5ca24b70aca53700c1344928f57202a00c3be474dd8bb71000bdf0ab18bd6282900c12597019555e4c00b9a91e448ba5b5300b92acab858fa9f000afd6e2c5caa84950000000000000000000c13414540be4b8200c13c9ccfcc1cc2e0000000000000000000bdab82ebd7d8d3e00bde60a4960d45330000000000000000000b78f82a8c88539600b956c2fa596409100cb30259dc4dc7c100c3dadefa8ec61c900c9975d032fc3f2700c33337ec914bd4700c7dbdf32c00d37e00c1428d0dbe4dbf000c5cf8c4033e671e00bf067e1a00bb8c100c330f3617d053fb00b9cec46e67450ba00bb365aa08b2c11b00b12b67c37f7e9cc⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨705,93815,0xbd70b9fb6ad7bee000000000000000000000000000000000000bb11c3eb29eb8c7000000000000000000000000000000000000b51eece775c941a00c564ba6caa601cd00c115f1b16ee1bd400c3dcc9c9d2c23e700bf66b71484f5f2a00c317410a379fc9800bd78b33ca97496b00c1132ce8c77da5300bb30afa35d1030100bd7266ffbc938e300b5df1b6e75b347000b57b081e61b703b00ad0d2c48678a380000000000000000000000000000000000000bd8e5ec7e851b71000000000000000000000000000000000000bb2fb4738d5a725000000000000000000000000000000000000b56cd07131eb08b00c77288436ed7e4e00c127bffc397fc0300c5ef3cf8ca1212e00bf7f636a280c45700c5220f6684d6d0800bd969d1cc0f2e4800c31dd2dda975da000bb4f96f49277e9e00bf80bc4c11f7a3e00b719e90cae31a8700b789b2e6ceaf00a00ad72fa9da47e0aa⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨783,93791,0xc3c35733e947c8600bd73349583889c500c32da2c15036dab00bbe2dd237a36c8000c160b6a21b459b800bb009d64440413c00bf57d0489d6a24a00b79f35c49ac211800bbbc3092716a5f800b339bb0a1b9ab2e00b3bf27a4e51d36c00a99d19dfdd9f7d5⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨480,98582,0xb7546dfb1042b7800b75ea353b02e94f00b76557b2abfda2500b3ba653562f625900b3f9dfe4d96a20e00b50f05a8092a3a688ad4d38f3c3e80a600af4b09df2e6183d00afb005588c6856d00bfac51b9291f15800bb25b07916944c600bf10613c8bbf23400b968cdf4eba7ee400bd2f8738086eaad00b769e90cce61e7400bb1a464127f7e6800b51a7f81045f0a100b75eac575a0ee7a00afedd2a9c6a9b1b00af8ebdab89d9d9b00a7369f0e69f8a48⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨327,99452,0xb3ba73e029233bb00b3c6382cbf22d270000000000000000000b13029549c54c4a00b1571153a5543da0000000000000000000ab0c67dd087e29400abda3f9087a6f5700bd16a3b2dce4ed100b77854a1cffaac900bb5feaaa9898dc300b5cbd2fd7f2e54200b987ff1b263dd8400b3ce6833610275b00b772fc7bb1ca6ff00b170eb5d8f8a5a400b3ec84003c039de00ad454b449edccab00ad0edb687fe21e700a38acd2432dc476⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨380,99589,0xb126fd8ece5977e000000000000000000000000000000000000adb10d83d11cd2b000000000000000000000000000000000000a7d0d17a5667acd00b96b64be4f02d9600b3e6a892557d6d100b7cafdd6bd1f43b00b329b40c73a6dbb00b700802bb082fa600b12cd0203521a7a00b3e7fa03ebf0dc800addc758bce0262400b1430ec2b91044f00a975d4ce15807bd00a95aa0c1d80c19f009fc8c9ed0fedb24⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨455,99950,0xb5dff695ede3ada00b13dfb08edb6d6800b52daa08788788300af82da6582b9e1400b34e25c7bf65c0800ad81cf6d120969a00b136d51965fadf500ab237ac2caf865500ad844cac947a45f00a585fe906a6380400a5979d78835d238009bdf37d4da2bb86⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨324,101204,0xa9c3a1dfbfc937100a9d148dd270b06e00a9da4045f3b500800a71801f178444a000a741397fef95ac400a758b5a1f853223889f82fc92fed50b700a18aaea29cb553300a301b42f52478ff00b33ce561707cbc000ad9d359c76cc51300b1884ebe9f4672000abede2baa75c5eb00afa8a179420f64800a9e05c1ecad1e5200ad7d452acec33d000a7679cb7782b8a600a9c107b27ec976000a326a577dcc926b00a1e8e3d90030102009968754c60ba15d⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨297,102199,0xa72139d01d6cee400a7290d4a4327bc90000000000000000000a37cd980ef2304b00a3aecaf5e7c971400000000000000000009d470dd707baacc009f1ef7f6c69885b00af96adf6ec20d8400ab0604299e488fd00adf36a397c51bf600a937027bd424dc100ad0dabe8afd606b00a72e7f82f6cb6a800a9ecad863e9605000a3cffeda459f03600a7395f1d7720769009f88466af1924ef009f56253bed9865e0095de1aeb2eff94b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨356,102359,0xa37da4f3403270d000000000000000000000000000000000000a10ec0d51e9d67e0000000000000000000000000000000000009b1f528877c9a1500ad0585f7081bf3500a74e5c2aef9f54900ab4137640cc927800a58d88871689b8600a95c7a6fa78121d00a3854f5644338ea00a74140d30afe07700a12a5e7e1512efb00a39c3689356e6cd009bc96cca0de7e5c009bbb71fd83523de009319f0c32f7666f⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102584,0xa9552a7e0507b2700a3b00fa6aab1ad500a7a1d15ea06928b00a1fff9402fa1e9400a5c2a9649037a1a009ff0f5bc4b063d100a398761a3b453cf009d6e0b84990b47e009ff341c7ad7cf510097e5fdf314d8180009907f615134d2c6008f1600a7aa02878⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103303,0x9d25b3d6817f5d7009d2e1ecc477af7e009d33bce8f3a5d9200996d665563bf7b700999f52f01fad50c0099bb8c13e96296e0091f15ba5fc50b0c00950858113c6245900954e7d1c9e7de2a00a5b7f8a9e174d2400a115d1052e21c3300a50ae341555ffa3009f456632439a4e100a31b8cbee2d0163009d377545d4c307d009ff4f9a67fb4d700099cd48ba137b3bf009d254d848aa9cb200957afa48e31e72b00952c86995aa1fd4008ba47706dca57f2⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103578,0x997a80ce40600a400998454a9274c10a000000000000000000095f72965748fc7d00971a863b398db7500000000000000000008fb149536205dae009185808dd995e2100a3145890bbf628d009d5c9b2a6cb0cff00a14f19190381a09009b98c1a3f4c8cff009f6655798c1e42b00998b10381f67c24009d4511af5a3c8a800972ec50b38cc72300999e1afa9ba091a009303726d59b8d7a0091aaf9eab190c4e00891e15b70b372fc⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103036,0x95e239b011d67cd0000000000000000000000000000000000009353899860d2c210000000000000000000000000000000000008d37339ab44b5c1009f532ce903252f70099ac1a8fdac1640009d9d4f33e37ec7a0097f916502080026009bbd612a902fbe80095ebc821fcb09d6009997df2ed2c1be60093762a125c238bb009702c863e37d2b1008f13a9f368f0f0e008d7def493b2610300813ca5ae10d25ec⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,102979,0x9b93cc85f2851c00095fd33f436148760099eb2036f90466d00952b63d0c73f0fe0099061ec384fe52b00931e4b0cfb9ddf50095d1faa99dc6b55008f9580090df900600930b2c0d6bce90600898788f85edea050085c0163c36b6a310079ca272c70f8e1d⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104315,0x8f18f65091ac697008f2632f7937070a008f2db1a2101e031008b17a4e8bc0ba0d008b5cb950e901453008b7ebbae60ad6c5008101e3b1e4f9dec00852bcda3e00b176008598f298e061e280097d5a4c356311af0093268362ffaac88009718260f0dd1b4b009151ff3eeee7fe300951fa50f9cbf7a7008f32ccf91ea749b0091dad9d95499c8a008b9437f175ff5db008dcbbf070d8ab820085d9791c9ece091007dab5ba7794daa100000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106322,0x8b279fa96265369008b33fb291e555df00000000000000000008728384fbe7e20900876dfe65cbb375400000000000000000007b8481aa9206b0400813525d4c7135f00095019294a7abb46008f407a045a0883200932cff0746f91ae008d6783e28ac2c3400912d9983c1e671f008b3c30f3d79fd97008deb3ef191763490087990d0ab3fc9410089f968baa0a3a150081e8e3349b12f480000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107643,0x87376f8a5b7d6d1000000000000000000000000000000000000834f06b1569402e00000000000000000000000000000000000077909da36817eac00910f0c1a54e7cde008b4f7c6576d0c40008f38df9d94d4a7d008973944cd530487008d35757efe5211a0087419a7193ee0c70089f2ca7fdb4c1c80083913772d6fd4f50085fdd8ab085ab84007d71943e04ba7230000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108734,0x8d156e730766e7a008755eaa42e86325008b3c518b2bc6a930085753691033c9030089323d774c8096f008338c50b619816c0085d71eb90628caa007f599204d7a17370081a2960334d1ca50073deed4d589d5350000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 3135295539457790235174418322371841454681403027562011150284261855

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N69
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
