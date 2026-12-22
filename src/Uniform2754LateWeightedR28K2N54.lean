import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N54

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,54,28⟩
def factors := Factors.ofNum 4297 5341 4484

private def p28 : Recipe := ⟨0,65537,0xcfa35b2c6d2ed7800cf4f7c238a8bdf900d1a35b2c6d2ed7800d14f7c238a8bdf900d3a35b2c6d2ed7800d34f7c238a8bdf900d5a35b2c6d2ed7800d54f7c238a8bdf900d7a35b2c6d2ed7800d74f7c238a8bdf900d9a35b2c6d2ed7800d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨53,65538,0xd717b7016d0c71f00d71874f30b3125900d718f1b2f569de500d75545119421f5200d75b3323358dd8100d75e941ccaa341400d7285f79fe23d7500d7583570cc0e75700d7722bf39205e9000d955a2575dd8c3400d54b0d5bad41f0700d9c168e6c182bf400d5b302cbf03b70600db24e4e04dcd26b00d71946b0af0041000db7798ffd59254400d760b8fe9a4847200dbcbc9a9cce38c000d7820fabe06a99300dbafdcad975680100d15be48aaf291a100d7152010cf4996500d715de026d6e4a000d7165ac257a702b00d751e13feafda9300d757cf518c698c300d75b304b217ef5600d7240848b15f2aa00d753de3f7f49c8c00d76dd4c245413c400d5e6534f78e281a00d548234361d0c9500d73ff390223ff2f00d5af1bc6613796700d7a111457bcb4d100d716afc0113d65600d90b3c17023261f00d75d552cf123fb300d944ff9293fc6e200d77db87a93a5ec800d91c54533a8e68f00d1310f2d6975057⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨84,65538,0xd74b8afe3c9c6d200d74d3b15cc604ea0000000000000000000d7162250ab9c40f00d71df681a8f2ab40000000000000000000d36bf473eff251900d3f43284c67492200db5ddd26a42b3b000d73fd604f61f8af00db74be85551b24b00d75225c8c4365db00db7bdb0aaf6b48200d74e6243070038400db643f2b59f07d300d722fc34068a60700db095e9972e74e800d52930464e359cb00d5abc2e23329bff00cdf1282962c8b380000000000000000000d743ffb005c2c2800d745abf26fa82890000000000000000000d70dc5f9aa1a6a000d71588c5f3cd64b0000000000000000000d348260cd7be76600d3cf0dd9889340a00d7f84aab4f5180300d739c572eba8bf200d90d0fbeef4315100d74b57c666cbaeb00d912ae89863877400d746d0833734ee000d9024dcbfcb972f00d71a836ecb092e900d78060fdf017b2600d51635348e1432500d328167efe6411a00cd0c89caee3069f⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨60,70202,0xd5ae8f4b470bd76000000000000000000000000000000000000d5150c135b70021000000000000000000000000000000000000d139b72322f1f0300db5acbda944426500d72e5358944b16b00db3bf03acbff3dc00d70ef9bedc2032800db0af162eb254e800d5b181b6b2ae24800d98f044ce9bad9200d51eeead6d269b900d7bef996189ff0d00d1a8e11cc81dbb600d31dc4589a2188b00c9a02da7a8657e0000000000000000000000000000000000000d597cfb70384215000000000000000000000000000000000000d3fe18512dae0bc000000000000000000000000000000000000cfe7ec974961a5000d7f8a940371e88700d7233c11479276c00d7cd3604a3cbdd900d703991360bf03300d786d6d4555ee7100d59ab228d816ed500d7255009bb03bb600d508b212d29734800d548cd414fe42b000d15eff35ebe0d7e00cf8fb148ca90fdb00c7f3febe5ff7083⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨194,77765,0xd73bd6cb12aac8b00d552d6ed868343400d7048db13a588aa00d50cd5e3a329b3d00d5876951c2ba29b00d36d942de1d1e7b00d3ff423a10f345f00d185d68fdcc755e00d1de095e979e6b900cd7170b6a85412400cb82d8f3d7c463e00c3daf4013424edc⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨344,83489,0xd101146eec4c0d700d1078c4aaa0fc6600d10bcbcfe3cb90100cd91387eca4982600cdc858a1d347e0400cde7c18901b038b00c5e9c2b08dbcd3700c949aed51170e3400c9bc0bb942adbc700d773e0f91ac84f600d32f97b47f2a4ab00d717dd3e6311cf300d1bbe23041ae19400d5764845524f91d00d10eb0bb815f9a700d3a27f44405fa2900cdfbb00101384e900d1350d538064c5600cb0104b661ad12200c93dfc7caa8a0f900bff45d90fac8f1f00cfff598c0225fcf00d10624a1bed6b7600d10a6426f89281100cd8e2ed279ca3e800cdc54ef582c89c700cde4b7dcb130f5000c5d0bc579aa707d00c945915dca7b29300c9b7ee41fbb802700d511e372494138a00d32e2b392e6e7d200d39e5e7b813b70900d1b9c3b7ece7ed600d31644567cd04a700d10d491296268b600d13989bc721455d00cdf8a654b0b90ad00cdd54234a9eccf200c9fdebf57c646a300c5c88c80760577d00bfe4b05f27cbdd7⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨416,87469,0xcd611ff59a48a0d00cd69898ef7464750000000000000000000cb11b0966dac5e900cb3428c5412f0670000000000000000000c392ef5f2d0b77300c5af3aab9b7888300d51d6ba2e85dcfd00cfc99cfd18bc59400d399e9e87e83b9f00cf3e985eeba48ca00d304b34182dc4e100cd6f6085b8ca9a500d11828473b83ec700cb4b0ae01ed21cf00cd9e6e8d335c37600c7373485252f66f00c5773769a208da700bd2b3c9e0173bc10000000000000000000cd5cbff01188d4f00cd65213840969da0000000000000000000cb0cd7166800e7200cb2f3018e3d79310000000000000000000c36e533bee4216700c59fb8af5bb646a00d1a5cb7eba1bbe000cfc509ac3de81d300d13084a30119bff00cf3b3a549ba5c9f00cf84cbf89114fc000cd6af284699b95f00cda474acf5341f800cb45fe6bb773c0a00cb39938c56cc43900c72f103bc93481d00c31cf283226641000bd0622a7426afc8⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨468,89725,0xc9d7073756be841000000000000000000000000000000000000c7755c48b9b9212000000000000000000000000000000000000c1521231abbd43700d18ea552387d40200cd3c664b31731ee00d1173bbdb496fe000cbad62ce42ac71f00cf5994ab2c4a27b00c9dfeef54c5ebe000cd6863b5e27a6d900c79c08029ef767700c9fbfaf3894611900c33da4615f8835f00c1b83485cc3554600b9341162374a5ed000000000000000000000000000000000000c9ccb50e90ea206000000000000000000000000000000000000c769ceffe406cae000000000000000000000000000000000000c12d769ae56116f00cf2713ba4f2b8d900cd370db72225db600cd9fa2fa885d25300cba57cc30f427a000cd022175426801000c9d587d9671496b00cb0ede145ccd76600c790252f8d16ae300c780fd10eee004e00c32b30df7f2660300bf4d5aaff97b7e500b7ff40c53e51724⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨475,91406,0xcb863616754267f00c993f93aec6729700cb0d80b95a2194900c90b46931fbe65d00c9456f62fb9325400c71df8b5604042100c7461855085c77500c3bdc590579e73700c3a4ab7a00f449200bddca7dc6d297e400bb6632fbff2260c00b38edb191157df9⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨300,93451,0xc32fdad76225fd800c339f968b03944200c3409ed1d3f827b00bf69adf8c4c0b8f00bfa8b6e78a918f000bfcca1823115e086ab766c7d51fbe51200b9b49b327079fba00bb2414460d5120400cb3ef55c882754f00c5f1c96d54a0a6600c9a96a12e9b3fd700c53f3c85384d4d400c7e8bb0c763796700c34525fab71ccb100c5c39e0ea9deb8000bfe36c131a68f6e00c1eee3457df3d5c00bb513b137503af500b974b3dcc8d0d0a00b12023ddcb8abfb00c3353f48ef5a8e300c33f5dda3d6dd4d00c3460343612cb8600bf730aa62ae608100bfb21394f0b6de200bfd5fe2f973b2f96ab79aa306f08468800b9c51572a1f58fd00bb2c5166260eea500cd4e10bb8a1a31a00c5f91d91cb954d900cbbd90390f05a3b00c5440483a8f2fc200c9ffe0e86d50f8a00c34a8a6c44515bb00c7d901eb1baa64b00bfecc8c0808e45f00c50329e4944581100bb5978338dc179700bb865ae19dd3b4900b13596199452a4d⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,95128,0xbf596ffff7abf1100bf6453165cc25440000000000000000000bbae88e58fd780900bbf5946d0dcb0250000000000000000000b51ff843b065fae00b72479611b298bb00c773ea585126abd00c32015dcf31831d00c5e79e9590da69600c16b1907725c0da00c513eff38dbe93600bf6be94bebd30c400c300754bc0bd5b200bd127c7cdf03fc300bf3625d4a52d86700b7a0ddb5e0b10bd00b5e569bb681ed4200ad67b7fc3039aff0000000000000000000bf66c522bc8f74d00bf71c82554c8f280000000000000000000bbc6900749a292c00bd072dd9aa202c80000000000000000000b564a3ebd58359c00b740bb655fc1f0c00c98587d1bffea0c00c3290db52aa6ed500c7feb6f86656c1800c176fbe3afbe80300c72101b0f6d53a300bf79741a8e1476e00c50c9ad9f73e52f00bd1f1d16a752aab00c144d65f57804e600b7bead50f0c31c300b7fc675d686d4a000adbe4373ab10e32⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨712,95651,0xbb9392f5823df04000000000000000000000000000000000000b91461af27aca32000000000000000000000000000000000000b1df2737ec03bde00c3a6bc6391ca58800bf46b1d0dcdf79a00c31422449f04fbe00bd9ad2d8eac5aaa00c138eda0031fd4400bb9d57586aa84be00bf264c48da7d0eb00b938d6167a471ee00bb6f4312bf4d4e300b3b24188c2f13ca00b3219f4932fbc3f00a97a1b4d4ca8194000000000000000000000000000000000000bbad8a6f84f4660000000000000000000000000000000000000b92cfef5e74fabd000000000000000000000000000000000000b32f5bb704c3ddb00c5bac20fc9120de00bf5764c2d73da6000c52136641f0d18600bdb15d7920752d200c347bfe13745b6300bbb79146ca1943b00c1343ca5cdd63b000b95254cd7d098bf00bd80a820029cd7900b3f1a7371deec6900b52f56f48a85f0a00a9f92011bdee941⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨826,95690,0xc1f5e2d5dff741900bb8e9d2065e208000c147ac54496e00300b9f837d32283baf00bf728ecf9f61dab00b7ffd3a88e6a1e400bd58939b5e5ba7700b57fab36a458c1700b99b6738ca6e29400afeea3cd4635ca400b13cdb140ed0d7f00a5f7c7cba2df2db⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨473,101295,0xb53d6fc0951772c00b547e456e3221a700b54ec23eca2bd1b00b1775f769d484eb00b1b314d390aa87700b1d51a37c0646586aa9cf9ebbfc9301000abe8659d35bec9e00ad4483da941233500bdbce320832246300b92ce4ececbf67400bd1242f9097c4b500b7650ae70eadcd000bb24be33e6ffebf00b5536fe50f7bc0000b900773535ac7cd00b1eab0e29e4364600b51fb00404fc34700ad75ab62b488c6500ad05b7b08cdaddc00a362a570ce587a6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨295,102076,0xb17b96f1b84a4b900b186eb4020623ed0000000000000000000addbc1d35cf831100af10d72a5b538b50000000000000000000a760a48f9a6d24400a9473190d120bb200bb08e54f30341ff00b5611e0acf9eca500b944c21bc5926a000b3a15eff5abb45200b75b39a502c4f8100b18ed0091796ec600b536fd94b62f0ab00af281ec4ace7dcc00b17a790705b93a100a9cfd8b76e1e1aa00a948ffa55de1178009fac790ac76e29b⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨355,102072,0xadd4702ed792b7b000000000000000000000000000000000000ab3d0386c945c6f000000000000000000000000000000000000a51cf578d90fdcf00b73cac8a3216b5500b1a327c1cbf43ef00b584ef157ff21c300aff116fb6e5520c00b3a26bc04d2f31800addeeb49e34b0ca00b17a74b03da9a2300ab62375fceefc4800adcfb0b978d4ed500a5e86c31a8b429700a57fa8d9047910d009bc67dec94ebd65⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨443,102265,0xb380bb67959d28c00adf883e3c6b7dbd00b1d727adda80b2b00ad2a1873e9541f300aff77343ae4fcd300ab1c0d6e735383600adbdcb5df8606c200a78ef0d6fba79ab00ab0084a1c24c6e300a1c596c1d09217a00a197118ab88bb080097a83e85510b5a2⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨311,103460,0xa73141e61d73c8300a73b4f15063a02a00a741e9134576eae00a35aeae6ac9f72700a393548dbec163900a3b37935d83edd96a9b7ff5bb2e58f29009da9ea61af137c9009f1b29e1ee608c900afd4cb1fb5bec5900ab2eaa085e3189200af1ad8651f2c5bc00a95f77a632ab31e00ad272f71d98bc0200a7466874cfbc33500a9f7074697b2efa00a3c7ded21dd2b4100a70cfd0b9fcc938009f462151c93f04b009dc7abf16369fea009527b6ec1a3fba3⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨275,104466,0xa369231b7fe55cf00a37407ddbb72e4300000000000000000009fb2c0dd624b62a009ff4328b7fb6b080000000000000000000993688436d1f2ca009b20a2bf99ac61700ad15b2826dad3e700a76277f96e66eb100ab4c6c0c192f56000a598ca9022e312400a95a2a9194e126700a37b9eec3dddefd00a72c800dce6fdd800a10fe58c3dac6ed00a35f1e68d5be237009b97fde576d46ce009b2a334312c4ea2009172a2879a056aa⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨322,104617,0x9fb96f293eecb660000000000000000000000000000000000009d20d390c21d31e00000000000000000000000000000000000095fd4f09c5c037e00a9495bbe1dc8aff00a3a1617a126e4c000a78a6e9d350e07e00a1e251ddb6349f500a59cef4ce8369fb009fc373882612e2200a36a9852f1c05a3009d4360b9967573a009fae62f85d52bc90097b266b749801d9009764c29ee5b0f3f008d966775dc7a815⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104778,0xa58bf6c98d00b86009ff19879b3adbe100a3d92bde8d13d76009f1ec77d3699b7000a1ece8167baafb4009d0a30dd15ca7d1009fa966ab700a93900996c3ad8e4d124d009bde5b13a06ce3c009398b920caf91d900937d5b8accf20e8008962d3cc2d8a7d8⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105511,0x99205e15ab29a0500992962a4d7e7f8a00992f6742a47449a009548d7e1b7f1d7600957a851c4ad2c600095969a6c3a21e4f008d65f7a82115fa3008f9e7939c3b501e00910a3aa18c804c000a1d76914a91da6c009d275d2a510462500a116ee96c64b3f5009b504c14ca63328009f1dd31a3a2c163009933638137b41fe009bdf00a6d54ba1a0095a8408e53e83560097fcb670f33687b00912fa50446a9343008f87cba6d86d52c00870154bec17b2eb⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105835,0x9556aa5c3c36d430095609b27d498d77000000000000000000091a0ee328e4188f0091dbdc5ce1be4ad00000000000000000008b22467959f8239008d1e3543d203a34009f1125273c0ca41009955d6ce2518a62009d42f304142fc3b0097857d3c685a647009b4d0520b5077770095676df9e8e48ec00991f09067a9fa990093013e245afc9a20095500deeaa7808d008d884c05b5f23a4008d073e799c957e800834bb480bd6dbfb⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105288,0x9197a11d7debdc00000000000000000000000000000000000008f09bda1b709d5f000000000000000000000000000000000000878ce0a7cdf31eb009b37438060050fb009585c73a6d14ab7009971fa4d8b5cb2a0093bf29cec088c480097810be707f8fe20091a0b35551a8e760095505f112e642c0008f293911226c0a800918cbc2f6b513cf008984abf5b8faa910087afaa9b4c2c12e007b0bb8bcebf22b5⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105101,0x975be4e33bb82fb0091b377b11c5cbc800959d64455f6a81b008ff2dee3177fc0e0093ab513ea8462e2008dca24b7e45f53f00916b83a9c586874008b300fc975ebfcc008d8445ff8a2285f0083e81a5a0813b3c007f7ec21c3c0abc600733d2556d647e8f⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106292,0x89a834f82cd0bac0089bd63b18416afc0089c9620ead7ebdd00858764de3ff7dce0085eefdf20ddd5e5008710ff6273f6b88007b389f2e2012d8e007f738738a49bbf7007ffb97839d5c4b800937de44cbb4d7bf008ddbbcc0ac14cf10091bdfada1a45888008d0a76770ba1179008fbc45acb9619010089d18e2419c75d1008d5f0ccfdfc20720087211bb87d5446d0089379b3241d970300812604123691d580077276a7aa5f97f300000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108177,0x85a95b1751375c40085bc77c23fb284400000000000000000008189b2c56bfdfa40081efff41d2e0b84000000000000000000075d6f5c179b062a007b7f1bb850af998008f8d90489e7f5e90089eb95cf9bb9972008dc77e0f1319e1b00890d95b53eeb619008bbba04b0b43e2d0085c9278185194d000895ae96654339e50083178ba90fb65fc00854c7de75f74537007d2f683e75641140000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109402,0x81adf92304551210000000000000000000000000000000000007db132ef7687f7c00000000000000000000000000000000000071e5a3a406e2361008b8ea74713b7a180085ea918c2a8b6540089c3bf9d53f87d500850a029c47ea12b0087b3403a767e1410081bd21c1351c7740085528c1bcdb98f5007f080cae4f48728008148da7fe3dd4840077c9ff458c0c5d20000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,110325,0x87868a59f310f270081deda51daaed2a0085b6183e88ac25a008100927af70d9ef00839ebfc30ece675007da1cd4ae1ddac3008136148774a78ef0079b935ae664226e007d0abf8827f922c006f224907779e1360000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 306158634867326066749082186676629037489157818010445493977667070

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N54
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
