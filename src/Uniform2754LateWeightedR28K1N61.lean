import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N61

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,61,28⟩
def factors := Factors.ofNum 4277 5216 4447

private def p28 : Recipe := ⟨0,65537,0xcf998aa5fe974a300cf47a21e6545d4f00d1998aa5fe974a300d147a21e6545d4f00d3998aa5fe974a300d347a21e6545d4f00d5998aa5fe974a300d547a21e6545d4f00d7998aa5fe974a300d747a21e6545d4f00d9998aa5fe974a300d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨43,65538,0xd715469059063b400d716000ff04152200d71679e46e09fe900d753c86ba7ee8f000d75992f5f2a795000d75cdfb1215e04f00d72c42b2b30d68a00d75afa0f306b21600d7745504242ce8200d951613b85e6ac900d546ff3dbf3e3e800d9bc5606a26af2c00d5ae3e5ea52dd7e00db222288072241700d716cce4f0aaf3b00db753a79c25428500d75ef7ba605651b00dbcb9e24ddc422300d783d989295d57a00dbb619e29639c9c00d18c65a6bec7dc400d712417fda3c85300d712faff71779c100d71374d3ef4048800d74fd38465613cb00d7559e0eb01a42b00d758eac9ded0b2b00d7272db80875e0e00d755e51485d399a00d76f4009799560600d5d5014af46e46c00d54397d637db32c00d734e93e2e4cbc200d5a9b0f4c33067400d7936bf662c792a00d713c7d471e13da00d9034a65e2bb9e100d75b02d31dc8ff600d93d3c755e2550d00d77ec48e7ec5cff00d91a02ff014cb9500d159e3c2be99b1c⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨68,65538,0xd74f7b0df71d79600d751271cd1e8c940000000000000000000d71bf760b8e2ba500d723be03d2559a40000000000000000000d38a6f2c79d40a500d5096938e8b363200db5f61508dd627200d741671d983072b00db773e20e70de1600d754ad0018e703f00db7fbe8b916cbaa00d7524b85b539fa000db6a09082e66d5300d728bac8fc8c1d200db119eb4434fcdb00d5386b462d403bb00d5f7cf983f798fc00cf39d02ddf5ef1c0000000000000000000d746817f3bd989900d7482915f4ed6520000000000000000000d711eb419f8aba700d7199d979b1faf70000000000000000000d35e62a61d27e6900d3e5353230ad96a00d7ee9050d68b9d000d73a3b95c64e64800d9087ba65516c8b00d74c9debeb2c0ea00d90ef178e1cfb1200d7494a735afde7700d900487c3c3bc6900d71e8d7addf1b8500d782e516a904ace00d5212206d838e7700d354f5d5ec438b000cd47c982ef0c081⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨52,70019,0xd5c03ba9d9d4966000000000000000000000000000000000000d5260df5885108f000000000000000000000000000000000000d16b45c01e77d5900db63a5f823f493800d73663d5b3bec9f00db45699b331d34900d71790ed8e819bd00db14dfccd84208c00d5c335390824cc900d9a310286739ec500d53011ac808bc3500d7e35c0605c206400d1dd6427e7a071d00d36cec06ba2f74d00cb1ffa347fff63f000000000000000000000000000000000000d5a42cb976a8ba2000000000000000000000000000000000000d50a71f878839d1000000000000000000000000000000000000d110b8ee4fadca800d7f951407edbbd400d728f2add36945800d7cfc6457194bec00d709af3dc0248dd00d78bb6bf19ee53300d5a7134c17260a500d72c9fc143c488200d5142cf8b5d4ec400d55acccfd07df5600d17dce68e269b2100cff1d228d227c9e00c946bba6275e38d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨182,77450,0xd7443526cdf536100d56051ea1c0fd3d00d70d72c1f94cebe00d5192dc1aeda00900d59986dbce7ec5a00d38257a4a246c7d00d510bdac491f43900d1a44daee8badd900d309ac66650996400cdab3bcde99355d00cd04f15f2d743dc00c54c7647ee5ee20⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨368,82999,0xd118f761ee22b4200d11fcd499d8f99300d1244a933b7cf9f00cdc63ee14d84a0300cf00d6ee3a84da600cf11c5932cae2e600c731ecd55f86ffa00c98ca26b30a917100cb08719e1bc8deb00d78ba2905d074c000d343ba21363d83e00d72be99846d2c9100d1dd4634946c39e00d595a083aea518a00d1275993b96931c00d3ce14de00ce76f00cf1c842f4bf361c00d1635529cb97f3e00cb30e9f1c1142ba00c9b0de0f6cde47b00c156f1ea9661a7700d1172bc81de2cac00d11e01afcd4fafc00d1227ef96b3d10900cdc249a7782e66b00cdfdb8a29fb37b300cf0fcaf6420311b00c726a3a3cfd9b9b00c986fdd268d274100cb059f51b7dd8d400d51c7249ae8de4000d341ef9b1e3fd5800d3b167af61e28dd00d1da97e0c6b6dcb00d32646a348109b100d1258df9e92948500d151a4727707a4e00cf1a8992614845100cf069d88f91597500cb2e17a55d28da200c72deba69e90f5e00c14ac700483e554⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨425,86812,0xcd8f9863f48e8bd00cd98b34667c47ce0000000000000000000cb412e730f1662700cb67369ad5763a60000000000000000000c502e6f1e2615b100c70b818e8b83b8800d538a6d94588b2300cff6cb156a330d200d3c5229e3ab6dd200cf61b34fc74e7a100d3241bb8ad624ca00cd9f0498ecf110e00d140474c51ee2c600cb806f9fa58d12f00cdea6c1a6fca53300c77b7fef9860eda00c5f8db668e80fb000bda764127b340630000000000000000000cd89ca9bde3c59a00cd92dadd7d6adda0000000000000000000cb3a91db2e71df000cb60716569bb7240000000000000000000c3dce159c36ef6000c70067f11de263b00d1c2faf8b50f5df00cff0e04f6c2b17a00d14881ad8f8ce7b00cf5d4e10706f39100cfa90b4ecf8421800cd9924f253fc36d00cdd4cb811e0d58800cb7990a4515624300cb6986ad2a541dc00c76fde29471621c00c370242a6dd5f4100bd676cd10a935aa⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨475,88987,0xcb135b070cc1a63000000000000000000000000000000000000c7c2eaa2ef1276c000000000000000000000000000000000000c1c0526c70e17ff00d1c2f07f0f91a6e00cd672148da20d5a00d13efc64e09412f00cbeccb53e9126a600cf904fa81c9a12900cb184fd31991d9f00cda9a34478ccd1b00c7ee8f9f5e2308a00cb35b0d3b1036b700c39453f2d13645000c334e00afcee56b00b9bfd126877df8f000000000000000000000000000000000000cb0c3dc057b3c89000000000000000000000000000000000000c7b286d2121bc86000000000000000000000000000000000000c18efd3661a555500cf45c6d46fb10cd00cd5ffa3156118ae00cdcf54d648908e700cbe21a81004d3c000cd23bd876ad898600cb1124bbb7a23ac00cb3809efe912cd000c7ddb88a005006200c7c97b59b342a1d00c378c097e4d7de400bfba248c38fd03700b96ac8eb49bed81⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨445,90668,0xcbbd02ec7e9138400c9d7546e08d365000cb36573cdc4332e00c93b1e48f6ee5be00c97bf8a5a9ac01900c756dbb3dd3cbb600c7845ce7ae71cae00c512e3f701cdaa500c50373b6562a49000bf408386cfd86f600bbfc1e1ccd5bc9e00b52eb91350e915f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨299,92699,0xc3791a165c4ceeb00c3853bfb5d83cd600c38d33d837b451f00bfd2d11667838ac00c1104793b0b819800c1266d8a337fec178b900544f440cb7b00bb2dd4e5b23cd8100bb910c8740aec8a00cb7e6695251bb3c00c72b687bd88da9c00cb0172b3c74480500c58433b80ec85d200c92bede2e6646c400c392a196e2d26b400c71b25a0e2b20b000c1347b7eb8f79bc00c344d80baf8ccad00bbcdc5505e8994a00bb1284f1047b8bf00b1be664560f08b900c3808691cdeeefb00c38ca876cf25ce500c394a053a95652f00bfe001322a33b0c00c116dfa192102c800c12d059814d7ff178b92641f550de0a600bb3a416d61adfdd00bb9d790ef01fee700cd8ec90a590abb700c730593bf4c78da00cd0c7a95eb3637a00c58ab36dda17ee700cb38c7bc373389d00c39a0e1254746c200c92747659f689bf00c13b138c9a4faec00c552c32d6fba5b100bbda31d80dfaba600bd1e48133824b7100b1e19e8805034e8⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,94315,0xbfbba03c4c59a0f00bfc8f98920e6b8b0000000000000000000bd20bf1ed0a905800bd4d6398efc61880000000000000000000b5ab41fa6b721f800b7a04ff6e83a4f800c7cc0488839631900c3659f9a2e8893a00c730a94cc01a74400c1c80ce4377571d00c55e1904d72040d00bfd245bc21cafc100c34cdce271d8a4a00bd6b2463eedd29200bfa38b7bac12d2300b92493d3e27b32200b7761ecfc35568a00af1d96d2b9999880000000000000000000bfceae66826189c00bfdc33a628831760000000000000000000bd3279659ec4fef00bd5fa534c371a390000000000000000000b703ef343489f8200b7cc865d775dadb00c9dfba5a3cf988f00c372136759cb6d300c93db70dc1f596500c1d8bab1fa0be9300c76d19274437eab00bfe59dca44e683700c55b1ff945a965000bd7dbbe03f9511700c1b5855da09a40b00b93bdacea47334a00b9862671ba3bf9600af66fbf54672288⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨710,94764,0xbd0c1c4a5b29589000000000000000000000000000000000000b97e28697b5682d000000000000000000000000000000000000b36c1c5874bba4f00c50e3857237754f00bfa34e8137fbf4300c364eb6fb0fedde00bf0af81a8442ec400c19b0446e2b843d00bd1241aaa130e5300bf8b6feb0656ec100b9ace5fae1698c600bd00134f7a86a9f00b53c884970172cd00b3cbbdd07057e1900ab389e9bd42384f000000000000000000000000000000000000bd1f6386cc47cbd000000000000000000000000000000000000b9a3dca0f6d86b1000000000000000000000000000000000000b3cb833b717866e00c719cc511f4459d00bfbb4c9adde724600c5743666221c49400bf1b5de434e442f00c3aca09dcc3f19300bd25b80f249c38a00c19c615ea04475800b9d3e23c416bf2800bf0b0c234a4e9f000b56f6ac50ea345800b5df709a76a825800aba8419fe1a6bb2⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨807,94766,0xc34aa04ff7a5d0100bd0b19c1bfef04700c1b4a2f898a021e00bb567a955a7192e00bff5e393ddc6e8b00b9638c22405ef6d00bddd92ff40cffc100b714bbb2ff0fa9500bb2852184ef969300b180e267a283ed700b304bdb8801d81600a7bd8e5f81f2c01⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨471,99945,0xb5c6fc0bcec093a00b5d54f04912180e00b5deb76146447bd00b3199773677246d00b344421bd29796500b35c91b0ac55c8678ab82fe4dbd5a8d600ad8851890f030d000af025d1102a6de700bf2e453cf68529300b99bc124891e4aa00bd7a6f525dd61af00b7f1057e6881f7e00bb9c9331f1743bb00b5e5202e544c5a300b97422c5402015c00b36bfef3a5cb5ae00b5b68bfc08cdb5700af286edeac3eeda00adc1819dbb1254a00a54608dde521aa4⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨314,100776,0xb31b0d5977b450800b3230b8dc493bf80000000000000000000af732fba85ce64000afa6393f6d952550000000000000000000a92b10f890ef81e00ab0fa82b55e872d00bb778a007377ee900b5f808bb47512b500b9d32bbc331730500b52ec33702151bd00b7fd97f2f45561600b3289c533b2330e00b5d4d67470d07e300afc82c75266ddf100b329af0987f311d00ab7ad17eaefae2f00ab236bcbc3fa80600a192077c2fc74ab⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨368,100846,0xaf6a94247dd1ec4000000000000000000000000000000000000abfee2041ace9d3000000000000000000000000000000000000a5f52c98dea181100b7d42ee9dec984a00b337ba67e514bef00b7237b8ec7ee2b700b17760f565d110300b53f80f37f29a9e00af72369a399d58b00b32838829d0f50300ad1b344751cc43500af791b2a9f6101800a7a090991e8ff4500a7618bf58932132009dbd2bb4b340f1b⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨445,101117,0xb5282dedc8f84f500af867fffadc1a9f00b36f6aa263ca0de00add42360b07fb2000b18fa59cf4c35ce00abc846d160fe06a00af6aa2e281adc5c00a94c59361ecba0600abb2bf6ec114b1500a39a052186372f700a38e7920e24cb7b0099b980550397325⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨299,102329,0xa7ffc89c772581f00a907f6f8d56fe8400a90d444ca50d06700a52fea77102b1a400a55ee97a245f86800a579b095690c8a3789d7fba39fa4c948009f90c965cbb996a00a107db0c7104b0500b1777536e51214900abe75ff48b04a8700afcae563e655c6100ab1f1852e377c0d00ade7bd36f819d7300a910e1099669e1000abaaa2ef1550df800a58aae96a2774ec00a7df076b0b95f8e00a12eb1f32b1b4dd009fd63fc367eaada00974648633231d2b⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨277,103302,0xa53b0e5f2bec1f200a5440da815715da0000000000000000000a18d58a320f1aca00a1c50faff4a7a9100000000000000000009b3d726db4e3a92009d1a6ef0946b0f100adce7245b5ca80b00a928d2d2d67d4b400ad186d32bcf40e600a75b63d754e756c00ab297ee5577ee1500a54a517af5a1ebc00a909139c3939f5300a1ea236d4e863d300a543b4ede41b039009d87cff56f9b624009d3ec2df7c01d980093a5e0a7331cc4d⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨340,103426,0xa19079b6ee7cf6d0000000000000000000000000000000000009f1196180efe80b000000000000000000000000000000000000990d26a32a7335200ab1d72dde5659d700a56bced3ac0334500a95a6ac92b828e200a3aabba932d73b900a7718085f466f9400a1990360c2e6e5900a54ce33353f0a3a009f2fb19821a28d000a19bf34b86aab780099b6a6932314f9f009987b9d8025f4c3008fdddd7350ada7f⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103588,0xa765bb2b106a76c00a1c3eb5e337c22800a5b130010373f5a00a1085df7bbcb13400a3cbcd0310fd696009df6c149328586800a1977fadb2bac70009b661be322da993009ddfc122b83dac50095bb6e65fb16c0c0095bfae67e4f4a13008bc070d38473477⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104278,0x9b1d65a096decaa009b25e9b775fda3d009b2b9899427f2a9009755f6e7f5058b0009786ce6b8222cc40097a26aea2be7ef6008fa62f45fbd481c0091d2945e7bbd4340093294aa4120bad500a3bbf97838182d2009f17af326a7983b00a30a5af2fd94efc009d437d57cb8d71800a1167920a390913009b2f5c112e8b934009de0bc945fc7ec10097b3c51eba8e154009b0e01078209fde009351e2683424bea0091e82f7b098882100894cb9df63f9f17⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104537,0x9753a6d48efba3200975d54ded3274ae000000000000000000093a7ee4004c133f0093e34af4c3104ac00000000000000000008d03bdb8be4d813008f1d55a1c31657c00a104bc0d65a19a0009b47a1ce5baec27009f3810485681c8b00997a7578a003394009d471bded5024c7009763f80e913f5f0009b20247bca2398b00950514c0e794a9a00975ad07e6826251008f91f6a11e771ce008db4d0e031361a300813aff1e6de7dbc⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104352,0x938d39c0d3e4fe10000000000000000000000000000000000009102a72ead49316000000000000000000000000000000000000891e148311948cf009d28a3407e63d6d009774961626e3c02009b63c8173b666ac0095af9fb2f5ba2b0009975f63b95739ff00939625b4d82b79e00974977899fdb70500912275dfed1a8ab009380fca376493fc008b5b3c7349e0b930085c414d1237af600079a6d7cb7ff8004⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104709,0x994ffd953c1e3560093a56206d89fc4300979035efa82d46a0091e3925d4f7179f00959d50393f23a59008fba60cae30e12d00935b941777255d5008d1d5a3085a0565008f60706f408c17700855026f63e4509a007d887a78586d41f00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106640,0x8b8abc88469adc2008b9f30a72e254af008baac55c90dfc2900874d162194eff5f0087ae4f53cda210e0087de2cbecb882eb007b9f5d1a90efe0f007ffbed69ab4ce8500815bab6659c5bd900956f4fa129f5b7c008fc923e7c0af4ce0093aa87eb92a298a008dfc2494f32efcb0091a32cc81ed7854008bb2a9742ed784d008f404177b55ce080087fc69dd4b9b25a0089f873bb9d135df008193115c8d10a760000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109318,0x8777011bc84ff76008789120950aefe400000000000000000008333ee5f58b45ea00839112d0f5e130600000000000000000007738de9a10f9e97007d05e12253ba0c4009175348ebdf7b33008bcb99d95e04497008fa5abc3a0137fa0089ef7578a3b10ec008d906aade1f8d0b0087950e4f9ef0067008b2a7ff7dd12fe00083ca7a2e8c230030085ff7ebe0422096007d9fa1856be864c0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111212,0x8365b6d17e981430000000000000000000000000000000000007f4262746804def00000000000000000000000000000000000073429f0d1839cf0008d66efb99b728b10087b6c59448ab01d008b8e9d739a745330085d080a6d8de637008973bcfc22bff830083738fcfff556f400871285241350fd0007f961f0af2435490081e7ede422b92fe0079391222ff77aa80000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112482,0x894dd05209688760083960dd8a4e6eee00876e10e084d05440081a7c701194116500854f0e0643d85df007f49b8c2d3f766e0081dda804dd8a4e2007b4098e9d9819af007d82f4d1bd2e212006f81afb4a040fd30000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 3080196262784924388788667528966496026498262660512227133978329032

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N61
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
