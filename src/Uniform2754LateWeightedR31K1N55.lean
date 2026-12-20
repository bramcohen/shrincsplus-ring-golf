import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N55

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,55,31⟩
def factors := Factors.ofNum 4294 5322 4478

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34e4a9da399cda00d34e4a9da399cda00d34e4a9da399cda00d54e4a9da399cda00d54e4a9da399cda00d54e4a9da399cda00d74e4a9da399cda00d74e4a9da399cda00d74e4a9da399cda00cfa1dd450c8040f00cf4e4a9da399cda00d1a1dd450c8040f00d14e4a9da399cda00d3a1dd450c8040f00d34e4a9da399cda00d5a1dd450c8040f00d54e4a9da399cda00d7a1dd450c8040f00d74e4a9da399cda00d9a1dd450c8040f00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨64,65538,0xd5ccda563aa63b800d5cd98b9af125510000000000000000000d729e8a581d0ef300d72c7cb186c7a850000000000000000000d749a19fdd9300400d75d71755a5943400d90c825c91b768400d504f085f8254f800d9666289157e41f00d55c6bb55a846bd00d9ddc4f25f6b90800d5ce1a6f8c4878300db3d7e1759aca4b00d72e1f891c657c600db9d9746275b50800d76991768672d3600dbb52c27f1eefaf00d1a06c4f27190200000000000000000000d7275b5083b668900d727d7008048e2f0000000000000000000d77d9658c10d9e700d780eff4df00b0b0000000000000000000d7a4d62fcb16e4200d7be941a8e55ff000d57ca0c51afb2c200d54eac341f6863300d5fbfcf4ff845e100d5bec3dcd30776b00d7527514f2c6e5900d7282b44f68f1ea00d7c138c60e41b4e00d783102a3bc6e2600d922a2bbe9d96ba00d7ce55301442b5e00d91f0a08e5a3c7100d1cc0832d0aea98⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨82,65538,0xd72b1ee1fb20dfc000000000000000000000000000000000000d709eeee359b0e7000000000000000000000000000000000000d3f44abc78e39bf00db2a5cb23ac028300d71235cac33c6d600db43f22c322397400d727c11fb984e9600db51c877c18518c00d72c10ad948c6ab00db45f1e37e5d4db00d70e2f5bf50c81000d9f9bf88094ad0a00d524644eb2d967e00d5e36acda36412500cf0921e170b7243000000000000000000000000000000000000d77f5c98bc1dc6c000000000000000000000000000000000000d7546c30ce7c0cf000000000000000000000000000000000000d53d06534ed2ec600d7ac0e002d7c92900d75fb42f81a64b100d7d166a797d278900d77b3f812543f3200d7e60e45c628a4a00d78096c3e65522200d7d6309093f681300d759f267675ad4600d76c33b9810700800d573ea5a7eab48b00d34ad1ada60e87c00cf4818a7e0ebdc2⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨200,69159,0xd7bd442cb90b7e700d75ae5d9a4b917800d79c3f04e6307b600d73b432ad21399300d762dd86f2b300400d70092e93088edf00d70f8991fa6263900d55b2ce2b8ffbc800d5388dc914561ac00d308060bd54118d00cf86ed221a332ba00c9f079b072a8e58⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨326,76500,0xd3d95fe99e3d92f00d3e2742bfeee47400d3e86aadcb0dcb500d1d1e8e1720d7bc00d301804ff2cfb9d00d30f7cc6ddbcf4800cb61eed522d039600cdde2320693122700cf40cc8a6cf585700db0044e01c0995500d5b071c9e5ad8fe00d9a837783ca863b00d55e46300229db900d93fed3bc1d88f200d3ec7aad8a2638d00d7a23d66df695fe00d3185ccfabeb6a700d58981c129c18e400cf72d193b8f98d100cf17b82a70ba5f000c57b62be69ec5d300d3d6c989d7e469f00d3dfddcc38951e300d3e5d44e04b4a2500d1ce936d6871dce00d1ffab2bdc03d4c00d30dd20cd8ef25000cb55a919ae9bbd600cdd80042af16e4700cf3dbb1b8fe866700d775dd29e44081600d5ae5c8f406ece200d736ae78bf246b300d55c8e83482e95000d5d6209fd7b849200d3e9e44dc3cd0fd00d534df301ad85ff00d316b215a71d9b100d324161fe03ea5800cf6fc024dbec6df00cb85314906c156b00c56a6f6782e3f76⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨455,81716,0xd1846e10491774d00d18ba2966ae2a860000000000000000000cf62e0c1ddedde900cf85eda776f56a00000000000000000000c917f10452a71c800cb34bd87381fef500d7f537ecbc65f2c00d39c9b063d5c5f200d78388df82693e400d3373449225648c00d70e7c80215609000d1909eb6452f3e700d5456f469b2492f00cf9d11d3e6d2fbf00d315ae78ddadef100cbbe057a8d7351b00cb0d911f492af9300c1c9d308ef31f0d0000000000000000000d17f99a6173aedf00d186c6839a03e0b0000000000000000000cf5ccdb5d263ddd00cf7fb8656f413df0000000000000000000c902d789a5bfa2a00cb293edca35dcbb00d56f4742b40f76b00d3985f11f0f232f00d51d3e82a01485000d333d6fd2d2ccef00d38f6f9a8010bfd00d18bbd6bb24154c00d1e3034a35727f200cf96c6dc5e4a1e700cf9e33eeee2e9eb00cbb1f2c04fa16f600c78aa4b007cd2e200c1851ea02697ce7⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨469,85304,0xcf20ab224edaa3c000000000000000000000000000000000000cbf96729a5d470d000000000000000000000000000000000000c5da936c853930b00d5a1a2002ec233300d1523555e65171900d534b26a6f5929500cfe641d0dce1e2900d397b8d3a00469f00cf2528d01fcf08300d1c953471cd3cfd00cd124f8237ead8b00cf5d24511e16e3800c7c617ad343296300c743a6decafb36b00bdc69ef17d7d60a000000000000000000000000000000000000cf1a32253fc0f4c000000000000000000000000000000000000cbe99a7e6d8e397000000000000000000000000000000000000c5a8e219c6b4fa000d332efd9f444ced00d14c50e94bef14100d1c7fad69fc670300cfdd0b04a18b6ff00d12e2abfaa9416200cf1ea4904319f9200cf54e97991699fd00cd0a355696577e400cd060ac1fb4556f00c7aa30f0e8f749a00c3de3baef16e60b00bd76af4888bca6d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨468,88338,0xcfca20adb59fcb300cde3414f59b77ed00cf47d30cb8b4aef00cd4c137eb00e73e00cd9cd443ea6a24200cb74e965e348eec00cbb09504b2d884c00c932f2f449e47ce00c9230dbe8ac08d700c3507f34f03cc8d00c1019f5b22562fa00b920e2f3bc2d626⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨322,91453,0xc79c0db4be4aa4100c7a93fd9a21535400c7b1ea84bfd0f1700c3f6eb19a48207900c526dd1a4018abf00c53f9850440c5886cbbf4a426dac3c2000bf351cc731d4a3b00bf9d47048bc823d00cf95a9a83bb8ec100cb3f6197d0a4fc700cf14a1230d1e1b400c9a3794a8c1df9800cd46185d6e2157400c7b7d2151df9ef900cb353505ffe585500c54f49df7d9d6c200c759f7b35f623cc00bfdd06fa75b34d200bf062c928e0c8c100b59970588a80f6200c79d10e5532516600c7aa430a36efa7a00c7b2edb554ab63d00c3f8b9218af7d9b00c527c41e335395100c5407f5437474196cbbfe9dc92e23ae700bf36bb8056bbc8800bf9ee5bdb0af48b00cf091c67d4a698e00cb400948dcd324d00cd6be25295605d100c9a45945098f96100cbaf47312399c3200c7b8d545b2d461f00c99d71eb377ab9800c55030e370d855400c5db14f6405369000bfdea5b39a9a71e00bd636ba643211f600b59daa7630771f2⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨387,93914,0xc3dcc185f0d7fed00c3eb5198b4334b00000000000000000000c12ddbe37acd79a00c15ef8fccd8a3730000000000000000000b9aa54c2ebe562200bb9f1eaa62de9d200cbeea43531625de00c7813572d2043a000cb48869b04433ad00c5ec3b54366333c00c97952ba0f3cc7100c3f57615377376000c763b35f09eb16600c17fbaa5d9a392b00c3b415850eaa98f00bd27756658d4dd900bb6ecda5ac54e4b00b311e57c54661050000000000000000000c3e7c53bfb7dcf100c3f65b4d24dfe120000000000000000000c1375730174884800c16886ceb13a63b0000000000000000000b9c872be4b33cbc00bbb254f9161b8d900cf1c559433ab33500c788e0a132e30ae00cd79b14017568a700c5f62abb60a53e300cbb1caeb87a48fc00c50041ef841ebf200c998ef27331715200c189543862792a200c5f558fd886c81000bd3137a49d64d4800bda5b2cc87af59200b31267a6008b0c3⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨817,94936,0xc11981e0595298c000000000000000000000000000000000000bd85e5d87581720000000000000000000000000000000000000b7601714734ec1600c9208df7d70a8f700c3bf672f578d9d100c77bde39243ebac00c31b9573013ace700c5b2412603533a700c12027ca1d130eb00c39c02293261e5000bdb883f68371e4400c103aed2dd3c47900b9361127c7f2cc500b7ad05ac625af8100af15b3db09ff4e9000000000000000000000000000000000000c126efd40697d8d000000000000000000000000000000000000bd9f289975feccd000000000000000000000000000000000000b79759e341774fd00cb4bbd36fe6954000c3d122ef77239df00c9b4b7eb117b5e100c3275d202409f8500c7f33e8603b29f100c12dad24d89bbee00c5d9ab3bfcbc2ba00bdd24f7f9ae785e00c32a8beccbf85d000b95575c45e50f2800b9ed3a95bed335300af67b9f501d521b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨930,95250,0xc77e1d94506236500c111ca4ca61ca8b00c5f55ab227bfc3a00bf5b6f1f1a27f0300c51d1e042bd086e00bd61fea76c73aa300c30ad7d99a3029d00bb0a27df40e26a100bf41a5532d4e9be00b555763e096c71500b5fcd0b0720b97300ab684e0cbc11a15⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨520,101059,0xb9b7ad3cb3c87bf00b9c61be7505125e00b9cf96746ef4ae700b70489d7e386b5100b72de6afa2a29a400b745781070a3f306caf4c81c1e1a59ea00b155a07065f61d400b1c47032c52328100c331ee10c386bba00bd9e95b9fc4883b00c17a16b8623f3ba00bbed1fd594648e100bf9492acb923e9b00b9d60ba5dee0d8100bd63393e006181e00b7546ca1302c29500b98f1a083aaddde00b30420c0650f82400b17715d1abba32f00a90216f2d0deb1e⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨304,101958,0xb707aa0966c6a0500b70f803669ed6c60000000000000000000b34b67617ec94f700b37be221ffed5cc0000000000000000000abf2d8b0d72044800adcc6846b08d31600bf6ec701dbd92ec00b9e907bd2c6112900bdc23363f44674900b9215ec97cb7e1f00bbe2069c9b6a5be00b714f5f1d61ef6d00b9b06c1761d4b6700b39c299df5d47ba00b707ee65331866c00af44eaa3ce213b000add49ffcbe8771700a532ce1d94a49f9⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨359,102003,0xb3467b5ff8820ed000000000000000000000000000000000000afbb7e0f34fe25d000000000000000000000000000000000000a99444704d8f72400bbb857048599a8400b7235bc6bcfdc6100bb0ea035da514b100b559d8d10b1800e00b9237f6a564c02c00b34dbfbcc912fd300b708274a30cfe3e00afef2866639c0d600b344f72074add7000ab58aaca249151000ab1113bf887f8f400a146aa5e22dd162⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨447,102200,0xb90c7deeafe43e000b35ff7540373b1100b7491323ed9d3cf00b1a055e3b49638700b56021b9a5e821f00af8d8435d7a7edf00b33891b407588a900ad184e8eea1097a00af699ea3dbc0d4b00a7426009c5be65c00a723ec67b6092d8009d31dc69dd85668⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨314,103381,0xabad2475cb86b9300abbb357e8f5eeef00abc4728cf85d7c400a7ea1fda0e4cfcd00a91cb3082f2062200a93348b6ee973276ca112a78f8fcd0b700a32f2025b06c54600a392eb492c4b11f00b548693cb37447b00afa7e412a6cc41c00b38cad6fb5476a400adecd369a0b62cb00b19eae14a1d1ca200abcabdd9013a35200af6252e3eda550900a9419d9023628b000ab7d2884195ae8e00a3cffe58e74c8db00a347283b726b1290099aa5aa7d4eae2b⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨277,104380,0xa7fdddd2b4a6e8b00a906940bd11b28f0000000000000000000a5345bead0f79fb00a562725e6c31fdf00000000000000000009dbd43f87bffea2009f9b94ab5f19ae300b186bd9ae08a51b00abf28b9bb40280600afd43945408504500ab1fd47afb350b600ade86926323975700a90be79531a217e00aba914ada2687c600a581251ec37a00200a7f2efe0a716ff500a122a89dd8d997d009fad7ccdb82f42700970be25734c7e29⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨327,104534,0xa538e0ef9377696000000000000000000000000000000000000a19b02b6f22eb330000000000000000000000000000000000009b6dcf6d952950500add1897368f7d6d00a926d4fc055ef9f00ad17078424478db00a7551904bc4b56000ab249210eb704c300a53fee9a5f3c03b00a90178b689bc3d800a1cbc9546f1470700a532af3dc08212d009d367b68df5ed63009d012255e6bc445009326bc53becc5c6⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨415,104710,0xab193a4f76d2d5400a5612e1c8a3e07200a95056feaa46df400a3977f4a2e7a03900a75ed72e05daeb100a17af3ec58ea34300a52f648afe78d23009f041a054e0400500a156611ce1dde900099269e88ce209f1009915904e27e23d1008f1b0ff25022fb8⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨286,105780,0x9d990e77966cd0b009da677563016e62009daf45f27b298630099cab432f884f60009b0a21c6d46a83d009b1f16b377f949d6c9303184bc9398a800951948ea5b188560095747c7ebbb630100a755a3b914ef90100a1a70507f7332b900a5935650caf85a4009fe0a54b813744100a39c155c8f08d51009db545ff8c9be7500a15874b1d88759d009b2c6316f51a647009d6c46bf5c034c50095ac4d6877de5f600953dd1685e0b883008b91a38149bb2a8⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨252,106609,0x99e8115f16c732a0099f6a4945c29abe0000000000000000000972312f57f5326800974dff0f8c65f1600000000000000000008fa99a359d67aef009182f48f155184500a3953d86fe68a94009df0b549253aae400a1db9baf9f49d50009d18e76c69ac3c7009fe635a5ad3a102009b00660f1ef06f9009d9f6451ab28a7600976a94c98c1b99e0099e0b5b27760ddc00930f70b50698e810091a5eccc21eb2510087ff59018ccf257⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨299,106587,0x972d693ee7ee39c0000000000000000000000000000000000009387401808108500000000000000000000000000000000000008d60b050b49d693009fe328ca0c4e26f009b265612c3a8642009f1c23d8c1a872300994e33a79303c87009d249bcbfe20e8f0097342697e58e0ac0099fabdd3a0cdf700093b4dfceafa0b1500972a4dc0b93be28008f26a61abb7651c008dff85fd31fd05100851da11f2c7539f⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106619,0x9d24ceae9b0dcd60097622621bf11401009b5817202064edc009591a47082c3a4d0099611e3be1db6cb00936fe6c8bbf2b9d00972d19d1cf79a36008ff3d2cbc6b026a0093510c189e969e5008b1da6898101b2a008b174f7e3868d86008101e1946f48b5a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,107266,0x8f94ea86b09e6f4008fa1612d94e12cf008fa9b2757001d30008bccf9c32b2d4fc008d0892a585b3b65008d1bd780870eee900850240972863df0008725b4dce1726950087782a03c37848a009960a0626a24b550093a974b3a95454400979acb36651f4420091dd2fad901b1fa00959f519ef945353008faf3488fc675d0009358ab73bc44f3c008d27f38fd8e3eb1008f6e86a6413e7cd0087ac7665b35b80a008726700ebd19511007d7963247ca980e⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107511,0x8bd5c53192676e3008be3a6c7c51208400000000000000000008916a82ca876c9700893f762a60eae86000000000000000000081358fb4015acbd0083611e0e3d848530095934360f58243a008fe54c1584b127e0093d4be1d58bae9e008f0fe3ce5e1186b0091db60695d5c3d3008bed2d2ecb37c35008f931d273201e1300895a3238869d113008bcde39a9dee03f0083f622eb1aaa8e90081ffafc2a4009f8007541382cf9b8362⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107282,0x890d505b3244619000000000000000000000000000000000000854f0df24124c070000000000000000000000000000000000007d50ff820bbe81a0091c06690119ef52008d0db9f631f2f93009105476f54b9794008b2f491ca5d7e7c008f09fae7b320cbb00891395312e55aba008bc422a5692610700857a2be1873692a0087f9cddf0d0e32e007fab083a8014cfb0079e2203a0c92ef0006d92abc6d2cddfe⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107563,0x8df15b057848e6a00892ad37fbbb2b4b008d201fc2421aac000874d45abd3f0771008b20ad1fa0b4d54008527040e4979b030087d5889c6249f5b00816da84c3444bfa0083c931f5a24182100798b39244ba2615007184f1a607e45d700000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109435,0x8102fe58aa7b350008110a23e32060150081185b5dbae419c007ba321b57bccc74007d0fdbaa9ff9bf7007d2e8694c0c242c006fe85ab35b44ceb00752a978b9efb961007598c3b3286b006008b0b0e6c4768f5900853e957326cc7d700892dfbd8e6d173f0083588f679219cfe0087204629a92d66d00811d9e89aaabb2e0083aa52da0c7d196007d41e6692185b34007f408c03dff58ab0075d9e5d0a8ec0fb0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,112095,0x7be5ad7fe7bc79a007bfd8d4bcfeae660000000000000000000777cdeb6dfc51680077f394e0bd02baa00000000000000000006b6fd962b3366b1007133e61236fe9d700870b5152003b23c00813ba4f12ec42490085265a91a902b55007f4b5a06fcfb0b200830fbb2ec11ee5e007d06b17c3e13a76007f8857a419bef4300791e5deaf473644007b41900d94e623e0071e8ab240b76aa70000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114000,0x77c99505526b51f000000000000000000000000000000000000738a69dd5d4e375000000000000000000000000000000000000677b508746497be0081fb5bc88aaa5a0007d295e46628d2f4008112a2e16d4f2b0007b32a0fe9fefbee007df2101b75b5c760077dbb4aee604733007b64501986fc4080073f48662b7f377a0077304dc9d68f400006d7015f9fc631920000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115286,0x7dd1d8e12299b2600790fb537e19c0f3007bf218bf76c1d6100771441fd221b0120079bb721dd2402650073a10bead0ec7370077328ad102c02dc006f8622198983bac0071e046f47afe9f40063c5763c04d01f80000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 48754588097331073463383036680267057811320785672989191977794338

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N55
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
