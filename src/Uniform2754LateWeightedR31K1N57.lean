import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N57

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,57,31⟩
def factors := Factors.ofNum 4288 5284 4467

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34be791d5b5a9900d34be791d5b5a9900d34be791d5b5a9900d54be791d5b5a9900d54be791d5b5a9900d54be791d5b5a9900d74be791d5b5a9900d74be791d5b5a9900d74be791d5b5a9900cf9ee1764b2314000cf4be791d5b5a9900d19ee1764b2314000d14be791d5b5a9900d39ee1764b2314000d34be791d5b5a9900d59ee1764b2314000d54be791d5b5a9900d79ee1764b2314000d74be791d5b5a9900d99ee1764b2314000d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨60,65538,0xd5ce0efd863888100d5cecd60faa4a1a0000000000000000000d72ac0a6cf5bf1e00d72d54b2d452ab00000000000000000000d74aeb6b818c99c00d75ebb40fe52dcd00d90d31cdd79d1ea00d5059a78974efda00d9674d6b6f6f0a600d55d4f74c53a19300d9df030f2ae74de00d5cf4f16d7dac4c00db3e5c5560c72e100d72ef78a69f07f200db9ee923150e08900d76adb422a6c6cf00dbb798089992bd000d1b37c73ac5c6dd0000000000000000000d725df073a2359900d72659d5209b9390000000000000000000d77bbed7d04026e00d77f125451a76f30000000000000000000d7a3382e13509af00d7bcc70b3b875ee00d57adff93cebc1a00d54cf744586077000d5f9a6f94f4ea3900d5bc7dc98916d7f00d750ea436497b0500d726ad7f8eeb1f000d7bf3c69ca565fc00d7812ea6ee6a4a200d9217d39bd743ea00d7cc6b54beab59200d91eb18abb6097d00d1de69ed70c03f1⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨78,65538,0xd72d37cac5e8bfe000000000000000000000000000000000000d70c55a7e1105bd000000000000000000000000000000000000d3fec62fe4faa5e00db2c12f20403e8500d713ccc36e8c77000db45ea357d40f1c00d7299583bf26c6200db540e26ea259d400d72e2a31fb51cef00db4896e699a91ca00d71098d4ea8cadb00d9fff86dc4e298d00d529c11e17e38ee00d5fd5a4747bdea400cf1cb82214c7043000000000000000000000000000000000000d77f1b0225e1c2f000000000000000000000000000000000000d754deb25a23fee000000000000000000000000000000000000d54127c34cf259f00d7ab6e4fd7584fc00d75f0beaa2ba90800d7d0e01f24af3a100d77aafba0d736b700d7e5d01de9871db00d78053b7ca888a900d7d6964a5afe1fb00d75a5e5b33a09f800d76e00ea19e854500d577cf8ebab17cb00d35a2823db6ea7100cf5da84ac4fcdfb⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨194,69101,0xd7be8911187e34300d75beb33ebd5d5d00d79de4c06d6bf0f00d73c9d05969f73300d764f795a42ecf600d7024fa524155ea00d7121c9fe74db1900d55f584b437933600d53e27afe55cc2300d30faf5d875f9d600cfa23e6ba42cae400cb0fc335cc538ea⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨330,76373,0xd3e184d114175fd00d3eaa8d03a5900f00d3f0a9a801e005f00d1de4334bdc9e5200d307f8f1aed3b8100d3162068ec1cf0c00cb7a0079506c0ba00cdf2e93771bc92f00cf4d8eb9d6e6dcb00db02c316962b4e000d5b4ead0e0405ae00d9ad3ae93639c1800d562ba9ed76e68500d944bb7b639ae1c00d3f4c0b2719254700d7aab36655cd68f00d31f1bbb36c456f00d595878006f5a9c00cf8107564d927fb00cf301debef92f2c00c59b3cc3e06908300d3dec2ced3356c600d3e7e6cdf9770d700d3ede7a5c0fe12800d1dab0e18acea3000d3062fc8155616f00d314573f529f4fc00cb6cb42a2168c8300cdec430fda3af1200cf4a3ba60b260bc00d776c3201d9826d00d5b2b4ea158faa700d7380eb83752d3000d560e7458775e2800d5d9acf16eb420300d3f1feb030b060e00d538c30c4eb6db000d31d52919d46b5e00d32aa82694845c600cf7db44281d1aec00cba38b4c57404f500c58807969087736⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨465,81541,0xd18f170d3e2418600d19666af230d8bd0000000000000000000cf6fd3f52f35b3800cf9391f5f32ebe70000000000000000000c92c7ef5811c19500cb44fa3a816a90900d7fe94879f88ec600d3a4a8bcb1aa76e00d78bc7aeef4123100d33e2edb275f7df00d7153d6c6eff67100d19b7568bd2267e00d54f46ee81dd79700cfab29490cfaef700d3207d7f917623700cbd2e4747c5447000cb23b68188b2c4000c1f339a8e5289200000000000000000000d189e32e618e78500d1912aa67ef2d3a0000000000000000000cf693d1dabad38700cf8cd677cbdd28e0000000000000000000c91546e57d4151a00cb38580d0cc082400d573691f1a7f5bd00d3a020dece8a8dc00d5212cdadeee5f600d33a92ef418e27200d39662f443e47bc00d19633d0585748700d1ede849fefd22a00cfa4568902a679700cfab07dda0eb98300cbc5a1d77d3729800c7a21645a1cda6200c1a5b6a9a85e656⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨472,85119,0xcf2b382e9bbf84d000000000000000000000000000000000000cd07fda18f064ee000000000000000000000000000000000000c5ffef6e2bafce400d5ad56cc97a79bd00d15bfe0d362102400d53e290ba2ef3ed00cff5bd31507363000d3a5b12505319ec00cf2fd0be264c66a00d1db449eb443abe00cd1e2d766a3e00e00cf6dc42331c279600c7e16f160f7230800c760b8436c531c600bdf5289541e29aa000000000000000000000000000000000000cf242c5a42a281a000000000000000000000000000000000000cbfea9461631174000000000000000000000000000000000000c5c8c333d182ac700d3393ced17dd46a00d155a0603ea647400d1d2827232cdcd400cfebc131734acb100d1363793165d95500cf28b8ccd8bb29600cf5fa76c3092f1900cd154c676c9878e00cd106d8011898b900c7c280f1b28c36100c5004c5072378aa00bd9a0d62bad022e⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨459,88159,0xcfd79e2512c847f00cdf4d966a8b310500cf524d0a68c571f00cd590fa975497c000cdab80d7627656600cb851bbc87adb7a00cbc23c745b0bafc00c9429a8c0bca71800c931e6c48fd3b8e00c36b3b0cc3ac7c600c11a0bfd11d1d9a00b9430ec86c43f96⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨315,91265,0xc7b211eea91ced000c7bfd6cc87673bf00c7c8e1d49f153c900c50bee111ced28c00c5398c515d7429500c5538a6d091066f70bd1442e40c4027d00bf5046f9556d77100bfc0b7c61113a6000cfa77ca0adef6fa00cb4db2a48c2c14a00cf217d8f82033d400c9b7806732f530b00cd5682899d4d68500c7cf0b0bcc2f8d900cb46af787d5cd0600c56408e261e320700c7728ff98bae8c400c102c427c5179ec00bf23f446add560100b5ced16e662350c00c7b323613a3caee00c7c0e83f1886fde00c7c9f3473034fe800c50ce3560a3413200c53a81964abb13b00c5547fb1f65751670bd19a615067fa8f00bf5208a163208ba00bfc2796e1ec6ba900cf139a16888a58a00cb4e62a1430d79900cd7b308c26c63a500c9b86bedaab196200cbc30ad1d66ebc200c7d01c7e5d4f4f700c9b2dd564c259a300c564fe274f2a0ad00c5fa2728402ff7b00c103a4fbcbf129000bd89ed559e20f2800b5d38a92b04d517⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨380,93697,0xc3fb3d2028a92a700c50543c12f019dc0000000000000000000c14559b1114da4900c17942dc7beb0290000000000000000000b9db70a1d6d470b00bbc77d9b576576500cd046394086a82700c795f540eea20e600cb5ada760fecc2500c70435e45bcf42500c99012d7fbf06da00c50a96b141e46f500c77ba2c2c3f365100c19bdfaede2837a00c3d73e818ade58a00bd42df7ed897d0100bb9d363d860fd5b00b33968366a48aef0000000000000000000c5039b18c1f042d00c50b4373438ccce0000000000000000000c14fb7c5876cb5e00c183b49ac38abf80000000000000000000b9fb6736e957ad600bbdcc663b886dfa00cf2a2684e022f4900c79e3fb24b0fd4500cd8d27646efbf8200c70997824fee6c300cbca17938e59aba00c510988ac7222a200c9b2b0bd429e11100c1a65de76d9f80300c70dcab90a10eba00bd4dae44dce18b600bdd922bb3220e1900b338e74f123d508⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨817,94685,0xc12e863552ae640000000000000000000000000000000000000bda80f392557b5d000000000000000000000000000000000000b78b03f84e57b4b00c932a6eff78367d00c3dbfe85fb52adc00c794f71ba7161d000c32ecbfc61a7ea300c5d11b2099302da00c1358e995bbf13c00c3bc4356373aad000bddde1627193dd100c11b2f9391cc5df00b956c44704aed4e00b7e86516434671e00af3f03a4a824ed3000000000000000000000000000000000000c13d4c3f387bb78000000000000000000000000000000000000bdc411a3fd77468000000000000000000000000000000000000b7c88a372f8d54800cb5f1f65844856200c3ef59ff46bb4f500c9cfb17189b131900c33bb1476f5080600c90a4717d9b3a5300c1446e09de4379200c5fcb09a17fd0f300bdfa78f0e65705f00c34440d9d85121100b97a06d5f66380400bb179c5f8ee404800af9e26d16f6f791⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨923,94980,0xc798803128e0bd200c126b246053ab4c00c70ce157687f0d800bf776a08c141ac300c5334d4780ab84900bd80fc7d064774e00c32199ee243372400bb24a7b7e54f7f300bf61377076643d100b58144d3d503f4200b722cf91e3cc02800aba62e22b1904b2⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨523,100656,0xb9e287874bd094d00b9f228d5ed9d97400b9fc6cc79db857e00b7221a2921dad0900b74f74c02c841c400b7694c4e7471a2a70af7cca8a7d8362d00b184d1240c4ea5700b300d5c5c8f2efc00c34a588492b844a00bdc0b691817bacb00c19a215f923212800bd0c3967e6cf6a900bfb9a7b0a6be47000bb01b59719559e100bd874723f98f82d00b779b24d0a8d79e00b9beb412c9870d000b3270a66be7409e00b1b1486c9ff257300a9307db45c6d9e0⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨309,101558,0xb724e78874c7f2e00b72d770addd2f210000000000000000000b37582118f11ccc00b3ab05288c4d2550000000000000000000ad1fcee837e114b00af0857ab118d13d00bf91090fd22fdd700bb0bf3281b1329800bdee7868857760700b93eb47b94e7b8f00bd0a5e3744dfe8300b7336d9bdaf339d00b9e1fe3f46d317900b3cea39f061fa0e00b72a358a4bc87a000af736cb519febec00af11f3799d8c03600a56cceaa9cf8cac⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨364,101614,0xb36ed1a3641261f000000000000000000000000000000000000aff89407f88f0a8000000000000000000000000000000000000a9d761d21e5af9800bbe78d9d418193e00b7434302700bce900bb2cf1b43446fe200b58192a4e901f0f00b9461296b5b2cb100b376d58e6b05d7300b729ca850f1884300b118ffd6f679cd500b372b091581d4fc00ab8eb4bef7b564f00ab41cded21ec7f700a188f2843a92d25⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨448,101835,0xb92cefda49a66ce00b38b3897e28215400b772560bfe7164600b1d59be5b7c4a2700b58e79c1e1181ca00afc382988a2160e00b3645914d614cd300ad41e5fb464dae000afa13be8b176f9200a77abb5752cc68600a75ec4c55c9f9b4009d75b19df50f533⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨310,103031,0xabed520d7560b7d00abfd4c34e02a69000ad03e540580bb8400a91d37da88938ff00a94abc9250cc60900a964ac219835f5d70a14c0e93a68845600a367c47ba1ccbd700a3dd01b2013a99f00b574615bc90284900afe17ab8adc71bf00b3c38aa80ee85d700af191d9db949cfa00b1da9cb91d7c75c00ad07785441c1db900af98a39dd74b54100a975215b9388f0f00abbd9a2cb51519600a5126103fb3832700a38ef631c0ca274009b08b8d2dce129c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨274,104033,0xa9283c39108d5ae00a930fc9ef5e22810000000000000000000a56aeeca7cef63d00a5a029bedad9f3900000000000000000009f0f7ddba145283009fed63c9281324700b1bff12d567aaad00ad1e483437f757900b10d696fc20359700ab4bfbc60da237f00af1a877a9ff540000a937153d1f9167e00abef687847659fa00a5c39bfa51e0a7600a9264ba54a3c58500a15abe613bc797900a1090349415d5bc0097503ff18e3d12f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨336,104188,0xa56f59d074bc390000000000000000000000000000000000000a1e848a5727cb490000000000000000000000000000000000009bc104f0eef7d2900af0dbe17edea69a00a9564e3265bf27f00ad4494d11d4214500a78db40617e7dcc00ab561ef949a043400a5777e964947c7d00a92f37f9a2f32af00a3107b6373e048000a56d4ddb799e846009d7747bbccded3b009d3d2d875ed5a3400937369a9b9f5291⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨415,104374,0xab499c35e0ac19d00a59e9c1e1bdf5e500a98ba97a469f42d00a3e05b6145ed61b00a79edad5ebc2f2900a1c1a9aa8af582000a569587f9b3f7ff009f3804012c32d4000a19ce4285cf48af00996bae6e14a386600995d347b72b915e008f6b7c4f9e209d7⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨283,105436,0x9deb8e86b166018009dfb77f1eb916bb009f02f59fffdf3b8009b178a813ead67c009b43a977e24cd2f009b5ccd2f32ad0b87093483fced3cce6f00955e9e7f1ab8c4d0095cf330352a2b6f00a794e3f70bd77d100a1f62889b07f81b00a5dfd67ef39c9cb00a11e851e04ddb6d00a3ecf76c25151b6009f0684f56c6f76b00a19f7aa5a2afd94009b6cc10f1b53593009dbe817b8202fde00970a0cb457af67c009596771b59b7186008d05b050cab4339⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨249,106239,0x9b28d8197507eca009b319015a75eaa9000000000000000000097674d69788acea00979b2533a74182a000000000000000000091104c52b7f8ffb0091e724562eb9bac00a3e5c47e024f75b009f2a3de77cf58bf00a31e380a2a63ad1009d52e2c070be25f00a1264fd19a6b6fb009b37a2d4a42ed65009dfb151d9faadf00097bda8f2b1e9a51009b2989fa01800f400935421112a95288009311602f1660db900895120e3659b258⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨308,106200,0x9772eef31315b3400000000000000000000000000000000000093e7da3ed89cb4c0000000000000000000000000000000000008dc667d14d0b30000a12508dce36a683009b65b85c985dbb7009f5a1c1795c4c6500999816d15fca5c1009d6684fb587171600977b12d60ca9ffb009b38ec600714cf600950fad0d840be250097750fa9b4e744d008f7611d8ba9ddba008f4b8c124c825e400857a49e0fcae7fe⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106240,0x9d67a7a1bf252710097b3bba8d7e7d62009ba85f8c3a5dc560095f06e3329462050099b5fcc845b13be0093ca06823cd2b3e00977867c2e24f6db00913ac91b524fdf90093aae4f698dc777008b723904e6a2845008b713d19f2a838e00815bdc4e1d274b2⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106888,0x8ffed06ec705de40091072a586bae83d00910c57c9be3fb54008d26e86f226b7ed008d51d74bbc1621a008d6a1ca837711f6008555c2369fdd2320087802fcf86d7a8a0087eb0eb8fe3b07e0099b669c33ee0e4d009508ec85fb8d12f0099006a7da8deace00932a84e28e059cb009704c4f531e500a00910fc589a71b0310093b48d38cfb40e7008d795d73dab5374008fd7bed9df0a5500089176b7e4fcc36e00878b5ef26db04e7007dffde2504359dc⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107123,0x8d2bac7bf323770008d3463bb32157a600000000000000000008968920e18ad8ba00899c51463ab250b0000000000000000000819e491e6d983ed0083d134ed38a88360095fb0a2e550dd9a0091319d097d6a407009527e9fb7e4610d008f580ec1b7ec2ee00932de012a675525008d3a5e4f5e2aef00091021b41c993d370089be3641cc26e8a008d2bbd71055850e0085497de63db237100835bf661a5b07870075c7baa06418a1f⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106900,0x895aab199ed618900000000000000000000000000000000000085b4643623a0df00000000000000000000000000000000000007dc52d945146b3300931cbe65e365cc7008d572434b1d5c9c00914d2e484898003008b8396653195719008f550df904c34180089629c450fcee61008d240085b2150d30085eb6a4eb3cc8d600894a2d060963e6500811a025bd5a386b007b55125e001bc56006f261afcc41e30a⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107215,0x8f3eca788584c4600897fac1db606567008d72afeeb5458c70087ad9bd819eb842008b752beaf4a947e00857e8dec106f6880089315c31e22cd590081de78f3b3ee3d900852c0df62cf9c37007b09f1e69d6a60500731c02a65065b7d00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109132,0x81523e6b4a6b0f8008163ee72c3c186300816df23bada8a12007d144f1f63ace33007d65d1f37cb5e96007d8df31500607980071489cd6d2b79fa007591d80a8d581f60077130e8a7d6d379008b591452a54757e00859c394b8be29300089876977213e89d0083bf5eb466027d5008777336d23dac61008174c524e2b2fae0085170598569f5fa007da74d26b79f19f007fa85d0373b7ba100773ee28540716a00000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111827,0x7d3eec7beff6f8d007d4e772ebd83455000000000000000000077f9d22bc0659d200794ac0ebde7f09300000000000000000006bef0cca6ea5dce00719e5e6f6061c6900875bb20186512f500819b0d625f0e40300857fe22f9b1f1a3007fb0cf677a2092d008363b442a0b033a007d58c65c934a21e0081022a48a2ec39800797ab9804836332007baba35afa024ff007348d2f79a4f5fc0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113748,0x792e0cf5dc2a02200000000000000000000000000000000000075071f1b25272ad00000000000000000000000000000000000067fe7ae500d8b2c00834bde91110027e007d85789865996440081682ff9b1375e7007b92c0897be3829007f47c8cb259104d007939e5db81a5b23007bd769ab3bdc5ad00754cde890aff6d6007796105d8433f88006def5e5575c49600000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115041,0x7f326258efcb54c007965ccdcd30600a007d4862858611ec700776ccbed3cd5587007b255bf2944820f0075149bcbc69813a0077977d56776b40b007104dc5c85704f60073411e83954037200653122333c638f30000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 70365594759129572918264179310266534149878430921976828109629457

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N57
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
