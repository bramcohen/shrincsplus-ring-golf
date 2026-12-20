import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N64

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,64,29⟩
def factors := Factors.ofNum 4270 5170 4433

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d344be6e6c093d9000000000000000000000000000000000000d544be6e6c093d9000000000000000000000000000000000000d744be6e6c093d900cf95ee0a070b8cf00cf44be6e6c093d900d195ee0a070b8cf00d144be6e6c093d900d395ee0a070b8cf00d344be6e6c093d900d595ee0a070b8cf00d544be6e6c093d900d795ee0a070b8cf00d744be6e6c093d900d995ee0a070b8cf00d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨50,65538,0xd576012e2f233f800d5481efe049bcb000d5f32addd0b215700d5b60ab2ddff48800d74ca5814118c4200d72275dbfe7861b00d7b9cb994f64f2600d77beac46fd191c00d91e79199ee4bf200d7c7535ddae743900d91e8a5bef294ee00d3108cbf496f75b⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨42,65538,0xd77a9277123a44f00d77d2445e36369900d77ed44d6a26e6800d74012e8f5dbdf400d74d8128956256c00d7552839c31c09400d313ff8199ed13400d50bd899e0fcff100d552521bde28cf500db7d985ea37ef9a00d75eb80469efbe700db9e5fcb05797c200d77a568fdce007900dbb01979958108d00d77ffaa4219af0900dba0c372a023b8f00d75a03611e4c4b500db42e00b72bd07800d57d73a9697a5c200d7226035d3f9fb500cdcbe60cdcddf0d00d7761c7c3326cf600d778ae4b044ff4000d77a5e528b1371000d73bc5be1e2918a00d74933fdbdaf90300d750db0eeb6942a00d30686d3b15bc1100d5051c42ecb456000d54b95c4e9e026400d909e9378ce459100d75ad64e5396a3500d92125f8874e13800d776165eefae30b00d92dffaa1638d7600d77b84a942877b000d92404c70c73b4900d755b636469984a00d7c405deeeb184400d576b7527531b3100d380d99a7de83b800cdaf6597ec02428⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨48,69115,0xd7055540192af3600d707c4459d22d820000000000000000000d54d3d605df456900d55e8cb3ce0f7cf0000000000000000000d10d4463a0461c600d1b1cc9cdccf9f700db979863c0d17a400d764eaf492635ef00db78c411d30101400d744e5757276d6e00db442a2958647bc00d7096f7c896d80600d9efc846640630100d569c7aa9699d5700d91e2037b41186f00d319e71c48aeba000d347ccabc513e6e00cb40c6485bdb9cc0000000000000000000d5fb46c63bd612300d7000bce81e666e0000000000000000000d53f2c2c5624f1f00d5504f5bcaaf2d40000000000000000000cfc0e68b7275c3200d182e85eb936fad00d91ed213a2fa11200d75c7b19f0f0d6500d909ec0e0207df600d73cb2af0679c8400d7cae90bb46157200d701b285f5aa42e00d7605f7e0b79c2000d55b6e5002e3b3a00d5976432212850b00d301d2765e42e9d00cfc6f03c87736b100c99e140e319867b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨46,76584,0xd509e636a6cefda000000000000000000000000000000000000d328a9268d1d6eb000000000000000000000000000000000000cf0b8006135cb1900db11e0a84f2e44600d5cf09e8361087300d9c7b8a87e5f80400d579426e3ef8e3100d95b060b646976800d50c70f80f7d35d00d7ce0cc763942aa00d33759de1e6134600d5c2ee5e482b62800cf81b2d7d36d4b400cfd33132d9541df00c78da04f921bae4000000000000000000000000000000000000d3f17d3a3959bf7000000000000000000000000000000000000d30c21887544787000000000000000000000000000000000000cd8c9eb57f6060a00d78411f579aad5900d5ba55f7a992a2d00d7442184dc6b75a00d565fa0a4be8a9100d5ef334da0a810800d3f67114b6684c100d54b3aa390a877400d31a66cd5da043100d3442ee035ff0ec00cf371d2713a582700cd47850cfe1a6e100c5dcfef09929231⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨170,82109,0xd587601ed2433b200d3a2eb1d121a74a00d531b9a698a5db400d3394f490bc1ea200d3af7421e3cd91000d18ba86a8c443e100d3072863293eec600cf823f9892a511300cfc850506591f2900cb4779f614aa7b300c991ff0a6d091e100c1efe80e5c9ec0d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨365,86382,0xcf042280f413c8c00cf0b229a4447c8d00cf0fbb9a157ed9800cb80e42ccdc22d600cbb7825d4768cbd00cbd6a139a0d316a00c3f29ad35c00c2300c7376d3f70c67d100c79ccca4e7abe1100d5a0522ee2edc6b00d14f62696261bea00d52e6cb947daf5800cfd853a454a9e5700d384155a8c9b96900cf12dd7bce99b9000d19e731666143ef00cbea60b591d763e00cf22535d2ccfa7b00c7dad71d5d6848500c7550042e83f59e00bf11e7ba51312f700cf04c4dfab5bdc300cf0bc4f8fb8fdc400cf105df8ccc6ecd00cb82309febe7b0300cbb8ced0658e4ea00cbd7edacbef899700c3f9245244b230f00c7390f9f2af2d8b00c79e6f04a1d83cc00d50a9ba6f5f30c000d1501613cae84e600d385738fb0cc62400cfd95438886d10300d1f5f564f3a0e5200cf137fda85e1cc700d10e37a82977ae700cbebad28affce6b00cd802bcbed7748b00c7dc797d1794a3f00c5aa2cc93e0a5c900bf154a4e4365a48⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨420,89329,0xcb5c19c04d1f9a200cb64c968e8e67360000000000000000000c90738d5bf18e9400c928de1b39a42c90000000000000000000c1ad96ddfd93b5b00c3acb708f819a2800d32ac9ac67fb1d600cddb022273d149e00d1a3eedfb07c67e00cd433fccfd3a77f00d104a1e054c434900cb6ad262ef829b100cf1156629bf2ea200c93f37fe433ad5600cb8cb861eeeba2f00c52ce6282d353b300c39ecbbaa7b972c00bb5d8eeaf76a9e90000000000000000000cb5d9951f082a9e00cb664cbbc67577d0000000000000000000c908607bf09c4e000c92a1314f531afc0000000000000000000c1af3086a48e85200c3ae04bb10490d300d17f9626558b6e200cddd031f5c6ccc300d10f0cc327bf17d00cd449b412203a9700cf51b996c7596fb00cb6c5844adc102c00cd64753b03c98a700c940756cd5f063300cb04e6cc05d0bee00c52db4703aefe4f00c30ea55376e718a00bb3cf415030d01d⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨474,90734,0xc7cf53c5e6bd2cc000000000000000000000000000000000000c56ede91ec80593000000000000000000000000000000000000bf770fa248e469900cf935650e44c26b00cb3e97988dbbbe400cf174ad3322a79e00c9ab4f7f9c9677800cd55c32b4f8b6a500c7d84314eeb093c00cb61c5d56bf288200c5946a8b702671300c7f62ba1bdece3700c14874e036759ef00c102f94a0a6ab6e00b77ccf987586ee1000000000000000000000000000000000000c7d1c15a2e27757000000000000000000000000000000000000c5703a381acec8c000000000000000000000000000000000000bf7267936151ab400cf033072c13561400cb407f0ffec7c7300cd68ebc3f2ca49800c9adc131389d78b00cbbb34520c7cc9100c7dab832145b99800c9cd8aec484508600c595decd55e9f2500c74a2a1cac0b14b00c1467cd9e97fc0500bf49248332dd70800b7557aa7654f280⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨519,91679,0xcf2a65416dc816900c7a963dc6f13e0a00cd987f48ece5f3a00c7196b12dbbc87500cbeb15071cdc9db00c52fbf762023b1f00c9ec16c68862d9700c1e9407f8f2584000c743d37b2b6c04400bd3de5f7249c8f500bf4193e57534f2600b3694bede4c684c⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨774,92957,0xc15544066a58f1600c16003a038a64e000c16712cc6f1975e00bdba7767f8e5f3700bdffa65278714c500bf1388e156f3af500b73529f7adba24d00b940747a0b0813900b9a2dcd7245095100c956bffa60dd07800c50c1571b56ad2e00c7cd447d803ff4e00c35bcd288bfcbc500c70de990048a4eb00c16be203631fc9300c50358394fa740000bf200ab6722579800c13c7fc781cdded00b9df16c6d118b7c00b947bfe18e5ec0d00b1272e8c2c409d800c15544066a58f1600c16003a038a64e000c16712cc6f1975e00bdba7767f8e5f3700bdffa65278714c500bf1388e156f3af500b73529f7adba24d00b940747a0b0813900b9a2dcd7245095100c956bffa60dd07800c50c1571b56ad2e00c7cd447d803ff4e00c35bcd288bfcbc500c70de990048a4eb00c16be203631fc9300c50358394fa740000bf200ab6722579800c13c7fc781cdded00b9df16c6d118b7c00b947bfe18e5ec0d00b1272e8c2c409d8⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨409,93840,0xbda039e642522a000bdac37e415ef3190000000000000000000bb1e4c182666b9500bb471bdc9ee42d20000000000000000000b3e83bea743279900b5bf9cedb68264600c5a122c2a78e1ad00c144f7db1fed9aa00c51650d8c63265100bfa2542269dad8d00c34473e07dd2a1800bdb49189a530e1300c13cf8d0e08a65b00bb62462e2b8cbd700bda6e05a3a8a54b00b73586bf7a6ac8c00b5bb6e392a3729300ad6395217deba9f0000000000000000000bda039e642522a000bdac37e415ef3190000000000000000000bb1e4c182666b9500bb471bdc9ee42d20000000000000000000b3e83bea743279900b5bf9cedb68264600c5a122c2a78e1ad00c144f7db1fed9aa00c51650d8c63265100bfa2542269dad8d00c34473e07dd2a1800bdb49189a530e1300c13cf8d0e08a65b00bb62462e2b8cbd700bda6e05a3a8a54b00b73586bf7a6ac8c00b5bb6e392a3729300ad6395217deba9f⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨480,93832,0xbb055778d91dc0a000000000000000000000000000000000000b786e466234f90c000000000000000000000000000000000000b19b799dfa7834600c1f7ec2df09c06b00bd8895c1f32ebb500c150dd9cb1a915a00bbfb1506331b0a800bf8b4e26f904af500bb0b009c31652d100bd8748aa7d8235500b7b2c1f818174df00bb0975662274ac700b3578be9ff6aa7000b30c8dfbd45ae7b00a98cf88afd978aa000000000000000000000000000000000000bb055778d91dc0a000000000000000000000000000000000000b786e466234f90c000000000000000000000000000000000000b19b799dfa7834600c1f7ec2df09c06b00bd8895c1f32ebb500c150dd9cb1a915a00bbfb1506331b0a800bf8b4e26f904af500bb0b009c31652d100bd8748aa7d8235500b7b2c1f818174df00bb0975662274ac700b3578be9ff6aa7000b30c8dfbd45ae7b00a98cf88afd978aa⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨578,93675,0xbf32417ad72ce4c00b9dd83fe1b6253600bd99e90dc2586e000b9349dec8c2004b00bbe03c2e7ae273000b7436b41e98c61300b9d52c2edc5e1b900b3fa7525b6e68b900b72f48027107f0e00af509a50bc08dd600af2b9c8bab9616200a58536bd2bf9573⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨336,99384,0xb39c44cf776ba0100b3a93c1253b7f5300b3b1c011407c88f00aff827a3a3640d200b122fe11b6ee64200b1392a6c506c5217ea944e4653d04d6c00ab560560be5c38800abc2a528f93367100bd0e976a11bd79800b77284abc724d1600bb546ba1dd61dfe00b5c14788825ccec00b9746352676ac4300b3b78d48af8a71800b74f408ac564c4a00b1473c6f09eb01b00b383b779966e45200ad028fe08850c7e00ab82cad3696a11b00a31d290342d4176⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨314,100522,0xaffcb6c041353ab00b10598d154a969d0000000000000000000ad49d79bae989dd00ad7802b965e69520000000000000000000a70ac75bd458a7400a7e0f657cb99bbc00b94f8bb6b44966900b3c59b9045fa27800b7a22cdcb3ed28500b310c7e40b1a75e00b5c7f55a6a8f8e100b10aa35992b54f500b3a19a930c0591900ad96bbd0529593b00b1062406a042deb00a94dff485c23aef00a9062fd778f0399009f7069e33f44899⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨377,100745,0xad43d8761eb5b10000000000000000000000000000000000000a9c647ece059315000000000000000000000000000000000000a3c658cab7302ab00b5a0600cf6e33a800b1170e710a2b15f00b5035d6b002ae8700af5008d6393520600b31c09bfb0d3d3200ad4aba9cee45a5d00b106b6b65ab702500a9f83529fcb0b4e00ad4dac2b88ea69a00a57525ccb2e698d00a544b28cf976fa6009ba12243e680310⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨455,100990,0xb30615b8d8dd96a00ad5bc73c9da2fd900b14582ed1e2d67700aba157ce756e96f00af6265160948ac000a99711b1cc385f900ad421a0f10b652e00a7294feb2c615a100a9849817de4c60600a1772cd8ca1955d00a173b9d6f682b050097a624fc21b6bbd⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨316,102068,0xa5ca6f6905df78c00a5d8d6fb03feee900a5e24cdf0832fdc00a3133f55730f2d000a33d4a08364629e00a3553e7881db83a7e9b6560798b4762e009d7273ba0728bda009de69716d049a7e00af4b9a3cd01105a00a9b157815acb0d700ad966ff81040ed300a90004dce248e5000abb1849e16833c100a5e8bee39dafbbb00a97d66dfe47ba4700a36471e57a90eb500a5b2079719046db009f16d577167bf80009db7a7fbec99b8b009538baf9a83c2bd⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨291,102895,0xa31c6ebfeb5741a00a3247b18cf0b2da00000000000000000009f6b8185028abe5009f9d9e209eba9f000000000000000000009928cb73674bdbf009b0742daf083aaf00ab99b7a143f82a900a708cad51842a4300a9f31787ead9b7000a5375f54fe85e6100a90a3c7f2931d6900a32a15ad1c86c6700a5de390d78f944e009fbef523ba3441a00a327d682c11e1bb009b6bb22617111c4009b2c9213f50c2b7009197394047ee9b9⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨353,102921,0x9f6cc7ea6c2dff90000000000000000000000000000000000009bf8c71a59d4a5c00000000000000000000000000000000000095fc5458dc41c1800a7fd51a12a9d59b00a346d25223f9c1900a736b5c101af31600a1818e80e17b6b900a54da1ed7683449009f74758fc2e3e4b00a32f2738585ddf9009d179fc36152bd8009f7bdf7b3e0cdf700979bbcb2fbf089500977724eadbf3388008dd2834b2c00f56⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103043,0xa5420dc3f7c7c3a009f999c42b27be3200a388370acc2d5a4009de2296a479838000a1a33d1f6888bc4009bce431a2573715009f76dca1335acf200994d3b53c274c4c009bbf2dac9f637350093a5ca29971ca630093b1a8cfff3a5b10089ba7ebaacc78c5⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103710,0x990934a43394b230099110924570e4b900991642d8478f881009541fbc911bbff800956f6eb3d93e85800958920295f505dd008d9969c87566ac0008fbfb9901e2631e00911cbd99453376700a1937a5225c92ba009bffd70206f6fa2009fe6fd498e964ef009b29e1a9444238a009f006ea27c0656e009919b8b6adf8819009bbecceeb51792d00959945c65c71b540097fd1b22c58acab0091435a3289bbad5008fddc00261f00a3008749d24ee66e2ef⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103960,0x954cb593a1c21e3009555ac080c69fbd000000000000000000091afa08854af5af0091e7273f30109f400000000000000000008b5c59226054441008d429c1c1dcba29009decdfd07e95df80099384eb1c3db02c009d29612ee8fa73200976c068420d4ae3009b3b5a4e8b9834c00955bd0f558e9dfd00991a68c74a760ec009305c06ec2ce81c00955f8df7bbb2590008db1e6bafb7f188008d4d19aa930050e0083b870fb755e68e⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103393,0x919e713e4ad59ee0000000000000000000000000000000000008f1dcf882611db500000000000000000000000000000000000087ec21c6b2e7a21009b2704d4320edc6009576208d45c3abc009965e3565c052ea0093b6fdbcdb151f800977eb9cea610a560091a6f910ca74e2f00955a7b9590ce6bc008f3c67539b131bd0091af0730ce6460d0089c21df4df59c2a0089215b7470c561f007bb82885035a89f⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103285,0x97580642a8e2b230091b3f684d8ac6ef0095a0cb6012b03c5008ffe333558f4c2f0093b9e8fa2685d44008de3534fb559890009184aaaf7962c86008b506ea5071f794008db5025738278df008533126e10c264a0081361df299cb4a700752a9e7c0b89402⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104571,0x89d14e66ee4f7840089e7a73017f17eb0089f44e50ba061850085c5559419342b900871bfb0cf8a68cd008738327ae536f49007b903214ed94a01007fd52da1aab119900814030453880b8d009388a08695a725a008deef56028fb83c0091d2df1d714d9fc008d1ad2c10799e35008fdc669789161940089fced641e5c1e9008d85102c05ee23600874a05e50ef05cd00896f6ba4a82a6c8008172cb5d3fa033b00791464c24ddc58300000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106537,0x85e1cb4c3f6388d0085f66bb614d8260000000000000000000081d82d85dd120fe008325880099a03c90000000000000000000772d71beb8f98df007be3cd4cb5ec733008fa7525cd10fb5e008b08be73439f641008ded48c79be812a008927e199f0be8e7008beb79af68fbf310087020f775c15fd300898c672f59be0d6008348f8e3950944b0085900b6944e7649007d7ec72f7b1a8480000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107824,0x81f4b47edc14ea50000000000000000000000000000000000007f08b16493ab1390000000000000000000000000000000000007336d707ba0e35c008bb669411936388008710c9b77c875470089f8d77baca10d700852d275c9fa6a130087f0e14c2fa944d008302bc10fac4fb600858d4ee6986f5ff007f3ec63af0b28e4008191092bc4413bf0079212fe3604774a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108852,0x87ba4f8df7c14d700831219e6d22e3c20085f77b9f473605d00812a7f51667e3890083e5b43c63ec460007df18201df146320081739400663c826007b0fee4e8a8a615007d47fc6fdbd03ad006f739a1f2a8ca8b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 528909977810472591182391214628154563359203368854224082707069841

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
