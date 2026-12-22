import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K1N30

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,30,29⟩
def factors := Factors.ofNum 5432 10352 6137

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d5451ee98c8b941000000000000000000000000000000000000d7451ee98c8b941000000000000000000000000000000000000d9451ee98c8b94100d19666a3efae79200d1451ee98c8b94100d39666a3efae79200d3451ee98c8b94100d59666a3efae79200d5451ee98c8b94100d79666a3efae79200d7451ee98c8b94100d99666a3efae79200d9451ee98c8b94100db9666a3efae79200d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨637,65538,0xd766fadb27973d600d73db791562484700d7df1afb1d677a100d7a81fcfd4c5e3300d93f1c61190a10d00d919075529bf66000d9a702287c1617900d96ea5544b574d400db10615264cd19a00d9b2ac594dface000db0532388711e5e00d1c03dda4199b19⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨440,65538,0xd9568989a22f02100d95905fc40dd71800d95aa7fc6c9e63800d918b4f670ae8d300d925ab1b41b217f00d92d0dbd5302c3900d306d38b2f4e76600d57b5406f49954900d700f134576ce9a00dd5f3abefefcac800d9429b0ab70cfcb00dd7bbf4da98b22900d95a46383fee1bb00dd88c2c2e2c92e300d95bc4c45fdc13900dd74621245ae95000d931bd77ae4bfa500dd11efa6c202a1700d72a1df0cc3099600d5c95e6d04b92ac00cd1c798619505a200d957dfbcac07c3d00d95a5c2f4ab633400d95bfe2f767725300d919ffa3964cf1100d926f5c867507be00d92e586a78a127700d30ea96903eafca00d57f3ef5dee797b00d702e6abcc940b300dbea2a69f86671100d943bc049d9c3b000dd09617391cf6ca00d95b8842acf41ca00dd12f7cc6a4006700d95d1af769b4d5500dd0579d017f7efe00d9330824d3ea5e400db80a6e3736c58500d72c13684157bb000d52fcec76399d7f00cd246cdcab22ba4⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨353,69801,0xd7a6eda8379e73a00d7ab5cf685ae7f90000000000000000000d5f25016f6b231a00d708bb559be57ef0000000000000000000cf8f21e77f49cb200d1d906b9f19032100dd5b9094088723a00d92f57546e94bc600dd3cb77d9e7a14400d90fabcef6f0a9700dd0a0844b2ca9ab00d7ae67c4c835a4b00db85591c58f5d8400d712da53f8d8bbc00d99566908d8425e00d35c2cc11dc1fed00d17bde7d346276f00c91638226f5f61a0000000000000000000d7aa7abef81448900d7aeee022e4e89a0000000000000000000d5f7110bd7ad1c200d70b291163dbd330000000000000000000cf98a574bda045400d1defd6c36068b800dbea1245d0d22fb00d931a0251ceb65e00dbc0138a53a7dcf00d911cc9ea9f75d000db79a006ac13b5d00d7b1fb8287068a600db15b327f2bfd2300d71550790bce31500d9221790ca9cc6300d35f86a22cb436f00d109007e6282a3200c90b226f11b8a94⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨335,77856,0xd572b225467ae9d000000000000000000000000000000000000d36f52f956462d0000000000000000000000000000000000000cd47d753f14ec6600dba302ed761286b00d75fa8e88e9790600db5399df2a8c13000d7161cb717c2f7e00d9f00c5374a791b00d576e8875479a4b00d933793e3f8d7c500d3872e8c477966300d700675c65296b600cf50fff7a58f34800cd95f1e700c3bc200c3fc7651ae98ef6000000000000000000000000000000000000d57733adb6ea9d5000000000000000000000000000000000000d373ce123d51889000000000000000000000000000000000000cd4b9333e677bba00db299f4f3adcd5400d763c0fa9a4d64200d9e49e2a9a50c6a00d71969209c92cc800d9634e2470b6c7300d57b72023e3412900d7bb2e781725aa500d38bd21dfbf784a00d573d0cd891116400cf53fef5a29171900cd20d0e6c42c5b600c3ec8f71f7117d1⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨538,83950,0xd909d4cc224a1e800d533adecc1fbd6d00d78f7d55715585400d3be1dd344ea80200d7090864b8cb59c00d30aa01293addff00d52342846af5f8700cfd331d49558fd800d190dcd4bb0c6c600c9f9964c07975de00c90bd5225711b1200bf6a51ca2b9d98d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨597,88965,0xcf2bf349c43f5e600cf356299fb03b6e00cf3b94e902f88c600cb6e4816ba92d7a00cbb05887e6bee0100cbd5fd0277126093ac3220dfcade5ba200c5a7f5bbb2f2ade00c7223be629a830300d71362504f2d5d300d1b6b10962021ac00d581f0b7976f1a100d1284e1ca0c5d0f00d3d3e9e717ac64700cf3fcda6d62331d00d1c585f92e702f400cbeddff9379d1ec00cdf7a4a03b2da4800c75220481bc6a2a00c523d3111396c8a00bb9d7079465062600cf2e771cc60d8c900cf37e66cfcd1e5100cf3e18bc04c6ba900cb72f3492db8ef400cbb503ba59e4f7b00cbdaa834ea387843ac33bf5ee50d419000c5b05c8b3b310a800c7266f4dedc75e700d7138f2e58a82ac00d1b9a6bc242b3d200d584a2135e4832400d12a60fea4fd9f300d3d9cf3e9e5184800cf425179d7f160000d1d06f53c3f15b400cbf28b2baac336600cf0967c41907ff000c75653afdfe5d0e00c52d5e00182b1dd00bbab08d38b8d170⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨657,92761,0xcb53f8b8c5a66ad00cb5e81d64d1c94e0000000000000000000c7a1a40d2e31fdd00c7eb135a9f476770000000000000000000bfa72d95e20febf00c303322480228a000d359b28e58b0ff200cf0eb467a1a2f0100d1d039e06ae543300cd5d8dd6d2d17df00d10cb029f6992e500cb65d7d059d226d00cdf9c63c5380f4e00c90e0c4461d854f00cb2d34956dfc58100c38372bc8a3734700c14e92596826add00b7d73fd512291b90000000000000000000cb59f6b6f3dbdeb00cb648eb7e8b90dd0000000000000000000c7abfad5cdad35600c7f5c9f50af58ec0000000000000000000bfd73d19975541d00c30db3d486eec1900d35af128df9532d00cf129a905b51cbd00d1d4fa2a4f62ce700cd62db15da8e20f00d110cb3f7545e8d00cb6beed6a89d29700cf031488a1da26d00c91385f8751fc0c00cb39c344739802400c38ebf25cb64db900c15b2ebfa0498f600b7ec7d666a10a80⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨696,94761,0xc781f2f10ceeaa6000000000000000000000000000000000000c3fd84a33c1b930000000000000000000000000000000000000bd4cb2dac31bd6800cf90e429c15033b00cb3727a21ba9ae500cf07cc42b39a94b00c989c7bd5ea184100cd2bbd7dd31fd4c00c78b7d8aab5710500cb175cf3e4d30aa00c523be5eebecbb700c74f034da7675cf00bf675f282407b7f00bd70294953328d100b3b4d4805b3542d000000000000000000000000000000000000c78ccccf641f0b5000000000000000000000000000000000000c5083cecea430e1000000000000000000000000000000000000bd73afbd535615600cf92f1fa48e32bb00cb3e634007f8c6400cf0ae1e792ed29b00c9937dc2dd0b6b700cd309a28dd0a30100c796757e0ac1b5a00cb1e1e88884694c00c52d9eb3115d20000c75bb70aedd05fc00bf7b6db31eda9bf00bd7ef8055d49eac00b3d5f9b563c7cfa⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨923,95819,0xcf8b134b81bead800c76b29f5022db6200cf00e5b6b14c6ad00c5c6f2396d421ae00cd1f1be6559efba00c3c1f3dc4a5e03f00cb03b4895a2228e00c13a9764d720e1400c71ff61d09ee36600bb29b082fa7d52800bd2c0652ad75c2100af8cb6d9d9475af⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1340,96837,0xbfb129040b3f63200bfc1150f62906de00bfcb8a16e39481e00bbdd179c1443a6000bd1b080290fd5eb00bd3460da9ddd4ca00b3bd72664d13b4100b706699d7128bd700b762907fda7696000c9010e7ee7e44b200c38b72dcb01850900c749f972fe571a200c1e65209e147f4a00c568d6559455b9500bfd2a9ee7a25c5600c33a82e8bf8315800bd44767110a4e4600bf3f88b5b514ef600b79af65128d5c9200b598bb31a7b3a5200ad0d5fbd85a901800bfb129040b3f63200bfc1150f62906de00bfcb8a16e39481e00bbdd179c1443a6000bd1b080290fd5eb00bd3460da9ddd4ca00b3bd72664d13b4100b706699d7128bd700b762907fda7696000c9010e7ee7e44b200c38b72dcb01850900c749f972fe571a200c1e65209e147f4a00c568d6559455b9500bfd2a9ee7a25c5600c33a82e8bf8315800bd44767110a4e4600bf3f88b5b514ef600b79af65128d5c9200b598bb31a7b3a5200ad0d5fbd85a9018⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨563,97670,0xbbcb0328f85e5fa00bbdb1a6cf2f47990000000000000000000b90916a3be2e24e00b939e34375e13210000000000000000000b12708d461d623e00b342f0362aff1e700c50f52b961894a400bf9fd9cbca95f9900c359abd322d485e00bdfbe29ac56579f00c178e6570f8ef3e00bbe6551dda0c5e200bf4ed3ccdb244ac00b95a7bff089393200bb7a7c4a53ce02100b3dc60d6b13b47d00b1bb65c9aa3d3fa00a928b07ae537a9a0000000000000000000bbcb0328f85e5fa00bbdb1a6cf2f47990000000000000000000b90916a3be2e24e00b939e34375e13210000000000000000000b12708d461d623e00b342f0362aff1e700c50f52b961894a400bf9fd9cbca95f9900c359abd322d485e00bdfbe29ac56579f00c178e6570f8ef3e00bbe6551dda0c5e200bf4ed3ccdb244ac00b95a7bff089393200bb7a7c4a53ce02100b3dc60d6b13b47d00b1bb65c9aa3d3fa00a928b07ae537a9a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨603,97669,0xb7f6d0e66f659f3000000000000000000000000000000000000b53ff12034d2c3c000000000000000000000000000000000000adbd9603512063b00c11c81075c53e4100bbb40cc118c893200bf6b22b78b7da9000bb0b2db0b707af700bd8eae64548b15500b9023847c7a4a8b00bb67b6ad2b7162d00b570769548bb1d700b7a36939995b82900afc0865b3a1a0bd00ade08a6a24fed4b00a51c07d611b6231000000000000000000000000000000000000b7f6d0e66f659f3000000000000000000000000000000000000b53ff12034d2c3c000000000000000000000000000000000000adbd9603512063b00c11c81075c53e4100bbb40cc118c893200bf6b22b78b7da9000bb0b2db0b707af700bd8eae64548b15500b9023847c7a4a8b00bb67b6ad2b7162d00b570769548bb1d700b7a36939995b82900afc0865b3a1a0bd00ade08a6a24fed4b00a51c07d611b6231⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨767,97501,0xbd2c0e2fbed56d500b7cc38b6a01eef000bb7f748be0101d300b71a3e3c30d5f2400b9a45a519a8c50e00b50f477f0a600a300b775b763471925900b16ec4b98669a1000b39ad2c1157f6f100ab4e618593f02aa00a9b58e0b559a2cf009fb3a98d52331b9⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨402,120835,0xb30a5bc5ba4259300b3158da760ca3fd00b31ce7e1fe2539800adc577b5c3dda7a00af105735968d27600af2a53aabc402de3aa505f79cbbebb6b00a773bd9c40417fa00a7fd03406dd9d7f00bd5919de0c4543300b78a523118688b200bb62cf12400251300b582a9483947c2900b932f921a4fbfe300b321ea3b96dff4300b5a5a3101a3dcc600af3ad113f6dd89800b14bf471948ad2600a928831d43e379000a71193a53787b88009d0dac9acf28d1a⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨295,117770,0xaf03f03f6afcea700af0e5e62f7f7f8b0000000000000000000a9d8e50e0acf09c00ab1d0c45161bb310000000000000000000a174fe4bd2f974500a3c0a16dd16021a00b936d8a43da83e800b363d7c876f1a7100b747bae3d9d6f5e00b16633244c203d700b5246e78ca4f7d800af15a987c0e670800b1a63c3d0dfa42800ab3d8f3d1756c0000ad7abcc3a34462600a550cb3f2bb7ceb00a336149589a26d000993237f46960a07⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨320,116026,0xab0bf78ab14b57b000000000000000000000000000000000000a71178026ad3b0f0000000000000000000000000000000000009f1a56bcf3f8eb200b52788b24a16df600af5224d2cc3a60400b33cc4a032d92ee00ad5ad4a60a0f00200b1214e67e6523d400ab1434a1f38ad6000adaee37eaaea2c600a74063ed7cf970400a996d3164a09bb700a132a099a1362c2009f5080035853b3d009518462554aa320⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨349,115130,0xb124ce11855327200ab4d9941fb4929c00af3c2cc55a1085c00a958cdf4c39574900ad228ff937e179700a71386598e6f6f700a9ada666a0b777100a32fd1ab1b88bde00a5820bfca0a3588009ba4bc4a077402c009b36d63ad14cbfd008f88ca5b4a707bb⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨306,115658,0xa1edaffd01506d400a30097ed3eab0c900a306ff2f1229e37009daf1c8eabbcb8d009f0284863938c7b009f1aff2cb5280f23a93ee758fbf7cfe1009761bd8c39251180097e3fb694ec9b3000ad27bcc5608f58400a74d82241e08d0c00ab3cc95736dc36b00a554f439422f60e00a91de6ed1622d6900a30b5bffafda2b500a596014d7e4f718009f2a87c4275ebd500a143fefc8f66d59009919d874668dad900970778c6bb3d906008d056082dcc7908⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨251,116366,0x9deffe3a218bab7009f016c981431c6e000000000000000000099c60ce30672c75009b10f716ec05fb20000000000000000000916a37663805ba50093ae848078f9f6800a926ca30b06923200a34927cbc4c29a300a73a5a90525feb900a14f6bcc78444a300a51c3633adcc297009f0802aeb61e14900a19dd2440295571009b2fb10b3faa7e1009d73b39108898700095421321090fdd7009337f2e157c311900892cc545fbe912c⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨278,116324,0x9b03bea84a055a70000000000000000000000000000000000009708a4701104c160000000000000000000000000000000000008f149375dfdef4f00a52772b5e0a5d21009f47f7e66ad27c400a33bd44c48e52d6009d4fb01ea97ed2100a1200b8853331d9009b0b65a0abb557a009dab8fe0a379b410097352ca73b97c00009991ecd00719a300091280f4604345ce008f552a825ca5eba008515794af9c1a2e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116227,0xa12cf63119d05d3009b4bff097a2aed8009f41f34d5a60c5500995417aa557242e009d257130e02226200970defc9c267a620099ae55c87b30605009327fb45945023100958056b931cabd9008b9dc87723e5dd5008b315661af3b8b7007f7fac43791be63⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116839,0x91ee6f942df7d1a0093005cd59b04e4800930677214ffc330008db8c86caf94b77008f04c286024dc86008f1b94b9206b1500085183106459689800877a803b1129b9f0087f1f22fe8d394f009d31c866bfbe10a009750937406911f5009b4457f6b86d61e009554d85aa6e8b59009922b2c0292df4800930a81bb35e0b1900959ad7cfbac99ef008f29ec42f87dcd800914ac96c33fb57700891eda0ec7a2a3700870149389a297a9007d0a15f9687b628⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117157,0x8deaac36a9f4bf0008dfccfd43029039000000000000000000089c3d4484c5caff008b0e3b21d37e2c80000000000000000000811e63c8c871fd20083a117a920cfeab00992ae066afb948a009348128d18b4aeb00973c4bcb82407c400914be67ab0e453300951c8398bb307a7008f04a7eea2a181800919c948c9f25395008b2b5fa5096a0b0008d71f632592eb110085383a06c44e7690081738287b52d6c70071bfb872ad661c1⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116850,0x89eed79bd367a1900000000000000000000000000000000000085ecdef75f585920000000000000000000000000000000000007d27340c992961000952050a7c3da77a008f3c704a3302bac0093323b2b9c3d98e008d41c791ae95cbd0091158ffb4454f750089fd66c6f78dddc008d97ff11032a22800872195fbf9d45a3008974e3a21456a0c007febda2097f5944007779518c344761600695bee7b5a7bc29⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116742,0x91176b14b3ce654008b32c959e4a33e8008f289b182ac17a30089376b51836890d008d0b1d23e69c0c80085e6209625300c800897dc3a761cd3ea0081f80e352a5ec210085394507cfa7ee2007957e0fa15ec753006d689576fe47a3500000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118049,0x817fe5f8ec7da7a0081965febf8bb79c0081a319d39af3280007d060c68f4db702007d5beaf2e9b852e007d86315d6c6fa1f006fa8e938c18dcd3007503cd19d620c8c007563a92fa3aefc8008d0aa6b678fb58e0087235ce3b51c371008b1638e11b0f92d00852110056deb76a0087e1d339f908a970081abc5b263cdbd500853c1aa0ed8f502007da0e6722ef2332007f877ba5608606300759c552088068a80000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120153,0x7d4cd2aaef51804007d5f5fb985d62f6000000000000000000077ad4e70f9f9c2e0079263b09db1d6c900000000000000000006b400f9d74f44b700710be61b67bbf790087e3f81e411c349008306617f69e245f0085ef2e560eb39fd007ffd34dcab505700083a23a90ce04e07007d6ba85d48fd60a00810e360519189d80079573b97104f402007b6f0233c3677760071a92f3632e8c350000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121748,0x792366282b4b04a000000000000000000000000000000000000739d40661c95d83000000000000000000000000000000000000674a09724d5e5ff0083a64781b168ec5007dc7397e1ba02130081aa447627d5b43007bb35e902e5c415007f62aefb5b0ede2007930b06e221322d007bc707c0e75197e0075139bdca225f73007748f39b8d0d34e006d404455a26727a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,122956,0x7f66955ab6a750c007980dfc6dd2212f007d65f6610c704f700776b660bafc9f8b007b24e0166d1f1260073ef4d3e6556a9000776c6f0b60a1f8d006f8977b545d41db0071f51f43d8aff1a00638a8d31910be0a0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 13701435039196104036810380288816079048488117206748865327798318

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K1N30
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
