import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N59

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,59,28⟩
def factors := Factors.ofNum 4282 5249 4457

private def p28 : Recipe := ⟨0,65537,0xcf9c21f47e175d100cf49b4c39812b0e00d19c21f47e175d100d149b4c39812b0e00d39c21f47e175d100d349b4c39812b0e00d59c21f47e175d100d549b4c39812b0e00d79c21f47e175d100d749b4c39812b0e00d99c21f47e175d100d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨46,65538,0xd715dfa40af9f6700d7169a50129fc8200d71714e9e24898900d7541cd59813f4f00d759f0c10e2b4dd00d75d42d464321c400d72b24f7bd5862b00d75a27fdfe0e80e00d773ac03e7c5dfc00d9527338ddf6e4900d548042f5bc7fb500d9bd9adaf9edd8400d5af6f086dc782800db22d0dde9217a800d7176870d3ad6b300db75ca07a13459b00d75f5e41d18d41e00dbcb91f7967d5d100d78349aaf1f3b8700dbb44e3bee3aaac00d17e6f6a0b75fc600d712fa003c5857500d713b4ac43fe29000d7142f4613a6f9600d750515b8860b9800d7562546fe7812600d759775a547ee0e00d726463d293b72200d755494369f190500d76ecd4953a8ef300d5d979de7d6a98000d544c085a4a730d00d737c285e0bf1af00d5ab1115a7c5c3100d796f097e2ee04300d71482cd050bcc000d90555b248e725f00d75b92c7c1da06500d93f385394fa69600d77e6af05dd6c7f00d91a8a3f4b7f4b200d14e202120d4975⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨72,65538,0xd74e475b4db0d5400d74ff4695d650cb0000000000000000000d71a3dde8ae4c9a00d72207c333ac58d0000000000000000000d38194648393c5500d504f36136a3f6400db5ed83065b61d500d740dd25428e67800db766dbac452a6f00d753dd8923bc7d000db7e8a5fa0cccbe00d7511981619b17100db684cf74a119aa00d72706af505669c00db0f31adc55d89b00d533f8cc80e683000d5e187cbe192fe100cf264d34785499b0000000000000000000d745b78d46a06da00d7476051b6b6e0c0000000000000000000d710af2e3d83c3300d718659a56c11e10000000000000000000d357f429b568d2800d3dec6841f6fdf500d7f0f34c1d3e21600d73a02f33259b5100d909973379f989a00d74c2ae1b751c8d00d90fd14d416f5bd00d748827ded381f200d900b084875847300d71d582b6d682b200d781ef5b4e8134800d51df32ad90801f00d347d673327fe2900cd3633ad8566e74⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨54,70070,0xd5bb07983a77388000000000000000000000000000000000000d5210c457c34c99000000000000000000000000000000000000d15c9057973306700db610574ba4a51000d7340005aba4a0d00db429c9d691e8c100d71507976af99fc00db11f256623f8d200d5bdfeed96b15fc00d99d2861ce2a5a900d52b05ecac5f14000d7d899de8f70a4c00d1cdcf8e9cb1f7a00d35506fba8ebc1f00cb071b7f70ce5fb000000000000000000000000000000000000d5a08914384af37000000000000000000000000000000000000d5071aab88a1293000000000000000000000000000000000000d108451c0497ba400d7f8ca3a923650500d7273e792f553d600d7cebbe00fa887500d707e1a94546fc000d78a0ea92ccf24300d5a36e4b86e916500d72a52d1dd9d94000d510cf1915cad6400d55559abe36510600d174bf4a45b0d3d00cfd45249691639c00c92f32cac5499bf⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨185,77539,0xd741945259f441f00d55c5a5295320e200d70ab28956eddfb00d5158c445e3c32300d593fecdad361ff00d37c3b659b19d8900d50b8fab5cb3d6b00d19b5017fd3258200d3019fe64392b3200cd99fc6bd95f6a300cbdfe6ac4eafbbf00c52e85a06b3c3eb⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨361,83138,0xd111e24964ab69b00d1189c83f527aad00d11d07a0451251c00cdb669e40d4487800cdf09369afa456800cf08dba13223c4a00c71cf8996a2bfa300c97851ff08360e400c9f73bffe85177d00d784a0c1a58098b00d33dc937d45c4c600d725fda84f8767700d1d367d1908233c00d58c58df1ff2bd800d1200a3e7f10c8200d3c12024404726a00cf135f66ed5a5fc00d155759711828a400cb2274137915e8200c98ced5f4c1a55c00c139f11908903cc00d11034bcfa13bdd00d116eef78a8ffef00d11b5a13da7aa5d00cdb2bc2877c64e400cdece5ae1a261d400cf0704c36764a8000c712a1772bad38e00c973266de8f6ad900c9f2106ec91217100d51935bb3c2d2e100d33c1ab4971dcc000d3ab9b73c4f812100d1d0e48146c50ee00d3216dd46efa72600d11e5cb214791c400d14a601d20d0f5800cf118889229b43100cdfc5dfd0fad84100cb1fde4ae97637c00c71700bd8e9264e00c12f28e509db97c⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨418,86999,0xcd81afc8e62122100cd8a962ef62d1950000000000000000000cb32db72e22c42c00cb57d4961537e160000000000000000000c3df7716d693bef00c5f73c4e817400a00d5308ffb95c8ae300cfe95cd3528e0ee00d3b84453e232d8800cf573d02c00384d00d31aba113b0a4d000cd90c348b43a59900d1343cc145350ac00cb705ba9bc6a4cc00cdd36e5a43aaeca00c766af4c327993d00c5cf273bb3e238500bd8173f00ac324d0000000000000000000cd7c51dd67183b100cd852e548be0aaa0000000000000000000cb2cca5463d79c000cb519db7b236e860000000000000000000c3ba30b439d7e6700c5e3241478e473500d1ba28cdce2d8ca00cfe3d9d69792f3700d14143942084e4600cf5327ad86f305f00cf9e1b116052f7600cd8b54a9d0aaa0300cdc631e1fa242ce00cb6a0cd6fd3801c00cb5afcdb3293b6a00c75c266ea3cd1c300c357d964bf6a0c100bd48ea7db92ea9d⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨472,89195,0xcb07523392f31d7000000000000000000000000000000000000c7ab52ed0357c59000000000000000000000000000000000000c19ccf939c9306400d1b344a773c20e700cd5a505c49d71c200d1330b1542f4a8f00cbd9b95a3ebceb100cf7fd0188132e9300cb0c2086782da3100cd95e08288328a400c7d57ac856671d100cb24b267ca1739500c379a746d5af57600c3195cab45042c400b993799745ccdc9000000000000000000000000000000000000cb00cffd1cbe630000000000000000000000000000000000000c79c711ef15052b000000000000000000000000000000000000c17076ce92fcd7c00cf3c7fa57cc1e5c00cd53b72eb20e11400cdc0e7e9853186d00cbcfe4d53ca110000cd198f80dd9d52e00cb059184407251e00cb2b8985689457300c7c62edcf011ffe00c7b35cc7a99c4d600c360e6be242d11500bf992dde8a8b84700b948e7d1c0d9bcb⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨453,90876,0xcbac6017808168b00c9c2fa726873e9c00cb29eceb808813e00c92ca00d29d85d100c96b5b060176e7900c7458e0715c472b00c77153ed501937d00c502f6ff699e1bb00c3e89d9701d519600bf26b8f2b3c87c500bbcc876a3a1224300b50d45d44c411a8⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨299,92910,0xc36295f4c5dc74100c36e1b1a1a19b7900c375ac043e9f25100bfb22009970b70000bffb5d1637b81cc00c1128c0507f2b5874b7cfce6510771f000bb1363b09041f3b00bb6e9f72225062d00cb6b1461402d3fe00c71c02b349418e900c9e7932b8755a2f00c56f1e7f1c0cc7800c91ae61f219c24900c37ad39fa0394f200c70976ef03f4a6e00c11fc987693c6e300c32ca88b5551d6b00bba6755cebaf2dc00b9ec96c504bf52c00b18adf09b3ca28f00c3695ef3d4e74ac00c374e41929248e300c37c75034da9fbc00bfbe19b80a3153100c103ab62556effe00c11888dc4185a6e74b90a00521d161a800bb1e7579479d96c00bb79b13ad9ac05d00cd7b145f29493e700c7208d988c880dd00cbfd0f9fca6461100c57514a480c9f7e00cb275d9330cf4e000c3819c9eaf4425e00c91529b4bc5946d00c125c65ea2cf5fa00c539e858b92c59f00bbb18725a30ad0c00bd0125e4f1ae70800b1a98bd017c4279⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨623,94544,0xbf9d1a94021b55d00bfa9b2c908334430000000000000000000bd09a26defe1b7800bd3376db4acdd740000000000000000000b57e5e7c958349c00b778bbf0ac9f77300c7b0ed105832e4e00c35037d6eaa2f9900c71de48ddb6ccc100c1ab56c8029647300c5471f2e32a3a7e00bfb278ce71aa8c600c33508ef48a410100bd4f599a805415c00bf810b35ef7589800b909cac2574805400b74b4a8fe7a09da00adf5835b3b3f72b0000000000000000000bfae55cccb8405d00bfbb162ccddc7e40000000000000000000bd1985ac67fb03c00bd43d4fd3c97d4b0000000000000000000b5d3549d8ce332500b79fb883404be3000c9c40102b895e2f00c35b924c4a5782200c92a7dc83bc02f700c1ba8009141d97b00c7558985f3ceee200bfc3f78ff1f72c400c542a73c140f8ad00bd6005b78030be300c19202fc67eaef800b91e54246c396ce00b959e3f10f0da9800af3a00b91cce411⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨711,95014,0xbbee895b1cd8aa7000000000000000000000000000000000000b95c916ed344906000000000000000000000000000000000000b3439849a26944f00c3f7db4c149484200bf867d1acc69d8200c34bba8c039f81d00bdef7ce909137a300c17c49d0e6029bd00bbfa0c4cce4090800bf6b8cc8a99fd5800b9881d0a5f5c0b100bbd2012a1fa7c0200b51c7e3a4d8f08e00b3939f042da819c00ab0f4b7dda2627e000000000000000000000000000000000000bd0883448e2695d000000000000000000000000000000000000b97e00a5116d218000000000000000000000000000000000000b3989b186706b7600c70707b7036e57b00bf9c26870b9bc1800c55a58dc7f2861300bf067f0159bb38500c38d0bf1a2a569100bd0e6f7797c8c2700c17b9214e15968800b9aab364ecdf9a100bde68a4742dcdca00b5490809bc8113800b5a5685e14cb2a200ab6ea89224817ef⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨813,95025,0xc3319ac58a9189900bbeb6b546bc6edb00c1924f23b0aeda600bb39da12b1722df00bfcc5331dae9d2200b943c9032e445cc00bdb3362fe8fef7900b5f2c80beae889500bb0b23f9f4f9ae100b153a0474f3a19400b1c5175807d682d00a77b5eb7ee51898⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨469,100311,0xb59a8741886195800b5a79e5ee5f1a5f00b5b0374977fcab800b1f5c150d0be95200b3216b22e68e0ca00b33760ebd195f3974ab4fb66062714a500ad56f53c7003ebc00adc4dda1c94c86e00bf14ba7a0de714b00b97848d942284bd00bd590217020ca8f00b7c4150cb05a35a00bb75f37db2cba1300b5b612c1ab0139100b94e98abeac0e0300b345504de26432e00b584f4dfb3c8fb500af0410ab934c4ef00ad82cd6499c7ab300a51342cf3cf56aa⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨311,101128,0xb1f908c7fc11b1100b303c2c1c8f16590000000000000000000af470504faf3d5a00af74d79fab013220000000000000000000a90175d17227ec200a9d6787d87fa66c00bb53a8e82eb5ecd00b5c71d46a6e17a500b9a4db8b8b920e500b51029c1e3019bc00b7c88e4459ffce400b308ce2f7f497fe00b5a0f0fbcce125b00af935509752ac7200b305a3ccceab39b00ab4990590167f8200a9efaa8a56f184200a1505b9483202a7⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨366,101179,0xaf4002ae891964b000000000000000000000000000000000000abbde348a03bdcf000000000000000000000000000000000000a5aaa9312cdd57b00b7a26febf504d8600b3162e1ce57179000b7038856cbf16ac00b14d94134370c2c00b51b048e24b5c9b00af46ddc7bbaf1cf00b3049a23de93ee600abef6c370a193e200af483b7fde82d1400a765c3bbfb1e6c400a7279edc7ad3224009d6f57644053166⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨447,101431,0xb505a029484b8ca00af5874b4d393bde00b34364bc469e1ce00ad9b4b36a21174c00b15e041e378aecd00ab8e5599987212500af3b6a99f8f6f1a00a91f24a7f054e8b00ab75b9121227f2400a359e490974f2b200a348227bc7380080099646cfb797076b⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨302,102646,0xa7b8e6af0ebd2d300a7c6ff20a5ea05600a7d0410cd6c73d000a5025b8f97f665200a52af62445bfb7b00a54218d4fe4778f749d3a07cd208a010009f4d2a6a0717937009fb83d3fdac103700b147c1ba0af650100aba8d330c7d6d2e00af8f21db2cec51200a9f26ed5914445a00ada5fc1ec511b3700a7d68fa99d9c9f200ab6e496661455ed00a550c728adbf6ec00a7954d5d6667dca009ff9c4e8a33c782009f7cdfd6eec758300970287d5bf43706⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨275,103641,0xa50bf72d185f5dc00a513c0879a058600000000000000000000a14d158dbb64dcd00a17ce1f5e36af5e00000000000000000009b02021d50db3f3009bcefedac9da27a00ad8edd06b9fdc5200a7ff31096c302ac00abe1df3be0dc4d300a729d4f77b1d7e300a9fc5b912f8953900a5192ccdd7b125a00a7c15ebb73b560900a19cb3b1303006f00a50ea48676d2fb0009d434def1e23de3009bfeac64b26316800934ae33f916ba67⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨341,103784,0xa1503d739f782220000000000000000000000000000000000009dc517f3e7db28e00000000000000000000000000000000000097af2e5e300098a00a9e622a12bd6fc600a53547b39d6fab400a925c9372e0e34c00a3691cd76671c0c00a7378cf78b3ac9900a1578e11a57a48d00a5166a086b393e9009df85b01bf22e1600a153eeddf71389d0099638cd80db4928009933049709509b5008f7076b2aed51db⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103963,0xa72c9cb56fbb5f000a17b1987c3245df00a56a79f2eb973cf009fb96a8eda09d1700a37e69cb287adc2009da0719bf581db800a14ff766ae0bd18009b24b0f6099d115009d858762085301600955f64c3233d190009558a795048a850008b508653d5fcad8⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104681,0x99d153446a168a60099df6ee7d48b3580099e8d921a69a7770097124854294f8db00973a33c237fd35d009750c5037a0de64008f442722911998f00916c890890a5b4f0091d1f8802e25dcb00a36ff4b0880ac7c009dcebc346c5b01a00a1b77c09f1c6f44009d0a37c1f5ebb18009fc86f3e00813190099ef15422d41c96009d862405b72817c00975ef3bcc6c2f3c0099ae552d791b311009309271facc182500916fd0e49fce4f90087eeecc1be4d703⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104967,0x971cbba1410e4b6009724aad90023d0f000000000000000000093666f194900da90093968df4925076200000000000000000008d0d929287dadf2008f013d63ccd5394009fb6b7f1d4d7780009b138c04c955ebc009f05dd720af083e00993d678cd61b5ab009d11ca31350517700972a1c26bacb70d0099e14d81137e28f0093b612d187e4d4c0097230d5cb5029ab008f5d30c013ab679008df7f5d2cf7c90e008544b39fe65c9c3⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104407,0x935b4d0339140710000000000000000000000000000000000008fd255b649d13b30000000000000000000000000000000000008976f2df483f4d5009d00c43061c5be8009742bea13325d0b009b3426e0f6e11df0095764a534a3391000994505be547366c009362b51e0f420de0097211a8d6208b6f0091034e3d87c25f300935e808586448b1008b62324f0e3ad420089a9e167729f7b4007d25619c051e113⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104266,0x9925bb47bc6a56a009370fd66843e30800976032b46af94ec0091ab004d1e1474d0095709063072c92a008f8e38aa9dd85f000933ec16708c9813008d0ec9a18f9c35a008f5d620b28957270085d086ceccfa1d00081a160740f6f57f007575855f51d2b13⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105520,0x8b7878628524c58008b8ae1da600d6dc008b954ea24e1a199008764ec920b332700087c12f655bd3b6b0087ee9b62f4549f6007d2c05289d47278008162351227ffcb70081e3b2e50be4a73009549546b09dafb3008f9b9e54ac01f82009383c4e4d96c7cb008dd161f1655f8a1009186b6f181e12a5008b9c691654213cd008f39bb5e9cd946f008905a6b20699aa0008b1f476035794c8008318206dd19a95400795bd2a39e1067300000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107462,0x877fe98b2f6966e008790ba0b7f004320000000000000000000836dae5a5b82fa70083c97bf6d7a2547000000000000000000077c3f9cdab61a9d007d6d3f5cd8931aa00915d5aabbb60330008bb14c210afc04d008f93450f557c34d0089df4a24fd57124008d8cedbe3c1335b00879be4472079c73008b3b08a740167610085010ec635c65db008735d4610cce652007f21201add4a82f0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108729,0x8389c637b3b63490000000000000000000000000000000000007f9669d76923a2900000000000000000000000000000000000073d21035ad95a91008d645c327da5f910087b7c9bfc64ebda008b96a5d47f9f89c0085e0bb99744bc3800898ba30d93fb9ed0083974872ccdf572008737cb5238638a0007fec3b138adb47c008334a6d6d873d7a0079b4a51f9ca54b30000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109710,0x8962933fde273240083b3e77252f947b0087903b6bb6204590081d66725ad0878800857e1ed39a8701b007f832c3baf468f6008320c2fc1d925dc007b9fd9383c9c750007df6eca6d2f3bfe0071169580f7f6d770000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 689294023191091170237181843866630901275081319956356778753693032

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N59
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
