import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N33

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,33,26⟩
def factors := Factors.ofNum 5314 9934 5998

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d537fe28a024ce100d537fe28a024ce10000000000000000000d737fe28a024ce100d737fe28a024ce10000000000000000000d937fe28a024ce100d937fe28a024ce100d185fdb2c82e01900d137fe28a024ce100d385fdb2c82e01900d337fe28a024ce100d585fdb2c82e01900d537fe28a024ce100d785fdb2c82e01900d737fe28a024ce100d985fdb2c82e01900d937fe28a024ce100db85fdb2c82e01900d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨550,65538,0xd5c14db798db909000000000000000000000000000000000000d723f85d5942a7b000000000000000000000000000000000000d750b55fba7a6fa00d9056c67e535ed700d3fc38bce73547000d95cee63900b0e500d5534d3770f236100d9d108f0ed8934100d5c1cf6d7611b3c00db34b022259aef200d7259b34eee07bc00db907f168714f1600d75cd560e693ffc00db9e1391c93f65800cfd592679123c38000000000000000000000000000000000000d90e3f716910c81000000000000000000000000000000000000d95f0f35c5f2db5000000000000000000000000000000000000d9942ee65d1eb3b00d759dd02d85e8d200d731dcc8bf085bd00d7cd98cb2c0024d00d7984c7293b034100d933752d6166add00d90e8e16e5c8f3400d9979c0084c65d700d9610b1e13716f400db06967953b38d500d9a2e2f5c908f3600d9f93b41f5a274800d1deabc97a6b9f3⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨812,65538,0xd975375f0f040f400d934c2e1be299c000d994688aa24091400d94ba7357e1692500d9a3ab9dc16558400d94d9ee777755b100d99085b44cd489200d9265ad28cfe8ee00d9295dbbbe1913100d71e01ea8c7d97a00d332da8575e9f6100cde208ce37c7351⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨452,69742,0xd79148bfc6992b500d7972fdb1faafe300d79b104ec51d6ea00d5c33b213b16c8100d5ecdac51e5430400d702491aacd6d6700cf39d808529505200d1e32b6aa67f1cc00d34a1ed52dbcaf600dd4daf97153a95b00d92319c1560a13b00dd303830626917900d904da746bf0a6e00dbff65383643b0200d79db4755b147d100db76c994c35bcd600d709cf7676c709700d98bebbdd9e730600d3804e13d7cd00000d1f3e685294f69400c91db69765fc8c000d7923b0f03ad42000d798222a5cbf14d00d79c029e023185400d5c49f4886aeeb000d5ee3eec69ec53200d702fb2e52a2e7f00cf3fba3dffe985200d1e61c857d295cb00d34b97629911cf500dbc37a2c4dfe5c800d923b3206fedd2400db9cfc4f8fcd37600d905688e18fb9eb00db5c43ad169bf2500d79ea6c4982893c00db007e3cd20802300d70a818a1c931af00d910199ef9fe0c500d381c6a143221ff00d1409575c60ec7f00c92578bc522d2cd⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨597,77561,0xd566c1d1614bfc600d56c85d9b52b8b90000000000000000000d35b32f24b7e3ba00d37b2b745c40c6d0000000000000000000cbbb832656f3ac800cf20580961a44a500db930a4189644a300d7527a7ded60d0b00db485bb36a8afdc00d70d6d3769e58e500d9e4b348d04252e00d570801d725b95400d933750261906d700d390384e91a5a5e00d7112272c4c05a600cfb1c709bfe426700cd89abcd56ad18200c53b3bd384635250000000000000000000d56890807521f9900d56e575604e29da0000000000000000000d35d5953196ab2100d37d601bf2c52420000000000000000000cbc608cb5a55ae900cf236d6eada0e9800db12a56e96e40f700d753f7d23906d1b00d9c16e4adf9393c00d70ea97b8cb494300d94cd6f5048966500d5725382679dcf800d7a878988f55afa00d392760559fb27500d57af00cd8b3c0400cfb5236ad2fb57800cd11a736faa3ae700c52bfb8035e44a0⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨623,83045,0xd30f226b06fe6f2000000000000000000000000000000000000cfdfd84ae275db5000000000000000000000000000000000000c9626aa00de63f400d970e7cf98a0bfa00d52de8d8762613300d9179c8592f42f000d3bd3292e2ce90700d77a689a02c832c00d3131b11562d5f500d5afde5949e2ae700d1043b0f04abbd300d347d1d11aa770100cb8e571e272636200c9b6e026ee6917200c11371fa1fbacd3000000000000000000000000000000000000d311419fb5f1d3e000000000000000000000000000000000000cfe42139f7fbda4000000000000000000000000000000000000c96814219bc8c5e00d7f92ab0edfa16100d530050e8e8b31100d780c7ce68e630a00d3c06eb812beb0900d7055897314cfe500d3153e798967c5300d52c226592942af00d10672a67a1709000d1cb0568ca8231100cb922dad719116a00c934f78e0a7395000c10e9ebf4d19c3d⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨696,87310,0xd5848b221c5433900d1ca2c7513a1d1a00d518513063dbf5900d13e33a0bfe126700d36274c6e702da500cf67f7edb5a432100d170acb8b41eb3400cd25f3af0fed2cc00cdd8f02270d39e800c7150ddfc19273800c521a917f8ee3d400bb7fa6491d3b74a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨580,91256,0xcb7fa0796ece6d000cb8c5d5e29db07100cb94bb07865c82200c7baec5f241aff400c907073dd73f57000c91eb65eb55a2f140bf5d55b739829f600c1dea79959e78ec00c3451767f39fa5700d37e45eb2255a8a00cf2d59bb1753db600d304c541da62ce600cd8b7221a458e1f00d131d84949f30b900cb9a6e210b263ce00cf1ca311f73c0ec00c92dbdd05644ebb00cb282b542dabf6e00c379946b84d6bc900c156690c056f73500b7e70462dc6a47200cb82e71025a556000cb8fa3f4e0b1eff00cb98019e3d336b200c7c0b2f6c7e3a8f00c909ea89a923abd00c92199aa873e83e40bf79644a0206c7800c1e7ed88656adbf00c349ba5f79614c000d3741dc94a1545200cf2f6c55c9efd1300d1ff0b262a0cc0900cd8e414bdb6c67b00d12d6d58240714b00cb9db4b7c1fd25d00cf1be8454db0d4b00c930a11c282940900cb31235d6b4c9f200c37e37630a9863200c15b6eb43304f1800b7f3fa9ce98420a⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨623,94436,0xc7a47304e081eb800c7b22e13bcdba030000000000000000000c3ed0ca5c1e4d6d00c52401e85dd9f630000000000000000000bd0421ad673d8b500bf2bce0424b51df00cfc640e8cb5590700cb611265104f6f300cf2b34b6417493400c9be6fbd5c2228500cd51f8eadde934a00c7bbbf7956c8a8600cb3481281d3e04200c542647cf4c8b9800c75f651595a1e0d00bfb9af8b4ea61c200bd9ae42bdec137a00b51ef00b8b99fc90000000000000000000c7abedec0639b4e00c7b9bc5f50804370000000000000000000c3f9614b07f39f100c52a67800dcec480000000000000000000bd1df6a896782f300bf377af9da1f64b00cfbb428653a6fb100cb663a08a2fe24300cf25f712bea45b200c9c5468aa546cf200cd4dc8279e2323500c7c35afb25f248300cb339e0b245a58f00c548efb0ead2f7900c764ff397d9b7bc00bfc63c4203987ab00bda0301f8e0dc9e00b52b4fe70e14219⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨664,96043,0xc3d2b94e16fc152000000000000000000000000000000000000c12afe69f092431000000000000000000000000000000000000b99cb651dd7138e00cbfae606f1c7faa00c78736b48900d6c00cb48c6b8fa3edb600c5e75130fe528a300c96ecba663cdc9500c3decd69f65156a00c74e993c3b43a3200c1583089c648bff00c387f3fa65ffe9a00bba6631e5e9a31000b9cab44f6eb3ba000b11397139f844c2000000000000000000000000000000000000c3e922e2e94a4f9000000000000000000000000000000000000c13e5133bdd5ec8000000000000000000000000000000000000b9eb3f0f6ec372e00cfb211aa425af7300c796d838f9eba7700cf1989ebb68a83600c5fbb3058f3846a00cd3a1873e3c6e0500c3f55cde2435bd400cb1e86480bdfd3700c16bfe2c7044b1900c74fa37494083cd00bbceb08787b35b200bd88cc976513f7700b14a604af24946f⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1566,96752,0xcbd81ced670fd3400c3c5b0537beb33100cb2fe90d20d315400c319977150137be00c94fa3cbf0fa8eb00c113d6e7844700200c72c2d1507f0d2600bd816ddb5bc4e5300c34c35d9454608a00b794b553aa8af4200b9754a796566ea100ad3f8bcfee5ac39⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨917,117276,0xbf06d17a785c4c000bf1179b9316315800bf18798e83ccc6d00b9e400df64315f000bb1fde8c426163900bb3a010af97b2f140b17bc14eb2285f500b3cb78d0846bc3f00b53700c554321c500c92c7822a2d531300c366b634839011000c73ef252f91921400c16be36d4ecd7e000c51ec19dfe8433900bf1d3e521a8b07700c19e236e39bd7df00bb4a969750a161900bd65b282890f04c00b568bd36e6bfaad00b387a2dda2bd2f000a982a6f6c85e922⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨296,114564,0xbb0c7913759015700bb169dc009549900000000000000000000b709bdebc5ac63b00b73bbd8c622082d0000000000000000000adf614b79564f4500b1177b6d26aa56500c51eceb2a362ec300bf527efc311d89c00c3378c459ae032600bd5ffc0de95316700c120ce756ae1da400bb1db489aa006b300bdb6ad93d05881e00b75d26108d136d100b9ab9ecca8fff8a00b19e7b2b98d735600af9abae2a36d1a300a5a66e10ca19207⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨321,112876,0xb7212b4538f83ee000000000000000000000000000000000000b33e30ae58682f4000000000000000000000000000000000000ab780f761557c3e00c11d6cf0503eb6200bb50a74888de44400bf3b3a1f54f937400b964bdf3032609c00bd2b117ff1880a800b7296d99798ae6f00b9d37cdb2c0ede400b36f9b0faba406d00b5d8af05eede39400ad81674c5747f6200abbe09d46654b8c00a189a55fe0046a4⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨343,112055,0xbd28255bad4a97100b75bbacfc174d9100bb493ea22dcd20300b572ea695b0711400b939b6c61882dc900b3357952adfc37000b5e4dc7f12a430700af6ab5ce770e42f00b1cdf4ee1d5a4bf00a9195beb1e8a35300a7a88bc1c55cf44009d2c27b2e75957f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨296,112703,0xaf21335742ccff700af2c26d00ef9fca00af33580d887b37500ab0c139a9724dc600ab3f5db58a86ff800ab5c9710625423d40a15fdb711062dd800a3e20c2a3b59bda00a5481ed5ad429b400b9387bb4549b94300b36b0f890f875b600b75829cc91f794900b17e76d6f873c6400b54175d435635df00af383e7a39442ec00b1dc6b7323e7f2300ab6f2276a9647ea00ad95f2a35801b2900a57d6ca1f0f20c900a380388298efd0100999349e5b2db330⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨246,113537,0xab2ce62b7a2624100ab37c3b9883cbd00000000000000000000a724f0010fccb2e00a75ca4add4ab74b00000000000000000009f07a9e6f491c7d00a12b274087e35d700b544180f04f246300af74b83ba9019e300b362d410a942acd00ad86b484921fbb600b14b4d4d60c696100ab3f59baf02412300adf5df6be7037ff00a781df31101d06900a9de2fe6c4c8b5800a1badb8d8ebce47009fd07908bbdcddb0095d7b9d19934c88⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨270,113601,0xa7457ad590b2a38000000000000000000000000000000000000a35ee2454e9beb70000000000000000000000000000000000009b995e38ab67fb000b150fd37a72052400ab812e093bbec7800af717a4ed56af6e00a995144b6d0d72d00ad5b80f28044b7700a74e89637c1375a00ab0bba9b0a62f6f00a395c7cabc3110500a70908e526c5077009da252086100b56009d03883347d1f150091bf81f4b8dd025⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113585,0xad635852545343800a79391ace46ca5c00ab8590d7bac144400a5a85f98461a6b000a96dba4f9495ff100a35cbf4d8ce2adc00a715f5aa13710db009f91b19a7caf22c00a304c86c376a18f009936778e744a0080097deebb4323b9de008d498b0a1caf115⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114247,0x9f41556db96641e009f4d25f6d39e079009f5508631bd8952009b263ff1589d500009b5d093cef251e0009b7c0206fb461be00911672667bf1daa0093f0fb0b1efebb70095521c932be347200a96f24a07a1379200a39f4aeddf1e01c00a78e2d2cf57b1e500a1ae9065975e2fa00a56e2cda5debd23009f5a410cd08690400a30aa17aef4d689009b8f78e2c51fd62009dbcbfe77c8d2ca00958af419d581f9c0091d5e5815eaae9600837882d3e5a37c6⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114917,0x9b3c8c07c04c325009b484ecea0aa1f900000000000000000009725f74fdb4116a009761bd726d710fe00000000000000000008bb0a524c4d48cc008ff2e79b3141dd800a568c1abd130cce009f9686056d3dcef00a3852d33cc7bd14009da38923d13579d00a1654a7d2db9037009b5069501f72693009f085c6debbb0bb0097890ef52fc97f70099df3258ba995f100918e9bc741dde1c00892fb3e2af4b6df007b1c4a4c6b66292⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115011,0x973ef1e263824e0000000000000000000000000000000000000933c0fd523fb66f00000000000000000000000000000000000087ab0add2a2817a00a15ff393a3827b5009b8c723704b43f1009f7ba1519ec80380099995877960a780009d5d14c48126a3a0097485c6ffa2b998009b0309dc71140ce009375bf7e19bf58b0095d54e163fcfd6a008d223b3f7ea3ff8007f1f843a5eb695f00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115339,0x9d56016fa0fb57e009780c57a5bca17b009b6f15900924aba00958a96be2c472e200994d26ed5994f5a0093355572c95c6250095db821492636c4008f3ac7d79e7be6400917885ca6188bbf0083f04d11709cc450000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117117,0x8dd990b37d6d0e4008df62b6fef7d764008f032ecc0e760ce00892c1ff1b3c1fd80089975ff56613f440089cc2d11bc7d067007b32a009ab76ca9007f76f4dcd87f955008100a718d5f812c009943b555de6f62d009369c80518829ca009753cdc6032b5c6009168701046b28c10095260a72440e078008f08b359c82e99f00917ad20e2e5bcfd0089ed8887543f07c008ba0c9d507cb9590081298c58baf787a0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119801,0x8987b4b3806004200899eec552658a22000000000000000000083b748bed049a7700853cc2f5d75ad4a000000000000000000075cded164ac7a05007b82a4b7657105f00951fbe7e24569e6008f3e69d7970d71c00932668b46249277008d3403385a35674008fec00182f97ddc0089ae4a0be13bd53008d32c1a099578b1008578878bea1fbd9008768a93ef567516007d32d28b4a7a7870000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122114,0x854256751efe84e0000000000000000000000000000000000007f8012b9f660eec00000000000000000000000000000000000071dc52e397aa55e008fe4c0ca9a4de93008b09f2fa369047d008de5de94ec302930087f6cbe62c3a23d008b8b6e4bfd5984b0085528777ad542e10087e14db8fa20d8c008111fd7baafe5c000832c4a07af4ae3a0077ce392c91d9ab50000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,124099,0x8b872f33c8274b50085aa25373151986008980fc23c2ce44700838a5bfe5d02e58008730e6ca7059e20007ffd644ebdf86c700836384f38de5dba007b594e58fef8db2007db19a5b5d2824e006f1cb7923b35bd90000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 6860444629350382978626711161007881753311410188532997605842462895

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N33
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
