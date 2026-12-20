import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N30

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,30,31⟩
def factors := Factors.ofNum 5432 10352 6137

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d5451ee98c8b94100d5451ee98c8b94100d5451ee98c8b94100d7451ee98c8b94100d7451ee98c8b94100d7451ee98c8b94100d9451ee98c8b94100d9451ee98c8b94100d9451ee98c8b94100d19666a3efae79200d1451ee98c8b94100d39666a3efae79200d3451ee98c8b94100d59666a3efae79200d5451ee98c8b94100d79666a3efae79200d7451ee98c8b94100d99666a3efae79200d9451ee98c8b94100db9666a3efae79200d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨649,65538,0xd5bec27b21aa2e200d5bf80de961647b0000000000000000000d720294614c080f00d722bd5219b73a10000000000000000000d73b1f52569911600d74eef27d35f54600d90461ad1e0fc5400d3fa360363d6e4300d95b8ae2d88f69c00d551f5e74fa49ef00d9cf2c103cb3f5200d5c00294734c6ae00db336abddc44b6f00d7246029af550e200db8eac56470e20d00d75b0f28ff78e4800db9b1a8a95cc33d00cfa6bfd6d6943e90000000000000000000d9183d152a378c000d918b5608106d920000000000000000000d96951f7ad393da00d96c940cdd7f04a0000000000000000000d98a50c58b3172300d9a359e7d25dfbf00d766fadb275f7a400d73db79155eeb9900d7df1afb1d1a0ff00d7a81fcfd47b5cd00d93f1c6118d452600d9190755298bcdd00d9a702287bcb91300d96ea5544b0ff6200db106152649981700d9b2ac594d9849900db05323886ca8ee00d1c03dda391b844⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨812,65538,0xd713cc6f9406e65000000000000000000000000000000000000d5df8e073ec5d0a000000000000000000000000000000000000d386440780e284100db16d2dae622fd300d700231fde3842400db2da9ad54c176d00d713233eed3f2c300db3861d37d9c25f00d714b72041e51fa00db28ef78ced454000d5e7cf6969ac76300d9b79132615364c00d3d805ba81889fc00d3be1f9bbc40a2f00cb6f333414d890e000000000000000000000000000000000000d959f898c39035e000000000000000000000000000000000000d92c88282d09105000000000000000000000000000000000000d5e5a0a8bea53ca00d9851b79d26209800d941869dae1d6d800d9a59b33a82e37c00d95949f29de557100d9b55b378959d7900d95b212b074687400d9a0ea907cbfc4f00d931bf77f3a44b700d9344ec615e094f00d726787738fb92600d327f7d1d849e8600cdbe5c9fd52c2fb⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨536,69790,0xd982fbe78dc967500d92d3778ca5dc8300d961e4f8b718da600d90dc90788042a000d92a50623b85f3100d7ab49878ea104a00d7b6f4a4f24772b00d7108d678d8eb6800d5cb4446579cd1400d35288d85863d1900cf0b3547348c3ee00c91901f2662fdeb⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨415,77899,0xd560e550a2c520000d56874ad2392ae700d56d6bc42c0147000d338c4721fe654100d35f4ed6bb9e39500d37544932e70f273acb3aa1b185b7ce900cf0cf08d4fa1fbf00cf75bc44bb3f73000db9e609066ad88200d75b73f93aece4000db4f59ac5f952dd00d7124e49d123da100d9e880d8e8615aa00d570cdc05a8b4ba00d92d7abcbab3feb00d38333ed559617900d5f906ede493b3700cfb5df0de32fe3300cd6d70ff6f21d9a00c5140ff0a3d522600d561e04722e5f7400d5696fa3a3b385b00d56e66baac221e400d339f8634975ffa00d36082c7e52de4d00d376788458009e03acb47a1f16f890fa00cf0ee38330862c100cf77af3a9c23a3300db2657aebc0fef100d75c437e98ee7a400d9de96ef0a7a41c00d712f855dbd6d1d00d95df56905d388300d571c8b6daac22e00d7b2cd681f9313600d38467de7f25c3200d56fa720f95dd4c00cfb7d203c41413500cbfd40bbc793a5800c517532ebcda332⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨647,83649,0xd3045603cd98a6300d309dbbe07f3a310000000000000000000cfaee69d63ffcc400cfe1af5db924c0f0000000000000000000c7d1781584d6d5f00cb3f6a77771b1ad00d97120592b81fba00d52d41932fa34e000d91597d266f4b9500d3b87fd5d7a21ff00d7746a5ef475f9200d30daf1c8855d9000d5a74b65620a28900d101a9620bdd4aa00d3492a5a4dd5c6500cbe85a1f555d2d000c9936f609c360f100c1305c076eca2a70000000000000000000d305daa3393c66500d30b63444c9ff860000000000000000000cfb217273bae95800cfe4f897a87c69c0000000000000000000c7e1f7c05a7174800cb4351a2682dc2200d90780f3df527f500d52ec2722df29c000d78e50cc1d6d8a400d3bacc5da65204e00d70c2aef63cd94800d30f389ce5e5bca00d532a3d0138a32500d10355d4440ce7900d1e075f336d2a5e00cbec9f5941a2d6800c92677c1775939800c1327ea4b0a0980⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨688,87316,0xcf612e313bcc53a000000000000000000000000000000000000cd1bf30e5abddd1000000000000000000000000000000000000c57511184962e7d00d71750d7bc94bdc00d1c04afd861c86a00d591b63c631001800d1389210662413d00d3fee5a5c3f96c800cf6779c8f7f215700d31023a6e1abbc100cd3923ec85af23b00cf7dc9c9255c10700c7b5908ea7f2e1600c5bbfce567926ae00bd0ea2388d0da91000000000000000000000000000000000000cf64647344c3681000000000000000000000000000000000000cd1f0c4b78a361a000000000000000000000000000000000000c581552e619000500d58ffcdcd02fbe300d1c3dadd641dad000d5212dcf13d493800d13b2ab9efa991300d3712d3cb7a185900cf6ab751815743000d18bdf6cf0cf25900cd3c5acb82ddca600cf182fc982943ab00c7bc399f1bdf61c00c54800c11e1037300bd126c303d286da⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨754,90197,0xd310b53529dd95800cf305b921927bb900d17c706260a3ab600cd97ccbcf5986a000cfcdfdd74ff1c7300cbb82519bc8df0100cdcb45bcdd573dc00c95309d4ef0e7a500cb17747cd3292d400c32776b84864bce00c1313f84412e3db00b77363e1cb88dc1⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨635,93217,0xc7bf3213fbd620c00c7cec546c66387b00c7d8fff44f22ce200c3ef2c45214987700c52787527c4f28300c542d86ab55a35400bb65d5287ee628300bdf86adc6032d3200bf57abee87daa3300cfdd2c452dec9d700cb74e60901582b200cf3e48d87375bfe00c9dda2518046b8300cd6b2f559c3ae2700c7dff80ac22d19f00cb476df2ec94a0700c5542dfbe1d548700c74600bcaf01adc00bf8fa5cd2bcb0be00bd54daa5f0f4dca00b3dc7c87a3e4de900c7c2fee25b11d3d00c7d29215259f3ad00c7dcccc2ae5e81400c3f5a9fd3baa55800c52ac62e897f8f500c5461746c28a9c53abb838b2d26d253900bf011af78f682a600bf5c9177e72963f00cfdf0ed3f34cda700cb7769b71498b9300cf41ba4f12f44a600c9e0f969ad64da700cd71479685d7f9a00c7e3c4d92168ccf00cb510f6a97b2d0700c5576cd7ef05af700c75b3a2e046b2d900bf948b568b19cca00bd6568bf593a45f00b3e8f9ba4a3d8f6⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨583,95814,0xc3db51477a8367d00c3eb99bd86e8c920000000000000000000c10c1e8e8a3a5e600c13ff312378f82b0000000000000000000b90cf543b1496f600bb37f13d91bd42500cd0db426e5ed13300c7a0bc816eebce900cb5dd5cef9845d200c7030f174be350d00c9837c6b65e643900c3f6f475c60f79900c7595d0de41c3e000c1629896e775f1000c37b621ca954b6a00bbceae703cbd81d00b9a2c1df1f965e400b116190a7cb05ed0000000000000000000c3ed00bc073e88a00c3fd5fb11216dd00000000000000000000c11ad99d6017f1600c14ef0bd514b07e000000000000000003ab95c592f8a9c35a00bb537af3d09dd2e00cfdbab3a9a839f200c7ad3577a10ca3900cf347f4b448879200c70b28ed88113f600cd55b2f7b51bce100c50464de70cffc000cb308dceffe7e7b00c171c086c2b8a5e00c74e8dc4c65274300bbeb247405c40f100bd714676821ad9a00b13f7604389fb87⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1292,97088,0xc1012f1e6a67c18000000000000000000000000000000000000bd3ed95e6f1b7c6000000000000000000000000000000000000b5a21d3719bf3a200c9223ca81b7c28500c3bdf78b46fec3300c774103a1e02da400c312258b185c4ff00c598a3edc437f9c00c108299a0df278a00c36d749fa0d0a8500bd71b3595c2ad0300bf9fc9e284b60d500b7b2a2a1aefe85400b5bb879b235ffed00ad06945bdf15c93000000000000000000000000000000000000c113852f8aa41d2000000000000000000000000000000000000bd5f2fc184c390a000000000000000000000000000000000000b71fada188b745800cbffe1fa7c7979100c3d74c7cba9faa600cb48194f3ff703e00c322c57f89ec9ad00c9685a8eebc85c800c11aa7cd34fd22500c7424597c41000600bd92f967b88705800c36ea84780878a400b7fb05cc4a0610b00b9871ed50e71e6f00ad6f5ec4320d957⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1486,97613,0xc90e4a9c89bae4700c1002cc509a38f800c75892fde59d13400bf3b62c4f75b94200c5777eecce822b600bd3156e70e6656600c34a01da28f34a900b9a4b63210b10d500bf63f2365d66b4400b3c5cecc3fdf83d00b56ec461e93d2c000a949e6153dcea45⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨873,120426,0xbb32e84472b3bd800bb3f81f8b4eaacd00bb47c8858fb19e500b713ebacbf01f5100b7483c34ddf4e5800b7660b169fcd0743aad8a12d4d87d90f00afff204248911ca00b15cb682c8b140100c583eb590efd77000bfbb8d2809116d900c390e30e8d8bb8d00bdb5dbe7eac753f00c15e7afe17579f300bb4d6be0341df6000bdecbb9c67c01d400b778f55f5402a9d00b9a1e3b00ddff7600b195b8b1dc189cf00af9a170df2b7ed900a585e56454df7fa⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨283,117303,0xb7378197dc40b1000b743690c6fb54de0000000000000000000b32d816f9a12c2200b366862830baf710000000000000000000ab033f9c6bc445800ad31412d838697700c16bf73e312dfd100bb9c61a777aa4c200bf821d76091c1a100b9a2b851172ba6900bd5d75580f93fa100b74bbb4814535f900bb03746ab14335b00b38c9f87afbbe9f00b5ef503883d0f3d00adca87874471c5800abaab4ecbd08b3800a1a531af0746d0e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨314,115343,0xb34d7006c102947000000000000000000000000000000000000af65afa0db0bbde000000000000000000000000000000000000a7809a64808fbea00bd662147c298da300b795fd773d00c7f00bb8306e158094f400b5a4eef03803ab700b9672773eed2dee00b35712fd383b2eb00b7127ca04d3d35d00af9df60021d205600b30e60b3350238b00a99ee5821b6d94200a7c7c88cc8d52ec009d7b48d7367f5fe⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨348,114432,0xb970273bf7fea7100b39fa5e54a51dc800b790a4c264c840d00b1b1daedeacbd7700b5753627e5c372500af61652be93520000b319434f1ebb57e00ab91bb3e104f08b00af02a31ea5e89ff00a51c391547ca1d500a3a206993599604009906658d28a2a5c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨311,115179,0xab44383d28be8f200ab50b996141fb9a00ab58f023bda2e2200a71ebb31e843fa200a75789de590e0f500a777e815e731f803a9d46228e2e2927b009fd9fa158540d3900a144f8c023bb48300b58043e71ca77c900afad0ed288a6e8300b39dc03fba29f6700adb98f552c4160d00b178cb928cff74b00ab5e88985b19cd500af0ea924697456b00a78c7238c4445ec00a9b4c6156bba05c00a17ad17296a1c61009f5e7d581f69bae00955647f2faef369⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨259,116246,0xa749978c7f8d5e200a755dc338cbc1150000000000000000000a32f51b267bfaac00a36c3385bdd702e000000000000000000099db52eaddc3cce009d1e9c8343a44ff00b188d3a5d34804600abb1a888433b26b00afa3834312afc7000a9baebb6354b96b00ad7c98b161a74dd00a75e6d8563084f700ab162fb91e5cdee00a394eab25f192e000a5f5d00e12026f1009dae8e25514eac2009b9c196aed86424009186ff3f89c1d07⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨286,116547,0xa35b7582cbbfa610000000000000000000000000000000000009f6201cd4b941820000000000000000000000000000000000009769f141f1ef94800ad9090b707eae6200a7b6fc60f757e5600abab727cb6fe61200a5c0b8f1c582a3100a9858eaaf6bab1700a3658670a0bbc8a00a720e3e284e338a009f9d25eb2c47e5900a30f1e1656841fd009988acb43074e530097c16881e41241f008d662a9fdee09ae⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨319,116713,0xa99c94756badd8d00a3c0cda109b2ff500a7b784db750467500a1c9edc40eb089900a58f18ae5993f25009f6a447e7ce802c00a3235e37b2ec98c009b8b5628b1c9b02009f025fa88f6062f00950e6903738e94400939f014a50510fb0087f2f52c22bd48f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨277,117805,0x9b47e30958a0b23009b54b4c1cae2bea009b5d2018df49b32009719b9de5fec461009751a10c688f25f0097717b5d0d8117d3a8d3f04b0635132f008fc740069cc2e03009137551b24c4eb900a5a9d3f0bf79977009fc9e27db96aebb00a3bfe5a9f7b445b009dcbddd9139bd8e00a18d62311b5f7f5009b62dc841692cc6009f1569e32668444009785b1cca53d9b60099b36c3f4115a9900916a8fe3ad3a29c008f5e1d515a9cd4800854b72b7207f721⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨226,118821,0x974b4ca9d49c56e009757c5afe10e13a00000000000000000009329de983bb6404009365bf459b774c6000000000000000000089d54fe243806e1008d155613a38867900a1ada35b8587948009bc93fc17530384009fc0c0467f1b8e30099c8871caa039eb009d8db315227d3330097607c0866404f1009b1be10ef1dd06500938dcac9054a1a70095f49149661b705008d9eb0d1ba3849e008b9e9ddb91f094600817d5b142c7ed54⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨255,118923,0x935c56072300e6a0000000000000000000000000000000000008f5c1a6ec88712f00000000000000000000000000000000000087665558e9b0f31009db19edcbe3584c0097cad464694b776009bc5771675708f10095cb86741f71156009994d2c5d96532f00936682a5cd83b9000972633f3c2f3a3d008f963ef4eeae6e300930f12bc6e2392900897dd14fbc8edce0087c5b42b278f814007d605ac1b93300e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,118887,0x99bb922a5ba56ab0093d29106e636c8a0097cff249a5b08900091d362963aa542e00959da5957fc7d2e008f6b1133bd10678009328d13dc3a69a3008b8603962e88a58008f03a43a323165500850c2c8657b5177008396922bd0c5d0b0077e9c6f9365d251⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,119552,0x8b4d820f2f458f3008b59cec90eebfb6008b6204163cd492f0087233ceb4204e040087586e693c7c47c00877680a92854c2c007d6c4760ab2bc0a007feb29550fe9f7b008142fe52859c60d0095c4576af79e6e8008fdaaf302fe08ac0093d4f81a7ae303a008dd5ed8a936b38c00919b0491346af94008b6773a26feebc2008f1c2caf433bd2100878966a2ec565ad0089c075bd39e57ed008174179468c2be7007f57e4147a895b4007553cd013778482⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,119901,0x8754101f73f146e00876048afb8b900f000000000000000000083395c753c7b3f3008373d1e68f8464f00000000000000000007b02c913e78baa1007d32fc07591c1c10091c1d69c31a7701008bd777062f722fe008fd1fdc741a91ec0089d31d72dd89068008d9b13462ec4ee7008768b481c38149d008b252fc601e737900839a42c3ef03067008705ece9c8a0e23007db96cd5e5e5440007ba5e54a5326af3007195c292cccc2e7⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,119304,0x836254dc200e9850000000000000000000000000000000000007f66531d630d66b000000000000000000000000000000000000774501c89e53998008dbc890182883f80087d22c52fbf2fde008bcf2c709cfebfe0085d1735a54e537e00899d568a38308f700836c47eb9d7c75600872d1c6cfd7dea8007f9ffb2ce0e1f47008317b67046d1e1d007988545e6fcca9d007728c353fdade0a00675b370aea52d24⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,118848,0x89b5e080393cc700083cb5cab0824d7c0087c96931d4b98bf0081cbac319d7df05008597c5b7fc90ab5007f654bd4ef50de300832402e39e97371007b7c8396d0fda70007df44452e49b31b007384647e0fc41ba006d2a950aa3a78a8005f0d2cec5567689⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,119739,0x7b27bde7b229da7007b3842f89274006007b419d7b592306e0075b473960b9618800771b0c8590f7cd300773af66af6136090069e4fe7a4c0d4f7006f2610ff4c1b16f006f9255b2ad1bf9e0085ac05252ddddaf007fbf91173bce3820083b9745961b930e007db821711f9947100817d6e808d41e5e007b47fd0d8d9a22a007dfdfdfe6074a7400774f1fc3bae70a500796260425a16394006fd257a2382c706006325a2b6694c1de00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,121323,0x770fb815a7708e100771db552af4fe760000000000000000000718cff35f10e851007304472bd0be7af0000000000000000000656d516ddfe83eb006b2f3b6999e496700819256fddc52162007ba2535c41cc901007f9925b8b7f59c200799500baf5c532a007d5bdd0d807b878007726fa6c4f98abf0079d0282d413520500732a590d34712ae007563c3b0dbcd8c7006be0fb622279c550000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122319,0x71fc6b89285a0110000000000000000000000000000000000006d9b6782c82a1620000000000000000000000000000000000006178b460463d944007d704751289ca7100777d8cbb49f3a14007b73a078bbcd9d300756e8b8d0d15502007939e10da83c14c00730899d312029110075a39f70a34f0f6006f04f0863ca41fc007150dc13d1af86c00676a81ca1e0c3b20000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,123022,0x794be70079556a9007357009ba1c35da00774ca27dcf68cbc007146da2fb52919600751592e1092a45f006dce54c484df58a007168766aab16893006997251dbb0b88e006d09fd82fb0588a005dc2577941c368a0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 347889399305053383858477295031338225798004590354654322488911

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N30
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
