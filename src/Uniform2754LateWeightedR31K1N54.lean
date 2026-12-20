import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N54

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,54,31⟩
def factors := Factors.ofNum 4297 5341 4484

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34f7c238a8bdf900d34f7c238a8bdf900d34f7c238a8bdf900d54f7c238a8bdf900d54f7c238a8bdf900d54f7c238a8bdf900d74f7c238a8bdf900d74f7c238a8bdf900d74f7c238a8bdf900cfa35b2c6d2ed7800cf4f7c238a8bdf900d1a35b2c6d2ed7800d14f7c238a8bdf900d3a35b2c6d2ed7800d34f7c238a8bdf900d5a35b2c6d2ed7800d54f7c238a8bdf900d7a35b2c6d2ed7800d74f7c238a8bdf900d9a35b2c6d2ed7800d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨65,65538,0xd5cc400a284f57b00d5ccfe6d9cbb7140000000000000000000d7297cce16462be00d72c10da1b3ce500000000000000000000d748fd81be4977200d75ccd573b0fba300d90c2a9a7843c1800d5049b83579a6f200d965ed0fc5b729b00d55bf9cdc265d0600d9dd25ebc9bb86500d5cd802379f194600db3d0f22db33f4000d72db3b1b0dab9100db9cef25a0cad2700d768ed5867294a600dbb3f99f2f33f9600d196fea623384060000000000000000000d728189dbceaa0b00d72894bec48a3b40000000000000000000d77e8116f14378e00d781ddc2dd7c7020000000000000000000d7a5a44a8d649c300d7bf79bc1e27e2700d57d7fc8a53ebaf00d54f85ae7eed56300d5fd261ed6d7fb800d5bfe598501138d00d753394e35278b200d728e9503ecbcf200d7c23580d0c3a2e00d783ffe99a444d400d92334c7358341000d7cf4937a578f7c00d91f36599ccb91500d1c2dbdb407f721⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨85,65538,0xd72a140176ca18c000000000000000000000000000000000000d708be2278c6733000000000000000000000000000000000000d3ef1e482f3695000db29824a4918f6f00d7116b01ab5cbb800db42f732cfd45eb00d726d7f41b5b97300db50a73a7b3b9f300d72b057f4608a9e00db44a200862978500d70cfd31197125f00d9f6ac3d2c6f7fb00d521be9c890ec0c00d5d6b05ec35407c00cdff49695d0e509000000000000000000000000000000000000d77f7bd8a9078bc000000000000000000000000000000000000d754321655069fa000000000000000000000000000000000000d53af7743f6745e00d7ac5b81eb50bd500d760068e936762100d7d1a78a32c974c00d77b859ff154d2400d7e62b2aaa5df0d00d780b6bd85d451700d7d5fc3b8d1bf3100d759bb8f97e734b00d76b4d8a62a6a5c00d571f97a7cd6a4800d34338b2905484700cf3d8f31a8ff0fc⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨203,69187,0xd7bca056b0fdc3400d75a623fecaa55e00d79b6b91d47ed1b00d73a9604318d72b00d761d12149d1b1200d5ff6ac5bc57edb00d70e426f35a1a6200d5591bdd3a48dc400d535ca6729fbb7a00d30441e2c6f586300cf79a8ca418f6e000c9da1d93bc99fd8⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨324,76563,0xd3d55b6c722edfa00d3de67d811a9b6700d3e45933e32270a00d1cbd8a9975ed2300d1fca599787456800d30c39f3c91a27300cb565c854a68c9e00cdd40e281468a8000cf3a9797d0f1f8700d9fe1005d8a19a700d5ae39b79d9f63800d9a5bbc438d25b400d55c11c70bc86eb00d93d8d91c2240c000d3e865b1b4102ed00d79e135a4147d1300d3150c767e3ebf600d5839fbc69b0a7200cf6be5f7bbcd36e00cf0c15f773c31f400c56c2b51cf34fc600d3d2da3af1556f700d3dbe6a690d046400d3e1d802624900800d1c8a09696fa5b300d1f96d86780fdf800d30a9dea48e7eba00cb4a9434080aac100cdce29ff733999200cf37a583805a71000d775686e83c280200d5ac3472d43e9c800d735fdab9e390cd00d55a679615823d100d5d45b9a8dcccaf00d3e5e4803336bea00d532f10205486df00d313706cfe0c83e00d320d8b27d2d83400cf68f3e36b35af600cb7699b38f21daf00c55c44cc3f149c2⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨450,81804,0xd17f3578c652c8200d1865c9bcfd96320000000000000000000cf5c90b0568acda00cf7f4669ea29b9d0000000000000000000c90e12af4588a5b00cb2ce5777325d1200d7f09b809d0226400d398a42b8a2ec0800d77f7b3524e4f5800d333c6aa1e1929f00d70b2ca0de7796400d18b4f8c010508600d5409f9663c941200cf9631e67bf778a00d3106c8facd741800cbb3e966918fa0f00cb02fbdf3014fdf00c1b61f42ec194470000000000000000000d17a8eeaaab772500d181aea3c71b19b0000000000000000000cf56bc94290db2000cf7951453c0997d0000000000000000000c7f3f30f0a3b82300cb21f09ea4dda5b00d56d39f120212cf00d3948cf14aeb5f300d51b4bf82c2b1c700d33087944dc625500d38c0087f7f321b00d1869c86ece341c00d1dda61339af1f500cf9027cb9c5f07900cf97eb20beff29400cba866672dc593400c77f1f6d24e012d00c17594babe92422⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨468,85397,0xcf1b88075b7eff9000000000000000000000000000000000000cbee749d351bd4b000000000000000000000000000000000000c5c8b319a03d2dc00d59be796ee1083700d14d6c6193a35e900d53012eb9e100f800cfdeb2f7886f31e00d390e97ecee07ed00cf1ff88513e133b00d1c09aa16feb51d00cd0c8dd5a21457200cf55197625f861300c7b8f0f2c6d104400c735d484df099b400bdb07dae47e6159000000000000000000000000000000000000cf1554f533ef460000000000000000000000000000000000000cbdf6068bc7ad4e000000000000000000000000000000000000c5999645332f63800d32fd4ef621837900d147c210cdf914000d1c2ccbea26776b00cfd5da6b559140200d12a372aaf7cb9400cf19ba990de176e00cf4fa789c2bc87400cd04d1eb6ec950e00cd00fb8817be0c900c79e7783f91ca9100c3cd6b251c7a20200bd65edebaebe2d9⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨473,88428,0xcfc38512cbc4a6900cddaafa8c884dd500cf42b35a6026f8500cd45c2fd09a1fa200cd95aada508960900cb6d0dc1e21a42200cba7fdc411361da00c92b61e4ab4eac600c91bdd9e4784db000c343b61eb1340f800bfebe659ea0f8ae00b910e409614c351⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨326,91548,0xc7916ecd1f0418600c79e59c2e6119f700c7a6d5ad988fd4300c3e71d8d66d7f6300c51de46a89f359c00c536038e3a765796abbdc129c18602ae00bf2833bb8b6ab0d00bf8c68c3d88c70600cf8d058ed0322a600cb3871a89e2cf0f00cf0e673e82991bd00c999c8d4dacb49600cd3e2a2f77f4b8600c7ac9d63f5ca06600cb2cc9f7a68dba400c5455213dee5eb700c74e320874bccb400bfc9bca265f4cb700bdf04ce5d63e0cb00b580932eac9152500c7926ae53ac997e00c79f55db01d71ef00c7a7d1c5b45553b00c3e8dd7f575a56700c51ec463823489f00c536e38732b787b6abbe5a7a83207f6700bf29c177e40298b00bf8df680312458500cf0401b96da894500cb3915304b719a500cd64729428c124a00c99aa3096fca77f00cba5b1bb1c8887100c7ad997c118f85e00c99316d62f82c5c00c546320cd7271b900c5cc25b1de3458400bfcb4a5ebe8cb3500bd5135065457f4900b58490ab93cf4b7⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨391,94025,0xc3ce2300e2fedcc00c3dc590bdf2cb860000000000000000000c122a8faa717f1f00c1526d30ea754bf0000000000000000000b9933a618ba716300bb8c0f1fb816d0e00cbe2098c4294ed000c777353c745a34600cb3fb3867acfd4000c5deab3de5e42e000c96e64dbf619eb300c3e63f00e60765b00c7583d9ee02bc6000c17249f5c4018de00c3a358d5166d49100bd1a7a864a3563b00bb59211639fa90900b1ff5ccf6b9ccd00000000000000000000c3d8b18abd8779900c3e6ed6a1e3fc840000000000000000000c12bb85ef14295f00c15b8e89f01b7600000000000000000000b9b064ec53326a400bb9e4a894872aa300cf15a5e7ddc9af900c77e9404d70f33f00cd7049e722e9f9b00c5e83536fb8425000cba613e003f8cb900c3f0d757e6f0cd800c98c8ebc4d6d6d200c17b76b3b59076200c5e3140d38ddd5000bd23bdb8188a6b100bd8d94c582ba4d100b30096934fad5ee⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨816,95064,0xc10f7cd139367cc000000000000000000000000000000000000bd75b495653f54f000000000000000000000000000000000000b74c0adb7b360ef00c917e06928c6a1600c3b1b38874a6d7800c76fdaa40dc983d00c31264da6f7e82b00c5a3859f95a202300c115f35df31ed2400c38ca8c6cfa42dd00bda6c93da11534a00bff12117eb7561200b926b7d7f2215f800b7919fbe868099400af02cc9ab8b4233000000000000000000000000000000000000c11c47ff465145c000000000000000000000000000000000000bd8dac2b0677841000000000000000000000000000000000000b78059aa9720df800cb42695c242111700c3c2a981aa30aa200c9a7c2768c81ec300c31da4f32e6a34200c7e347a65e77a9400c122d4fe6ba5a7a00c5c8f14d46a2b9800bdbf43b63b482bf00c31e5743bb0b18000b9444e1c498d76d00b9cea96d932194900af4ef8c79cb27d2⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨934,95388,0xc7717e93ac37c1600c107d6da1b4c39a00c5e3f89a906ab9f00bf4e24ed64dabf000c5128d5adb5344100bd535383b93287700c3000bddd2eeb5f00b9fb606e6970c3900bf32c57eaced29900b5411f8dd7ba07a00b5db5e49338427b00ab4c384e4bca062⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨519,101265,0xb9a381474eeb5d300b9b15e46e24f6ef00b9ba7928516c8b800b5ed79a7c0c859800b71e37c516baca800b734b69153493456aaf3624ef9a548ad00b13fdfe949f703e00b1a828a11ebf37d00c32656f930be4c000bd8e64896ebac4600c16aea9070d09e100bbd8a0b3a1e240000bf83135f9a3bdab00b9c0ad2bbbde62100bd524c0c887948600b742fce4ee2a40100b978f390b0727d200b1e7fb3e3767e8300b15c4b81f66504100a7da319b1848c11⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨301,102165,0xb5f407684c7885d00b7018262d640fc60000000000000000000b337e8168af2f8700b3660621f2385f40000000000000000000abcfc9ef463c57000adad26f0e5f05f500bf5ea98d43370f700b9d2fd05bdb22e100bdad6c6c490953800b9139c71f27160700bbca4def7ace03100b706bb4a2aea58400b99957489e3f8fa00b384bc3aeeb01e900b5f02ddde022b9700af2f8e6a4bc2f8300adb0c193050b3c700a518e250f38f23f⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨357,102205,0xb333cb835750223000000000000000000000000000000000000af9f64f39819dd8000000000000000000000000000000000000a975e39cf5fcfc700bba24e5fff9945400b7147a25e4fa2af00bb00821dc796a5200b5475d2d93b7b4200b91372fa93fcd5f00b33ab611114be3300b5f13712059deb400afd05f38408c43d00b32ffb0097634a600ab4015103f8ef7400a9f61147540595600a1292774276f871⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨446,102390,0xb7faf4b500e41de00b34bf4362c7cbf700b7360539761b48b00b187bf2f8bcdb1a00b54acb7661ba21e00af74b1a200d39c000b324802ca1ef8a300ad054ff1dc32f6600af5051a56a1ee7000a72903a685b326700a709cdc6f6245f3009d142a96ac7ca34⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨316,103564,0xab8fe35badd3d6400ab9d138766cb9a100aba5bce6bcff45e00a7c5cfec21cb76800a907db76a87006c00a91ce95bdefeadd6a9ff2c723fa791a500a315da027715bb700a371cb623720a7a00b5343729833f03400af8d73c997e312e00b3738832d5ace6900adcd0a898ec0a6500b1834cacbfb93a000ababa395112606100af49a071e34a0c300a92a4597dbb4ffc00ab601d959633ce200a3aa1073d3ab55a00a327bd23e04719800997dda68a554619⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨279,104560,0xa7d882a4253950700a7e6c9f14feb87e0000000000000000000a51be35a3d524d100a546ba7dbb61af300000000000000000009d92622d6542b81009f7760c1631fc2800b16caa433becb5c00abd0d33b0624dcc00afb41cef690042f00ab0bc472261588b00adc5aa25bdcda9700a7f0bcd1253c9e200ab8959d169c8ce100a56344857981c6700a7cad0cc24ae7bc00a109bf08edcab5f009f81c75376ea0410095dd231d2ebb6f1⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨323,104714,0xa5206fdb025cef9000000000000000000000000000000000000a1789ccdacacf330000000000000000000000000000000000009b4989b97a0236b00adb018c6915aee300a911607fd3fc2bc00ad027a4e7ce854c00a73b953a9ae08a600ab0e4a1b1e456d600a526fec0b3131b600a7d9fe8ce6d06ab00a1a5cfe12d4e8e900a518a7d74164412009d19ff50f4c077b009bcddac52ee1b68009305d4e400d4c38⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨415,104885,0xab0389f317df05100a545a68b63ce81000a935ce83e67b12c00a376ee0ec3b719b00a7424dd78dec0e600a15b7c197f59f2000a515af170f9177a009dda5751fe9251a00a1375eaff78e281009908a89dd046c770097edc8505903a8e008df21f07be2dfa8⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨288,105960,0x9d74b0cb4dbad3a009d80fc998f7ae2d009d890ffd142359800999edf80a5f37330099e1f2a5568aa08009b041543b80469e6a91cb37a5273bc200093f6e53f43c98e300954d5fecfe3f03200a73985d450b49c500a183da88278e9cc00a571694603205a2009fb7b3d7739dfd500a37857d9834011a009d8e907c97e71ee00a1393e4d0b45633009b103583e760bc9009d488364bd9e4ad00957f83c2e11cacf0095184195e938986008b5ec9f53cf5807⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨254,106803,0x99b9edb591c90020099c73ce2184e0bc000000000000000000097058d3d8c4f99c00972c8dd0ad2399c00000000000000000008f77368f5c591900091582ffaa4c33c100a371c1de52aa123009dc4c2dc795d98300a1b10c28a0ce136009bfee0a6c9e8d19009fb95c69bd9ffe00099d082e2aa4bac2009d777409b45436300974688513675caf0099af56ffea328470091e4061b2b439fc00917195126cccce40087bbf1b35517da8⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨294,106791,0x970f4d1e3b30455000000000000000000000000000000000000935dc48ba2edf470000000000000000000000000000000000008d35eb47ea3a5da009fb6385184ebf9e009b0aab213886923009f01256c57c05af00992e0aa39ecf8fa009d080093e7c8c9a0097156d0f575ebff0099c74f5a5b30e87009387134ac5d434a00970a4a2e50038db008f04f9bdfd8c96b008dc0305c173f66d0083ef126676d5939⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106818,0x9d07e0b75c5f61700973edad5a7db8dc009b356e6b5821f5e009568c0394b92a0100993c9c30607e1a400934934295136d4500970cdfc4a798679008fbc8c2b719fef500932af1974a43ca90089f493523650b9f0089e4a701372f9eb007fbabd06eeaa1b2⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,107466,0x8f67e3f98353a8d008f730b0483c4a82008f7a7c546cce513008b96b7c85a85c3f008bd359559045cb0008bf59ffcf4966100083bfdb1f4741f440087002b71ec185170087486b569fbe2f100993bd40b74bfe8200937cb230d2c1abf00976f22996863ead0091a9f2a00008c240095720b01447d12f008f7f6a16507f8e4009331ba50d52bd7d008d05953739b32fa008f4268253c0dd990087763e46138b5d80085facb370f8b391007d4316d1345a3ed⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107715,0x8b9f2190d84b8a0008bab7f6e8812f38000000000000000000087e8e1ea6ccfc180089189bb7e8ab7b10000000000000000000810ae36cdc844c1008332e431397c3b50095671cc514750a6008fafbf78a25c4340093a0834ee9754dc008de296416c8bfb40091a51c2deb060cd008bb3fc1f1a66481008f639066449c7150089304ec60c6b78e008b948f225e85a8d0083b53fc6035fc870081b5818b54adc7400750cc08678434e3⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107483,0x87d9ceec8d8954c0000000000000000000000000000000000008524ede514588ee0000000000000000000000000000000000007d21d9b733e083600918d414fc6226c5008bdd7719939d176008fcdf863496ce2d008b0bcc2ba83d17f008dd4ec5744ab4ae0087e4ed91d0f9980008b8d09ddb66056100854b061802d2c300087b9b33b0600a9d007f72ab12ad6b352007993feffd1cb9bb006d4be384ff3df7f⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107747,0x8db684a0fe481260089073dc34730be9008bfb1d91f106cf0008724f7fe871d4640089fad11d4b70e9500850288d87f113a200879ad7dc69fd1c900813eee3deabc18000838e2b31d507fdf007953cd455ff7de6007140a48c73b470500000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109597,0x7fc447f6d51dad4007fdc3026782a8d2007fe9b96b6350ba8007b6c2ec7cb70032007bd8d8c4d850d43007d072c0b096b8dc006fa3df933acdb90007500b89432c162d00755f71b8702c7600089d501dc4eb5b7600851787593ae542e008908be1ddde6e0900832dc5ce2f1b3890085f857eca08e9d7007ff2f29568a39d2008373d49baddf87c007d1812105fb0c89007f15f5c9dc40c4c00759771a84ec535d0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,112237,0x7ba6de943b28cad007bbbbf8ed971e7800000000000000000007749b8f40dbf2420077b125e0a34040e00000000000000000006b3c4432d631a22007108b901fd855be0085d3e2bb6b9f57d0081140a0a94c001d0085013d80a73f74c007f2150e4c7969300081da03b86d02b2a007bc9986ffe0b33d007f5543872f3d3850077f0e0f7444079e007b1632d1506cc930071a424bc3ef6e360000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114133,0x778d5a2500365910000000000000000000000000000000000007354a30709463ed00000000000000000000000000000000000067461fc08dae9c30081bab4f277c7ba6007d034ce3d8a2611007fdea59a0710299007b0af93dd45a6ee007db13522e4e294a00779d2b2a4a30723007b351718433a15c0073b0f93560a0e3b007706cef5e0270b1006d3c784b016bdb80000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115416,0x7d955bcc58e297a0077d88b45deeceb9007bb0deada6c00180075dfc2cdea5f7d5007980af58b4b06f40073694639de4308b007709461515658e0006f508b5301f0be400719e55a9c36c923006385dfb0e830b610000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 40443641685353533910225561982746458445398628643823353797396935

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N54
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
