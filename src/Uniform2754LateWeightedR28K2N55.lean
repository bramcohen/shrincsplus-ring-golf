import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N55

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,55,28⟩
def factors := Factors.ofNum 4294 5322 4478

private def p28 : Recipe := ⟨0,65537,0xcfa1dd450c8040f00cf4e4a9da399cda00d1a1dd450c8040f00d14e4a9da399cda00d3a1dd450c8040f00d34e4a9da399cda00d5a1dd450c8040f00d54e4a9da399cda00d7a1dd450c8040f00d74e4a9da399cda00d9a1dd450c8040f00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨52,65538,0xd71753afaf32e2200d71810f4526f77b00d7188d42a0e914000d75505086106f7000d75aedb384a164700d75e4b99602b70600d728ed8756698b600d75897eddaa525700d77276cbb5e868200d954f7e10b8d51300d54a6aca62de97700d9c09cd75fb52e000d5b242d842c5f6800db2474fcfacb66900d718e1f2f3efa9a00db773679cf3155600d7606e87532af1c00dbcbb99fe110e7100d7824c0b94d276f00dbb0bf6474bc12200d162c5bc625cba800d714ad129764e1e00d7156a573aa177700d715e6a5891b13b00d7518c97e72e69600d75775430ac8d6e00d75ad328e652e2d00d7247b6cdbad82300d75425d35fe91c400d76e04b13b2c5ee00d5e3a5acc2c271b00d5476ed67da304200d73e3e74db1c97600d5ae441f0f04b1300d79ef4cf5ab3e1200d7163b55dc21a9600d90a01267833fbc00d75cf616d95264200d943cabd614ccd600d77dd9f11a166dc00d91bf234feee60a00d136dae1110eb9b⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨81,65538,0xd74c1331e41d93400d74dc2a5f68b9100000000000000000000d716f15387128b600d71ec35565ebd880000000000000000000d3703b5e727e0fd00d3f87c3fde9c48700db5e0a79738ca8f00d7400649319c28800db750feb13d0a7400d7527976c35780b00db7c5fdf693f6c500d74ee963155dff100db650a50f544fbc00d723c7984cda82000db0a8421565a67000d52b51159d2a9b200d5b6500628070ab00cf0162bf5c92f1d0000000000000000000d7445484ed7dd2600d746000ca79b01a0000000000000000000d70e58da2a7912300d716190d888dc460000000000000000000d34b4b1942d60d900d3d22d6c8d45a6900d7f6be3344564dc00d739cdcd7b9b16400d90c539f8ac476900d74b7e411a8148900d91211f6455004b00d747241d858761900d901f289972518500d71b1203c5dffff00d780a4b660f30d800d517be667d46dfb00d32e5d134e2b8f100cd14a456e8f68cc⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨59,70176,0xd5b102900067c4d000000000000000000000000000000000000d5176638f6b10b0000000000000000000000000000000000000d1407b06e8dc5f700db5c04de43f9c6000d72f70c832c5b4d00db3d3ffc74c6d1800d7102a68265482300db0c51ab321c07300d5b3f5ed9dec30600d991ca3976179e700d5214d4e55de4cb00d7c3f9279855f6300d1b00dca7482ce400d32855252feddf200c9b4a722a54eb94000000000000000000000000000000000000d59988b6750aa24000000000000000000000000000000000000d500a35b000d62d000000000000000000000000000000000000cfefe591d876e3b00d7f89f61d29881500d7240619ce90f4b00d7cd74ee350e55300d7047150b09f98200d7876e5da09e1c200d59c6bae47e81dd00d7264536c1ef0f500d50a4c12f9af5b800d54b3c0dfb1e8ce00d163447dc06cfaf00cf9ce94290b809200c9040ddf8fda7ed⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨192,77719,0xd73cf009358727800d554b71fc32e67000d705bc6a91e3fb100d50e8d47972f42800d589d7ca84420b300d37075e3385b22500d501f0175accaf700d18a0bac43d210b00d1e536576d3093b00cd794c5565a7f4a00cb943dc8e3d618500c3f2f5180f4c008⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨347,83418,0xd1045bc782c068800d10ae0b0a3bc5e400d10f28c8649553400cd986e068908f6600cdd02678fa1742e00cdefe628edfe97c00c5f95d81bb8651c00c9529891388d62800c9c7642b7d900b700d7772a6689044c900d33260653d8eff000d71aa1bbe6b328200d1c07d0c5ae6cd400d57a981a57e52b600d112138b2022a2200d3a875661ae6f8d00cf0205d9727a26300d13b4fad3f63c4d00cb076f7cde185da00c94ca963247250800c1061ea66050b4300d102e6be64d7ee400d1096ba785d3e3e00d10db3bf46acd8f00cd954531bf8ef9800cdccfda4309d46000cdecbd5424849af00c5df56446fb14a700c94e48a3b03c2f900c9c3143df53ed8b00d5134f4d05df49200d330e72d8b2a57a00d3a0f15f3ecb28400d1be4b303f16d9e00d318705c4f50c1400d1109e82023a27d00d13ccffc352e35b00cf00716f0dbd27d00cddcd5db91ebbb500cb05478619efc4300c5db8fe349f553a00bffb7deb85e9e45⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨412,87374,0xcd676caf305fef300cd6feeac2ab6d8f0000000000000000000cb18101bbe2577100cb3b05122b83b340000000000000000000c3a30500217c8fd00c5bce4a4dda1c4100d52126592fa287b00cfcfcb6e0b1a88e00d39fd08e201b63700cf4361b56f94a3d00d308f837239745f00cd75d6789d7438800d11d93aa8f3c6c700cb523925ca1221900cda896e7bc9652a00c7403fddaf9397e00c588bce0047a94500bd3c29b593339230000000000000000000cd62dcba9555ba200cd6b5617328cd3d0000000000000000000cb12fc4d4e4589a00cb35d0d7a6d4ca40000000000000000000c37c310b2da4c1600c5ac8a1be07f46d00d1a9c0c3df2f91600cfcb0a6c0019eb900d133c533bb0423600cf3fe0dbe37b59400cf89b474146e85f00cd7138031a2b11600cdaafb51b1e638a00cb4cf058564b8f300cb40019157df0ba00c737aa8c5a6b9f000c32921e126e168f00bd128c37df5dfb0⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨470,89618,0xc9e1b44ba19dcf6000000000000000000000000000000000000c77fa900dade537000000000000000000000000000000000000c160f53f93014b500d195b97a1d0c6fa00cd422d6e5888bc000d11c98d4b2eb4d300cbb5edddeb67a6700cf60eecfbc8cdc600c9eabf2256e5e2d00cd711a647c8348700c7a70150d4b07be00cb055d6d8c95f4500c34903d84d40d7900c1cfa64b027a49500b945b8cf9d04b7c000000000000000000000000000000000000c9d6e0f6eae2018000000000000000000000000000000000000c7737c0ff86ce50000000000000000000000000000000000000c139d4d759dbe5700cf2b38e9ce0bd1200cd3c9877f24c74a00cda610b1fc7b97b00cbadaafc8b8b6eb00cd06a60fe6ba88000c9dfd5f9b7e299c00cb14614467c5dae00c79a7af8cc8e6d900c78aa250cf550fb00c335592b453d7c200bf5bbdb761ce3dd00b90d2d3a6f1ca4d⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨470,91298,0xcb8d8ddb48faf3700c99cff43763c94700cb12f689508a21100c911a9de895bafe00c94cb46748272ac00c72586ec7c4642d00c74e5c0723b23a800c3cb7765c18a6ba00c3b1a1cbe74587400bdf17db305c54f500bb794d2bb6a905a00b3a7f758c9feb99⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨300,93341,0xc3397244b15f1d900c343d547ba0ca2e00c34aa7a4a303bb100bf7737e5fb6938c00bfb83093e6a3cef00bfdd35a6ca820f66cb779f35c6bbe68b00b9c98fcdd9815b100bb31c82410a2a9600cb475f0cd25f24f00c5ff2b2c716822400c9b53d73d5b582900c54855fe1ec8a4500c7f7574e37e3a2d00c34f4d6db0e1e0300c5d2907a860470a00bff4b37674eddcc00c30155e50dc461400bb60e831f20421300b98a6d617fcd92800b133349c6a941cd00c33f18b908086c900c3497bbc10b5f1e00c3504e18f9ad0a100bf810f76a3d916f00bfc208248f13ad200bfe70d3772f1ed96cb7b0c35eb66107000b9db0e7b9b360c700bb3a877af17d02300cd56a30b7b6e74800c7036997be7338a00cbc9a1016c7ca9600c54d562ce239bc100cb0767f836cf68100c354f3e2078b2f400c7e852173ca445900bffe8b071d5dbae00c50d55d66c18b9800bb69a788d2de79d00bb9cd1db3bb338700b14a461021e439f⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,95010,0xbf66185c3b6d32b00bf714e570d3996f0000000000000000000bbc127b40d73cc400bd0549e620cd3130000000000000000000b531051795e1cb200b733d173a64eee300c77f72e2da5630a00c3292ced501a08900c5f77c00500b37400c17730a206ac3f600c51d8b1aed5698600bf791e2b62f0d4000c30a42baecc6ea600bd1dc658435f85100bf43f438a0741aa00b7b5d2e2aad07ff00b7028c5582c736a00ad80d6b06ce9ff50000000000000000000bf7423fa68caee700bf7f7b68363a21c0000000000000000000bbda95ca4cf845e00bd1265f0943042b0000000000000000000b578da46c80721a00b751fc0f29f544700c991544e4e6495900c3329586fe8085a00c9077b2c49e35ea00c183adbab4c898300c72adbc77ec7d2100bf876206731829600c516ad37843170e00bd2b227993bbb2500c1530f6c046f84900b7d5a3a0e1aba1900b90e9ac0bf9060b00adde7f5d8d035d5⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨712,95523,0xbba46afa331f03d000000000000000000000000000000000000b9219cebfee8e84000000000000000000000000000000000000b1fd4959d5b165600c3b5eba051623a700bf529f58642fcb100c31e81d3976821000bdaa98bc522797100c145708efd5dd8400bbae8357f2f72a000bf3314922dc67c700b94765094d4048c00bb814fabf5dfdd600b3ca9f974363f9c00b335d1f37636d4100a996e60811a4fe7000000000000000000000000000000000000bbbfec7ceb9ac95000000000000000000000000000000000000b93bce5344bf14c000000000000000000000000000000000000b3424d1aa3b0a5100c5ca574d1b2dbf300bf643a32c90fbea00c52bde0165478c200bdc2675c9be963c00c3549d7ea84e68800bbca4aca433ecb800c1416657bec8edd00b962848ba54077100bd9347530aa6fde00b507483cff56a1a00b544446dc08a02a00ab10742dd0b19ad⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨823,95556,0xc305113c66add6900bb9fbf0d47ffd7d00c155744a54459c400bb0776ddd54fc1300bf830fb4186b44200b90c525a54fc68600bd6924094ff530a00b594845e9df635100b9b1a46270382a300b107c6abd666f5d00b154b7c14bc968e00a711e6a673c5fea⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨469,101092,0xb54e4edad7fe70400b5593f58953bc0900b5606ea0e715c0600b18e09f99b88d1e00b1cce7700da2c8300b1f0b945ef4fe7b6ca9f538f727d0f2900ad05a0fd573044600ad5b3ad060f577f00bdd0c1e637781f800b93ab4620c94d9200bd1f2affa8ad48a00b77662e3a0c837500bb337d18d09500300b56553b828e694000b90e8f98af4b33400b303ba0f9c5f45600b531c2cb9e6d93d00ad8f9e41c266c0600ad1c1d418755a9600a384edf397fdde2⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨300,101875,0xb1920f8b98fa5e800b19df6ff9e62e400000000000000000000adfb6390913f4fb00af229e2961a27600000000000000000000a77ce1f9d495b6100a96047a1da5025300bb165cd4c75787400b57389b8f5aef1000b9560898fef106b00b3b83d32dba3f4200b76ecfeed979cc300b1a6421bdb7bc7700b549e0837fe109a00af3b333430ec56a00b194119f1f8e31800a9f22e407b3d2a100a9659e84fd4940e009fd5c5ac2cd495e⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨357,101880,0xadf2de82d5de75e000000000000000000000000000000000000ab53ae9e514c97d000000000000000000000000000000000000a53555bf26434cd00b74ed12661ce8cb00b1bba877ea8322800b59c17b17894c1c00b107b21889b973000b3bc9c67848496e00adfdeeb3898edc800b193ab0603067b500ab7b18f2564978400adf17827e4712dd00a707eaacf071d4a00a5a2df6d91b6c80009bf57c473b14484⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨444,102084,0xb3992afeb03f23b00af0c8cba086838b00b1f6163bfcf84b400ad3e0e69a8f307a00b10cfc473f08d3100ab301e8f16fd6c600adde2297a22870c00a7ad7d2eeb8f94800ab14d0479095cdc00a1ee3c7009c6bad00a1c0b429153b18b0097d7ab9fb0c7671⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨309,103283,0xa748ccbdca24f5e00a7538fb5115bf2100a75aa117122532500a37813a8b4637f000a3b4cf2823a1dd600a3d769e8af40f946c9ba87a40e77b286009dd2768632bf2f2009f35ba87a84648100aff567b225a56bb00ab4407c73421d4e00af2f1e4b7e8d1ea00a9791cb9282427f00ad3d37e3378211d00a75f71cf7e489de00ab0f58c57d0472b00a3ed5f5af93c34900a7244458e4902d1009f648ba71d61c21009df9ff242f46d6600954b72f6cc52a33⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨273,104287,0xa387230efb5b20500a392d8891c8753600000000000000000009fda06f7ecac12700a11058644e9da7900000000000000000009958f4a15e96024009b3db516ccce5e000ad2aa4ca92c4c6000a77d979e564aa6700ab66342e1e35d9400a5b90c5bd0828ea00a9760b80a0875ce00a39b00d5c6a5cb000a745f13ceab5cca00a127e0dcda64cb500a37f45f803ce4a2009bbffbc98d6e8b8009b4d43e1dabe5d60091a1cfcd7c6d9e9⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨327,104435,0x9fe0a47f9acfcfb0000000000000000000000000000000000009d3c6b5ff00c7c0000000000000000000000000000000000000971bc7d9de37cc200a96422734172e2500a3c3cbc64eed5d700a7ab5989c79676300a305a04c44b9b4a00a5c0a0301b7bd60009feb74c71a3492100a38b65cb564440e009d61d7ea4273b23009fd81afec2dd9970097e027473c4118e00978e78d1c8723c3008dcae6eced0a3f3⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104600,0xa5aea32a9a6d04100a10ed617021464b00a501cdf553af8e9009f38dcd8512f6f200a30d48c5ab33fe2009d23673b1f4e6ea009fd28f0f5b42ceb009990fd7eef33a77009d08031cd1827c00093c8bb7dd62f5e30093ae38f91343db0008994a39c41c3c1b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105329,0x993db22eb165c740099479165d3cc4aa00994e27ef2aee14b00956ce41ae1684170095a394d5f0a821d0095c27fbcf3ce112008d9422cef5d45c9008fd13803a66e1ce00912a87ee53e725200a301cb9e099349f009d4359a346d707500a131afc128f9b48009b70ffea859853a009f3a252789d22cc00995284cfc09a562009d085bb50d5a3560095d5edde92faa6c00991b139f83acb440091545768794e2ec008fbda261c3843670087263c5fe1fb2c6⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105642,0x957bd77a25f5203009586c4d7bcc0cf7000000000000000000091d1955c6e5735b00930956f729fe89400000000000000000008b49671ccdde560008d42a2e68d2a08d009f2c7e59837478b0099786f58d88f681009d64090dbac19170097adeedfaa84f3d009b703e561226f3e00958e44c1715e15500993ebf8b9592f1600931eab7098b83ad009577d31b2df6ce2008db95f87c98db96008d2c996d12481a000837c9a74266a72b⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105091,0x91c63b3ca04621b0000000000000000000000000000000000008f2a02f34a0d24000000000000000000000000000000000000087c3f3d11e61860009b5857c5b1aa2d20095afa212d9ca99000999a2b891b2cfd10093f05d50593d6390097ac2138cdfeca20091d03ff09b5a4180095777b0cef36863008f4ce87a3cc90c40091bd7e73b1473630089b75a0530c45300087eff896ba17878007b3a639e5317de8⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104913,0x9782c0547885c7c0091e492e36ce6bdc0095cc7d25953edb20091162f2e8304d270093dd495e3ed7dda008f0054e549184020091977a38d8af3f5008b5605e6a76227c008db59dec0f20de900851651c10b1a4e4007fc0e76d893decb00737a02ee1fcd45f⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106118,0x89dcbd189e4c7db0089f4712216dbe24008b00ee700cdf28a0085ba5ec20c889840087177376f67ffa600873422eef064bc9007b6515f2c8591a7007fa7d660128d6c600812180c77b6f6100093aa6f6de933ade008f09da9e9f2000b0091f2e8d11831110008d2a6bdd729374a008ff23ce1bc885dd008b0580f5d150bee008d8b0c5f8f190cd008746422ede55951008960f075453a3f300814f5ed3269149a00776003e0bd12c7700000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108017,0x85dfae79b268c000085f51f1432a0f3e000000000000000000081bea6fdf4a2900008318f31fd64cafc0000000000000000000770cf8dc88e5991007bb50c42789d9c8008fbdad0960e1b4f008b13c56f9720eef008dff76a829928aa00892f0796d192459008bf347788baf496008701ad52ff6e6c8008987aab1a22f0ee00833c7db513f38230085796ccecad56de007d5a182049bbd890000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109251,0x81e655e424a5ec70000000000000000000000000000000000007dec7bfdc8e04c700000000000000000000000000000000000073155b0b5c18903008bc07a2d116ebb2008714297b9e302dc0089fcfdfcfb6787700852c043b7bc20950087eb711054a413b0081f762a20bc8d7c00857f53c9c2b1be7007f2bc7d63721cbf008175da21cff65a50079053d882bce5680000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,110187,0x87b8c1457b28c8000830e6a45f05c53c0085ef1c161af2f890081223aafc66a5f80083d597f044ae3a6007dd9b7d66a7eb0c00815fe63a0e383c60079f612d31e7cc37007d2f86392d70a6f006f4b92826e928400000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 361438689014243916647042699805133703167368894900260299085001629

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N55
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
