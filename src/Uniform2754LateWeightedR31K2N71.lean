import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N71

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,71,31⟩
def factors := Factors.ofNum 4255 5077 4405

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d33ee6f9f42500600d33ee6f9f42500600d33ee6f9f42500600d53ee6f9f42500600d53ee6f9f42500600d53ee6f9f42500600d73ee6f9f42500600d73ee6f9f42500600d73ee6f9f42500600cf8ea0b8712e40800cf3ee6f9f42500600d18ea0b8712e40800d13ee6f9f42500600d38ea0b8712e40800d33ee6f9f42500600d58ea0b8712e40800d53ee6f9f42500600d78ea0b8712e40800d73ee6f9f42500600d98ea0b8712e40800d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨42,65538,0xd5d686f84fc2f0900d5d7455bc42f0a30000000000000000000d730b83a472772b00d7334c464c1e2bd0000000000000000000d7542efcd0cd2b300d767fed24d936e400d911fdfbecbdfea00d50a403a229324800d96dbb13fa39b0100d5638b3abfbd97300d9e7bd535a27a0f00d5d7c711a1652d500db447ff35951a7700d734ef1de1bbfff00dba867018b07a4500d7741ed379acfe700dbc98fd3b093fdd00d3206a7513187e00000000000000000000d71e91d44726fe800d71f07d29a461d40000000000000000000d772e1b5c147b6f00d77613d6e72ec740000000000000000000d79c6f3cfe64d6500d7b4fdc94c9d55500d572855d95ecc7200d54483e38aa2a3c00d5ee892ab66dbe200d5b13f97151e5bb00d7499dfd7b420a400d71f5835f826b2700d7b6044db260a7300d7781afebed1f8300d91c90d245a89e000d7c40534c096c4d00d91f9c3e3469aa300d33398b33f4e3d3⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨54,65538,0xd73c661face42d0000000000000000000000000000000000000d71df085a28ca50000000000000000000000000000000000000d526b60b04ea6d600db384c2542e6edf00d71f2935d4a335200db540990e7119a300d736b96d0cb61a000db64787318eb36300d73d5ccbe1f8c4400db5beab0b07889400d72247204b66fb000db172a29a6c324200d551f39911f7d0600d762d2404d868d700cfbdef344ba7ad7000000000000000000000000000000000000d7815a88475ebe9000000000000000000000000000000000000d75bcb8a696eb05000000000000000000000000000000000000d562ad8e724fab600d7ab5f4a22b8b5200d75e04ed46f3a5500d7d1f06579c9c5400d77aa8a5f4666e400d7e92d9c7891c7300d7828c489ae9d4600d7de81185b0d69e00d7612c22fcd9d1100d77f294c289eda500d598464a94dd53200d3d00d75c9f0f5500d106628c4dc074b⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨157,68688,0xd7cc6af153d7dda00d76700df7225b6a00d7ae4d045da586900d749ddf1787033000d778453b79caa8900d711eb727227c6600d7284bfb19f75e200d58269314abeab800d56c722cd9d84e500d34e1ae169a8b7f00d143eda1689aba100cbeb5c2d5adf3d2⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨352,75471,0xd5129b7e865d61200d5177430bf222a500d51aa30b4f5dbc900d322382033e2cbb00d33d8a29567ab7100d34d1b4480d11c400cd283d7dfa9ca7600cf52ad1f45c9ecc00cfba19cfd74b9e200db1830d118082ab00d5db28de6669b9400d9d7b00902dc74f00d588473c4492e4700d96ceaece57409e00d51cce32d6e0c7700d7f0ee1ff2e119600d356fc12b2318b600d5f9d46543dcd7300cff965c42f0717900d108977ae52148400c7614d2d2af59ac00d5108aa5b508de900d5156357edcda7b00d51892327e0939f00d31f71c431d3c1600d33ac3cd546bacc00d34a54e87ec211e00cd1d135255ed46700cf4d180973723c300cfb484ba04f3ed900d78593ff6f81f8200d5d7f4d2201580400d7491b77b09681e00d585996e86dd05000d5fea17332bd0d400d51abd5a058c44f00d55d2181d1bfc0400d35435b6b02281100d3644db3ce95c2400cff3d0ae5caf67100cd5be08ef59c06900c74c4c29e8931f7⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨522,80318,0xd1e83a43dd51e4b00d1f06d3f5593a2b0000000000000000000cfdd5c829ebf80b00d1036d34f3615fd0000000000000000000c9e59f4718b859900cbd3835bc229b3000d9264bdf109ea4700d3e7bf2ef826bdc00d7d07d18d93868c00d3785962e1007bf00d74da3666c9075d00d1f6180c626a9a500d5a1ff210a566e300d1111781d11630d00d37cc299ab8039f00cd44062a088737200cbf0aec3ae8759200c3c05c37113eb520000000000000000000d1dfd575a80152e00d1e7fc365cb41730000000000000000000cfd235599d05dde00cffb7a4dbb645ae0000000000000000000c9ba66ddd543cff00cbbc2ef86549f4600d59af28a5f8f15100d3e0c75c0e0ae6c00d545a051be5e12c00d372b22f496d1fb00d3d51a2e28a14ea00d1ed9eae719cf0600d32729ed1af52ed00d10b5562066e1d700d10dd4399fbf1fc00cd37d545be48b6200c954455638d641800c36bb6a0be7001a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨488,83848,0xcf85224db579a56000000000000000000000000000000000000cd69b34ca737119000000000000000000000000000000000000c7abbc54a995db600d707d769abd4c6a00d1ae4a7fb23229b00d58dff751e4148400d13c4bb5107f3fe00d50e272ecb919cc00cf8a9bc713319a400d33a967c8b351e000cd84bcc35b384dd00cfff38a1d77d57400c96b84533cfcbe700c93b80aa41f244200bfe22d167341f81000000000000000000000000000000000000cf78e7b451e03b1000000000000000000000000000000000000cd59f1d723d07d4000000000000000000000000000000000000c77526014305d7f00d37180b21df086700d1a3cfaa823600700d317f88cf63303700d133e72b6deff0e00d17d4cf5a4654bf00cf7e4dd2851ec9a00cfbe6656c2ec19400cd749e3c1d01d1600cd6cae7ded8121200c94d37673a7e48700c5b3357dbf2545000bf79b014fa06807⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨408,86946,0xd1277756aaa019800cf4583e9f4dee0e00cfaf04f1908a65b00cdc88379636830c00cf16d685501f4a400cd08b1f424f0dbc00cd2fe4a09ca760300c9cc5f5bfb70b9f00c9b88b050d1565600c5313f5dedd46f900c305907f235296200bb532de07a3fd63⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨276,90005,0xc93ae27c07e866300c94440501b029dd00c94a67235618b7900c5a23c2d24626ac00c5e355a813a912600c70436b5bc691f98cbf0bee36bf98d3e00c12a018695c53d000c1887f5bb92210b00d1213fcbb27fde100cbca751c833c66200cf920471fc96fb800cb339d878c8c8dc00cde76e251a3b79e00c94e980e4b81a3d00cbe337b4ee2185c00c70ffb8b9b43c1c00c92ac3502f1016800c1c253bcb5d126000c12b5d22961a4ab00b90587b2e6a468d00c93baa94f4905a500c945086907aa91f00c94b2f3c42c0abb00c5a3b280a29989f00c5e4cbfb91e031900c704f1df7b84af38cbf107bf8a1f01a200c12b872cf5343ee00c18a0502189112900cf6fce3832b1bc500cbcb6d49445fc1b00cf01231f6c7df0c00cb34460063091bf00cd395155017885200c94f6027382997e00cb39a2d1dfb4a3200c710b6b55a5f51500c78bff06def4a1100c1c3d963154028000bf895414d6ed31700b90800001c11007⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨384,92260,0xc589055593227a700c593e030c1c2e0b0000000000000000000c311552d86ed6d500c337cf9860ea9840000000000000000000bbd7e85f77716c200bdac055dff8ee1d00cd78cdec7fb84ee00c927a11a906e1f200cbff541dc01ad7600c7832435f53cdc300cb2f3e6297baba000c59b6d9059a7fe200c92c3222457190c00c3516bb331944c800c5929ef73a5862400bf2767b9a3c5bf300bdb5cfc8fbfb7c000b57055d7c0dd9620000000000000000000c5939fe3d3a7d4400c59e7f5f94dd8730000000000000000000c31adc1c2f7544500c34165884e100250000000000000000000bbfb6c5ada0f31600bdc1209911a432700cfa5ed5559e3b8f00c92eb4cb6982e3000cf1e47c4381207300c78c75718aef60100cd538eb316362e400c5a60fe6375a05a00cb502503301272400c35b0b28a6a609300c7c2d5d0856d07c00bf321a111846b1a00bfea3d72e56851900b56704b52307357⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨792,93059,0xc1f4ac9395946b9000000000000000000000000000000000000bf79dd10da259a4000000000000000000000000000000000000b99ec678a4b5b7e00c9d8667d0ac06b100c5714f1929eda9800c93e63efebac88f00c3e0fa5e426121c00c778cc39d9dc5b200c1ff2d9bb3da9a600c577a08bf55db0d00bfa364ecd53fd1600c300de2117cc7d600bb51fad2101b53700bb1b8ab92f6df8400b18d67a97cb1c35000000000000000000000000000000000000c3087928a340571000000000000000000000000000000000000bf96058f1aa983b000000000000000000000000000000000000b9e451e5f205d8200cd087c417a0902f00c582eae6b65abc900cb6484979ebd6a200c3f8e41b88398c300c9a5eb6ea75b26600c30dcffa35f410300c7a49bddb7f7b1100bfc0144484585e500c51fa0babe4e12500bb78509da9ea1da00bd3d7f0dec83fb700b303f740370a424⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨873,93259,0xc948b02fac66f5d00c1ede3116f4e6c300c7ba0a7d813b61100c142775adfac65a00c7047b1a0c905d600bf5879e3f94d6ac00c5006a05555f69100bd184c06e27a58800c15073b0831daf500b7aced88c51a07700b9611fa768b6bd300af287a204589c8f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨536,98210,0xbbcb50a311ce34300bbd8fae19dbd57a00bbe1f46d99add4900b92d7b37a3bf9cb00b9584103f68bb5000b970a00fa29247600b1d1b79aa6be7ed00b3cc8219e30b42100b52b385473c6eb300c51cc04618cbc6900bf88217e8e5978400c36ba456a1bf17b00bde3cdc8d05f04200c1973c351d9111100bbe811bb3bdd33b00bf7d2859e668f9d00b9801722bc50ded00bbdee6378606a0c00b5556d81fde1e3d00b517c90ede3d56d00abc0c19a0b98dca⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨331,99126,0xb92d3e08d0947f900b93528df7ab61ff0000000000000000000b5a2c01218c49d300b5d773e75fd1e430000000000000000000af7b2b8493950d300b14c6a83b83b60000c176834c9b4a45300bbfb23c2f84429800bfdabca6dff023a00bb371174f96222200bf09af46aa44cd500b93aab09a4d304900bbfa352ae8c2b6a00b5fa76a1c16a14c00b953b306f75000f00b1c5a23983e802a00b183d90cccfa08a00a91c290dfff4cea⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨387,99263,0xb5955de6db1c284000000000000000000000000000000000000b32c948a73c9569000000000000000000000000000000000000ad4a0a1a590b83300bded03fa29c514800b94af38d14d6ea900bd3880e3f7362d900b7968b4b7aac72a00bb5efcd81bd4fb600b59d4208be8637000b9500c26f35e7f600b34a269292a168e00b5c18110657368a00af077727f0be21400adf15e71cf5549b00a54ba7393e49700⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨461,99628,0xbb48aff64189c6100b5b485d816a079800b99eaac7cd74d8200b50a97f1256d3c700b7cd898d4c5e82c00b30b758d991982500b5b024003fc5efc00af97e3c691fc19600b310c84f6dc8d7f00ab161b89ae1387700ab26b8e0111e78200a15e9b599abec38⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨334,100885,0xaf3bff5ee78dbbf00af45763d00acf9000af4bad82274ee2b00ab8bc0f4bc7239000abc56e8faa4d08100abe64bcd34cc42a8ca5157e69fa1205300a71ac37930b003b00a770da8e67fd67d00b7b5f94e272688200b31e25f864cb06300b7100f8cefd0c5400b1575c1d3ca512100b527e2f6c54e56500af4fe9a14d73e2300b30b6ad51802d1300abfb268ad149a0600af3e6fbf399b57900a7a58aa88df83d900a7605d4f9c9de21009f0740180c45e51⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨304,101895,0xab98091318526c100aba2f412267f8050000000000000000000a90f20b271282df00a9323abc3eb01bf0000000000000000000a1d6c280e068b3b00a39ce3b01fa910600b51b9e0908ce4b900af6e1ede955ae2100b35d737afeb1dcd00adb42e0159f49d000b17b11ceca7714700abaa8cdc1cbf11000af5c4bdac52d3a400a9498f85b16249700abbef4d30c89be300a519a9c77f6f82300a3f00040653eaf9009b5e46fb6e24ac1⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨362,102081,0xa90f2f22d3ef36f000000000000000000000000000000000000a583ab5c530a3260000000000000000000000000000000000009fa02f0e59ef0ed00b17003b7031ab9b00abd73b4a6a4038700afc55ffcb723c7700ab190ef7c4552d400adedcb77861ce8c00a9149122effcddb00abc97cdb6eb21d300a5aaa9ec5cc563300a927972cde38ae700a14a6add42c7f4b00a1445d5c7baefe20097a03c8376955a5⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨435,102342,0xade42865ffcec5b00a932f5964550dfa00ad293f6acfc536e00a76cc839d5defb100ab41b95d3d144ab00a56398dad8a80d500a924e73d3753a1b00a3079220acfede200a56871b76315623009d61f1448246f30009d85ad88fe01e040093c1078101a8196⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨309,103422,0xa1a411263ab3fbf00a1b0a67175f605300a1b8ea18cd79092009f01f73a77bc1b7009f273c7d4640ea9009f3c78f83d059458c976bc2457376da900996ca27b35123540099da3338c052caf00ab3fc89c050bece00a58f8c64c3f9fa700a9839afc933b7e900a3d3b7eb18c24d700a79b531a18f3a9000a1be8b7a41d9fb500a56b38ddfac3f30009f49f2c3e11d9c800a1a8c845aafb70b009b0ea0a4625b13b0099dc06c225e9e830091568c7e609f684⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨284,104231,0x9f106dbf03fa0fe009f17af95907bc8500000000000000000009b645d6ac1c3e83009b91e88d3e210bd00000000000000000009537b6a8dbde0de00970d4b3bf13b16600a79cc93abae218e00a1fe4627587a1f700a5f16496eef6e6600a1294ef35eddbe700a50806110275c0e009f1cbc4a7cfee0e00a1dba50ae5118cc009bb02cb1b74fda2009f2c6b5c45e336200976d78ed958da15009751ca60e1ead69008dccbe35065bc75⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨341,104242,0x9b6c79e47d38e910000000000000000000000000000000000009900d4505242c25000000000000000000000000000000000000931558eeb777fff00a50c2463958ec8c009f492e5e7db673a00a343a191e650742009d80ccf66a1e3f500a159aa9c42fada7009b73a6ad9d9076e009f3a9855a0905eb00991a3e36c5b81dd009b90f462cfc2e880093b2b75c38efe600093bdf3a264f5f75008b151eeeb8288a5⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104380,0xa1622cecb07ed13009baf00096a240da009faa99304b349820099f696571627e57009dc57268ec299b90097e1a7e128de7f4009b9639b306b3a8800956059a1287aa4d0097ee637b37a8c71008fda493953efdab00910e9e7b5423e0a00871925376b9f64c⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105049,0x9521c49fbe743fe009529ed3893343f600952f5f0bae78ec60091677eaf6b347750091978d20aef25d00091b2b7f3de5d1ba0089f59adf4b68921008d060893b3267b3008d4a7d184a13b9e009dcf7dc9b9d3a010099194bafa27c722009d14b4aac26b9910097447af2bd7a51a009b21fe2b3f89268009532fa147835fe50097fb39f7f63e47c0091c3cab8d19946f009528cbdf117b663008d75e7f098f2530008d3b5b560dd49970083ad6c4d3f78496⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105279,0x917beeee3bd6d040091859290385a72a00000000000000000008df7ca540b92659008f19fa231c46468000000000000000000087bb9aaf41750b4008987a7dedcc9203009b27d8171d9c051009566c54e930db680099613ba85f10a0200939e8106f712f06009774c7de27f3ebe00918c2c6ad815ba900954ecb9013fb548008f2da6afd0b51e80091a91aefeb9ba58008b035530d0025230089c5aaf4e678040008127d43177c4892⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104706,0x8deb354ae820ee50000000000000000000000000000000000008b5830fc0e0321e00000000000000000000000000000000000085421abe3404341009770c1a478a84ae0091bf771300836e10095ba7f3b257cd580091041a4210c1f830093d6841f1f82b46008df4b5c573fc2090091aa47e35b1cc93008b7a34730d79a66008f0d04b96da4c04008717d60880d189f00859dab84c63f85e00795ceaa437f3cbc⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104668,0x93bce24c2b15caa008f0da58db692dc100930a585dba57904008d38564333c40cb009118667a09bcd7c008b27127df6b4614008decdb79891cc8500879ef90dfa9e391008b1908a4faa5df00081977f3899dc3d6007f00a7c49f55fbb007306b3cd8ef4910⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106058,0x872533fec4aaa65008732d88f2b5a96700873a920f73bb6870083228068f9f2fa200836931ef816e03a00838bffafcb1efc100790e7b1e28111b9007d388b863977f22007daa2390b320700009105e60f89fada9008b3bb847622913c008f337c6254b46f0008964c8ef02ef782008d3745e49cb117c00873fd57d4f974ef0089fc10d84307f0b0083a1fc702f7ddff0085eab646878e48f007ded4b7fbad17e00075fec0c0fd9bc4d00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108129,0x8337b3bfd64b26c008344887ab19aa3b00000000000000000007f36fc97f82cdeb007f7ec086e8e67c90000000000000000000739779b430646df00794249625c4e733008d227d80f7de43500875b5daf7f99b85008b4df7590b102a600857f97201ba5ff3008949ced2bfc8c9600834d0f3a28a568800870961cdb246c15007fab0b273606bb900830f583156700e70079fd707636a475f0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109499,0x7f4b3728017b7b90000000000000000000000000000000000007b619f7dfb73af40000000000000000000000000000000000006fa42d0854cbd26008934d838edeec7b00836f5b3c5dfcb0b00875e9f15689f4aa0081905fd1612451c0085559aaebfb42f3007f55db6e738e8df00830fa9d0e75549a007ba6094424cfa4e007f12c82d06c8ef8007581494aefd877f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,110656,0x853f082a4e118f5007f79c88f069bb370083658dd7f1b4531007d958200658c814008154aab84e86f01007b4edb6ac6dd2fa007f022b19d8e195100776da6e9ba1fb500079c4454b14ea0f4006bf64f86e89571e0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 224314579396167601174336598420005032072266877357619115409706201

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N71
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
