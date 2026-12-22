import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N64

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,64,31⟩
def factors := Factors.ofNum 4270 5170 4433

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d344be6e6c093d900d344be6e6c093d900d344be6e6c093d900d544be6e6c093d900d544be6e6c093d900d544be6e6c093d900d744be6e6c093d900d744be6e6c093d900d744be6e6c093d900cf95ee0a070b8cf00cf44be6e6c093d900d195ee0a070b8cf00d144be6e6c093d900d395ee0a070b8cf00d344be6e6c093d900d595ee0a070b8cf00d544be6e6c093d900d795ee0a070b8cf00d744be6e6c093d900d995ee0a070b8cf00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨50,65538,0xd5d24973dd3aed600d5d307d751a706f0000000000000000000d72db91ab7645c700d7304d26bc5b1590000000000000000000d74f7f8304e1dcf00d7634f5881a820000d90f97eb9fa098f00d507ed5eb314c0a00d96a83fd5bd51db00d5606d128570d5300d9e35ea4b5925b100d5d3898d2edd2a100db416ab8560d5af00d731effe51f8e9a00dba399f99c99b9c00d76f6f59adc1b0200dbc05b07daae19a00d1f86f09fda1b300000000000000000000d721abd8043ef4300d72223ffa8686d10000000000000000000d77698fc67d0d9000d779da1a1394c360000000000000000000d79f03c409a7cb200d7b8057860c58a700d576012e2f8fc1200d5481efe04ff78900d5f32addd144fa800d5b60ab2de8651400d74ca581417c5ab00d72275dbfed3e7a00d7b9cb994febfb300d77beac4704d99c00d91e79199f4045200d7c7535ddb8f4e800d91e8a5befa557000d3108cbf4cfdea0⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨64,65538,0xd734b2ee12ebc08000000000000000000000000000000000000d714f6535cb2687000000000000000000000000000000000000d51277c19e2cd1b00db322229634fc9c00d7196dfe8312a6500db4ce6de3fd506f00d73014ddd4b28db00db5c26b9960a94000d735a7770303b2700db5212f7edda45000d719432c59e551600db0b4421937638f00d53d4441575167b00d72eaaaa4cdc1ae00cf67eb1827dd040000000000000000000000000000000000000d77f7fe1cd1b127000000000000000000000000000000000000d757a28286eeacf000000000000000000000000000000000000d551017402c9b2f00d7aaa20da9b4b7c00d75de52ce0c7fdc00d7d08ed0fae554100d779f91c73eaf2a00d7e694fb00add0c00d780b48925274ba00d7d99b246762fea00d75d1001e9858f400d775b8434269d2800d58706d2b95a00d00d392cfd4967353600cfafd79fd58b6c3⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨174,68897,0xd7c48ccaec73b3500d760bab96ad9be300d7a52e7152b54a100d74286380f1a1ae00d76dbd1683ddd3900d70972ff358c8b300d71c612adad7ac200d56fb1be8cc4af400d553d218275cb2900d32cff1cb43c97f00d1062b44172f45a00cb70b24a421aa08⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨343,75925,0xd5009078207ce8400d50542cc89835ea00d50858746a6ba8200d306f7fa0115df200d320f73df2d392e00d32fc752488a34d00cbda91b327dd45700cf2250a99e67f4b00cf7f7d9e405943e00db0caf6dd556a5800d5c6a6f1350f47e00d9c0f7d9fadeace00d57434d99ae42d100d957784ce283e3700d50a727122fbb9100d7cb7955d17cd3400d3392da398c131600d5c41e8be3393ae00cfb883d354ce07800cf93eded4a1e02c00c70ec08f247f84f00d3fdb9cb535553600d5038f3a12b120100d506a4e1f39969a00d304b98ece244d700d31eb8d2bfe201400d32d88e71598a3300cbc930cfd42fd7d00cf1df870c97c99500cf7b25656b6de8700d77c95230b645fd00d5c3f7d33bdec5200d73f2e2a091b8bb00d571f9fba237a8c00d5e9cf963522a6900d508bedeac297a900d5491edcbb4e96f00d336ef3865cf9fb00d34506e73dd604100cfb42b9a7fe2ac000cd0f6c149af7cf400c7004bb6fedb1b9⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨495,80929,0xd1b878650029d5900d1c031ed04ce5340000000000000000000cfa25a364236b5300cfc8c6d953735110000000000000000000c97f5d82cd831f500cb858f1cd914cc800d91178473f90b1e00d3c3ebe9ea2eb7700d7abc60e192341400d3594189cb4a03c00d72f7352ae5050f00d1c589572e84da900d5759296d26cacf00cfe21cbb682d03a00d34add51b3078b000cd12b4fa800fa7a00cb7e3dc36de9f5600c3506e1d7ea96b90000000000000000000d1b1cee17c68cec00d1b97e56ece50170000000000000000000cf99b525502447200cfbff3bb371b4750000000000000000000c95f616c14131a500cb743a7c2a9467000d58511887c82da900d3be4194a8c309600d5319806435870600d354b3c4ca07f8400d3b2d6e27caad5900d1becee451e3ffe00d30cec02908719100cfd92c645094d4000cfde56f6e39c15c00cd09a1d530d23ec00c90b30c2cb430f400c31603b95251d3a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨481,84478,0xcf548d417429412000000000000000000000000000000000000cd3490a17f294bb000000000000000000000000000000000000c74c2ebbfa29fc300d5dae3bf4f1834600d182157ce12b58200d5630dbbead716500d11912cb7acaea800d3dc52213a3eb2100cf598e4c6c3211700d310e561d4fc7b100cd4cfff34d3cef700cfafca62afc52bd00c927c9b2db7029900c7da2fcccf20e6600bf5dc1fe40a3682000000000000000000000000000000000000cf4b30c04410a43000000000000000000000000000000000000cd28c70c8319683000000000000000000000000000000000000c724f0039e6689400d352cf59f92389700d179d94a4005a6000d1fd053ddeaf9a800d1128c0c22b586f00d156921ef19250100cf50225bb25a8b500cf8ab8be015570700cd40ed8b4d46d6a00cd3a268585b5f3300c911e7313370aa400c54d9ab514f230300bf17adeb5b94bac⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨431,87544,0xd106e94afb086c600cf1ceae6ebb888f00cf7c607d6d839c900cd8c1dc65806c3800cde6753e49f596c00cbc515fc0662cfd00cd04a9654402ef400c980f4f09245bed00c96e23a9f90894000c3d899abbea4ecf00c181be38461cf6f00b9d851a7a3162ba⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨293,90623,0xc9051daa139677b00c90d21e0e65246700c91265b6cd6af0400c54ed23ae15196500c58541a99a1644900c5a445e1bfbc46e7ebd835280b6715e000bfc171306a78c4800c129de94836ccf000cfee0be0f0792c500cb866e9212ef8da00cf5490428de5e1200cb039392c1f2a5300cd98013b1018a9100c915fbfc43d761900cb8cf4a5b02e34000c5b7f475d5ad45300c7d70da399b966a00c156a30a058884700bfa57ffac18d88e00b75f46afd4404f000c905c307a48390200c90dc73e773f5ee00c9130b145e5808b00c5500152dee9c2300c58670c197ae70800c5a574f9bd5472e7ebd8a5bf24ff3c1800bfc3c3b1d5941dd00c12b07d538fa7bd00cf3d73ccaf2a46900cb873f8185ab89900cdb85db39e7a18a00cb0420620812bf700cd09255364a425400c916a159d4c47a000cb049cce2e2cf9000c5b9238dd34571000c73c7d6d2248f3000c157cc4abb1631200bf1845feb0dbded00b762b9a292294f4⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨375,92960,0xc53b97769a4a20e00c544b0293aca1c90000000000000000000c1a669fb1e8dcc000c1e591b66d750b70000000000000000000bb53bdd5a5283f500bd398cc9bb4013b00cd38c7d36201acb00c7e940e34db793500cba49e74c046de300c73d0b985a82c4d00c9ec2db66919afd00c54b050e7199e7c00c7dd65bc004517b00c307d1f1d0fb83f00c53496575eb9fe000bdb671894ecc5f700bd316d535d296ea00b3e88b994d316e60000000000000000000c5439583cce5a7600c54cb209634ea760000000000000000000c1b486a8463ada800c1f3c6b02b6d69f0000000000000000000bb66b551fa65fa200bd48a5462aab98f00cf61c986088b04f00c7f41de24a6338e00cddbc37aeebc28900c7442575b32d01900cd165a3a51a08ee00c55309898fb28ef00cb0dfe313b0713400c30ef4245e3d7e800c75d0b4d331540600bdc5c20ea7aa40b00bf5978389b102d400b3e1e75d6f976f8⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨809,93844,0xc1856415b900a3b000000000000000000000000000000000000bf1bc418234ad54000000000000000000000000000000000000b921a6897c95bf600c97c49f9bc2878700c5284194effbd8d00c7fb8d19497b64800c37d807fc44587300c72806c566f76b100c18dfa00d47086a00c52121a450b8efe00bf3d2e8fdb2d64500c17e72519dd229500b9e3c8565453a8e00b978e4d6f72308400affd9f580b9d48e000000000000000000000000000000000000c199eb45ac0c604000000000000000000000000000000000000bf2fbc8623e9e1c000000000000000000000000000000000000b94df03e9b9001400cbae256c89e386b00c5355bab3f4d6fe00cb1f0be47516d1100c38f214ea54d6ac00c94ed628a8473ae00c1a2a2f1e3a04a700c747099d6b8e2ed00bf518b9bdb5be6800c3b0962e711306d00bb0c185eb48710d00bbaa4e5765e990200b14c5fcb1d438a4⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨900,94084,0xc902d32f484f75c00c17d98c81e8811200c75885ce2041b9200bfec690f3dda84900c59019c7e9f025300bf01ed4e0b483c900c381bd616b6339a00bb966dad6bf77e200bfe8e5600fa566700b7211e57059c10100b7c9e1e83dabd2c00ad66496179358ed⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨532,99367,0xbb4d80af9c8ad4c00bb57d7ccddae32800bb5ea259652763000b7a3aa5f7d0236e00b7e21fa24f6433d00b902db0c647e3327eb12c853370ed3ed00b32d19780e6588f00b38a666e20a77ee00c3b1859bba8758e00bf28933c47681f800c3111cea426792200bd687423e6147b100c12c2efc9ca39b200bb6342cf9a6e20c00bf11a6db6b1eb8500b90e25a2896a84800bb484e7e0ebf3d500b3c38039a90001400b35f89668d79fbb00ab08d5220dac506⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨322,100287,0xb7a5359440e5d6900b7b0ddc0cc2fc500000000000000000000b518e7a4fc8daf900b53e8f3249ce4110000000000000000000add440fedbed6c700afa629dedf29da200c1123efd724c53f00bb71042a851924700bf5708e3d5c188400b9be03504fc4a3900bd78f80bbb00d9f00b7b8fb2edd4a05700bb5e4e4b1a7188300b557991a30e956400b7c4319b3dc23e100b12418a1a65bdc300afcf5a782e63c9500a7462f8b277c4f4⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨376,100391,0xb511a2b11a4a94a000000000000000000000000000000000000b1878075c2718f5000000000000000000000000000000000000ab8ccbafd4f229900bd5b536ce6a772300b7cf871017b43c100bbb2b472996cca700b718afb474cec2300b9dfdbce5f0225100b51744d56e8aaba00b7c11da3cc4202500b1b0d38b857248600b52230bc45f0d1700ad468b43a2ebbb800ad1dec371a34fb300a36de34f2edaf63⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨456,100687,0xb9be106286ef81200b5269b2efd1fb0f00b91604e03ffc68300b363183cebe408100b7307165f256bba00b15d0bf2270796d00b516d3fbb128bcc00af01bf934cd716600b153770766da7cb00a946f8ad45e8ee200a945b2c4485d770009f6f4fb939b74b7⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨318,101917,0xad8cef108a40d2e00ad994904efdc1e800ada165b35f861ee00a9de22c9790140500ab1383e190b217f00ab28484402700db7ea3350375d9afa1500a541ab868f106c100a5a6e2e6ac0fa7200b71eb0a5728e76000b174b1aea38be1a00b560036c686d20400afb95c5313891d600b37891ee2269e4700ada6ec87a0f536100b14c6896f6c4ed000ab3575da47e2bf700ad7b2bbf040eb1900a5e4d4e0e44f6e000a57e353d20ae402009d0d75ce60291af⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨290,102928,0xa9ee8f6ac769f5500a9fc73821d2a7410000000000000000000a73bf53369a195800a7676fe1e0963ec0000000000000000000a100d914ee8ff2a00a1c7d6f5809fd9800b36610b978cda9a00adcc0b9730743c700b1b40e1f20410d300ad0e772aa36483300afd14b03f29c39600ab030f9a14847d100ada1df72a27fdfd00a7845cf67a8996a00ab0251afd5d824800a33b56b3f9dab8100a304faae257cb7c00995e1d5d1508233⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨352,103102,0xa73db7aee09d804000000000000000000000000000000000000a3b6aafb6132eab0000000000000000000000000000000000009db7253275c61fa00afbff39858244b600ab1d8f15c23977f00af10c914d02565a00a9504c73397e5cf00ad246b4ecd1798c00a7445f5761b326d00ab092cfb8acf16700a3e5f522b9f510b00a74b5b7ba520dd5009f640a630b435c8009f44a3c3dcf7260009590f9f638147f2⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨422,103323,0xad1c4ba91181eb900a7671733aad4f0b00ab594765b6b538600a5a588351560bb200a9700a45293ef9800a39303de42e826b00a7480cd93f65ad300a12187d2ca36a4600a385cab2a5b4d06009b6cb3b1594e330009b786ac507270cd00919ea48a30b7b14⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨286,104382,0x9fcb0509daec03c009fd947e25ad62cf009fe2a5a7bd53498009d101ccb21b5ad1009d390dcc107b88b009d5061bae21a70b7e9564d56a674ea6700976c75b547b47e70097dd5b19b013bd600a96aa622182aade00a3c38c39ebf5eb300a7b2dea04ec182f00a3051c8263ce1c100a5c6770e6433a4f009fe9073d96988fc00a388aa82e288eeb009d5f2f4df247701009fb9d26c33338de009911397f17d58bc0097c75b2554e04a6008f372c1c02b14b2⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨265,105161,0x9d1ffc09325237b009d28031bb3bc8570000000000000000000996bc9ec6d4c00f00999cea47a47e56d0000000000000000000932c927b1038c4300950602c2ee5c30100a5c3efb8277a4ed00a116914433dfaac00a50d7c3543d6422009f40d899376744200a319e9d2c51439f009d2d99c945a950e009ff1a1ea9cb993b0099bd96e6041deb4009d3012d88e2ae470095680d3fb581e3f00953a9a57f59e405008b9a07249318020⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨326,105125,0x9975670d53bc63000000000000000000000000000000000000095fe627847fec28000000000000000000000000000000000000910345695b2038f00a31b88196e1a435009d5b5877fd2a0f800a152e07bfc3c5ab009b9196c7509d94f009f64fc6df87a79e00997d20ed9b6cbd6009d3ede333215ee300971a14bc90105b800998a8ab61ec8c6000919da8641c9339600918cbda370120b10087dc8b3821c3e3d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105199,0x9f6a073f7d2a76c0099b7e849d1ee38a009db01a9a5ba12d40097fbb9db41bad17009bc5598dc0482900095de7ad46ebc29400998ec24d2e32d1c0093549489baf26760095d68b4b264e471008db15902860b9a2008dd1176e35365360083d0063c3715388⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105844,0x931641fa05b5aea00931e5ccd3cd51cd009323c56f8683caf008f4ec45bef93584008f7d37d9edc07e5008f977a5b87c7c640087af20dc73f559f0089d13ddeec8d313008b272acfe540480009bcab3744ed94df00971601b3326d0cb009b0f6a4bb00346b00953d70a7e124e63009918c209cc8102b0093275a623408c3f0095e1e0eb97f2833008fa7fb20398f3160093109615a66215e008b4ed645738b5a4008b056a904f557aa00815c739f5b44886⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106060,0x8f520c3f3803270008f5b68a757113bd00000000000000000008ba7ab7f94a87ed008be0daa1ba3c2d70000000000000000000850f20c5c63ebce008720d1021b23031009912d106b4b168500934c4934e5ea24b0097448678fd8a51900917b122533f566c009550a9554fb7481008f61d2f8e306bcb009326bb34ac510d3008d0323981d29a4c008f63cf86230d052008793a1fcffb58980085df8de8fa082920079680f92cc9065f⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105869,0x8b91cd3a292bc890000000000000000000000000000000000008905b1754500dfb000000000000000000000000000000000000812dbd4021f0f5e00953e52a176f5252008f80b85d6986fca009378a7d74adb5ac008db8105805cf9a90091879c70f7c8c90008b9a92475ee760b008f5662f50aa6cc6008924b336f192ae4008b8f94b995d995100836186cc9340a37007f0bfa5fe24af1b0071feff58fb77fd0⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106285,0x916eac6ce20b905008bba664fe3e5246008fae908d58c02f10089f4d99e0b37c6f008db74c1647dda7f0087c59c1c0da9945008b6df441ae52c52008523642664d90f2008771d140e8f69ac007d63358ff25be1c0075ee2d9a111987600000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108326,0x839a48d90012ec90083af41e906907e10083bb21e4132317f007f59859bd89c362007fbccd88e6451cf007fedae458bafd720073b6e94e5dd1e4200790c5c7fd530e5a00796f6126f0d001d008d96b7b13d9860f0087e6d1aeb054ceb008bd135d67e6616800870ab0fca082af40089c3450d8ed61cd0083c33945a64ae4f0087555e4a0142fbd008106479ba6f0fd900830d53210f10e7d0079a9eb1cf277f960000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111110,0x7f8a227db3d2ae1007f9ccdc4197999900000000000000000007b440dce7b51570007ba39e2c4302ff400000000000000000006f4a9b4ca54c1cc007514b9cf0347d4c0089a260af0e35c9e0083ef698b4cb50ac0087d159f3925634a0083070daeac1d6ed0085b3eeaa1fd9d6c007fa93119d2a03d4008341a2df3c6da6c007bde85610ca53b9007f138231f4274f10075b7319a2b1db610000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113059,0x7b7be95358efdc500000000000000000000000000000000000077564c4ee6f80130000000000000000000000000000000000006b54e946d182544008596eb287b0cc90007fde419e7cc21880083bcc8c9b13e02d007df2ae40950db8100819924d9602b2f7007b8a56beb56cb72007f2aef74c2b6fcb0077aca3fd215f963007b0886f2316ee5500714ad1c181bb2de0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114364,0x817e876e9a83397007bbf5c8635b73d8007f9cd0029256aec0079cbc47cee8d3ab007d748f9299d43cf0077617a7345c3713007b067981a17721d007355ddc4dd9eb640075a53db8cad56610067978d32da510620000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 236648683046960916349531229711975552841281034219959438509557778

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
