import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K1N63

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,63,29⟩
def factors := Factors.ofNum 4272 5185 4438

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d345afa23d4f15e000000000000000000000000000000000000d545afa23d4f15e000000000000000000000000000000000000d745afa23d4f15e00cf971b8acca2db600cf45afa23d4f15e00d1971b8acca2db600d145afa23d4f15e00d3971b8acca2db600d345afa23d4f15e00d5971b8acca2db600d545afa23d4f15e00d7971b8acca2db600d745afa23d4f15e00d9971b8acca2db600d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨51,65538,0xd5769da9ad8ecf500d548bccc7c05d6b00d5f3fb1cf84a39100d5b6dcaa644f20f00d74d2e47564ac1d00d722fedd6aad61e00d7ba78a44a67d7d00d77c94977d0973a00d91ed61e4e7969500d7c7f1b5f4f479c00d91e7cf815e123200d30baf907083be8⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨43,65538,0xd77a7671bc8049800d77d0976d4b662e00d77eba4a2384a8500d73fa7e70ccb97900d74d1c2795705f200d754c6a4791ab1100d30fab5aaf7a06b00d509dbae43f667200d5506db25f8376500db7db6389d9640800d75ed0d256ffc1600db9e6fca86e5ef300d77a602a43b74a500dbb00ac27bfd55400d77fe12bb0b58c700dba07768ff4871b00d759a3f7861cf0c00db421ab1a0dfc5f00d57b9e3fbaeb8be00d71cc069ffdeae900cdbf8b2f28c4fbd00d776178696a3f1600d778aa8baeda0ac00d77a5b5efda850200d73b71549b4934300d748e59523edfbc00d750901207984db00d3027e1dd4f5bab00d503450fd6b441300d549d713f24150500d90ac40cef2f3cc00d75b0345a6d8dbd00d92208c63466dc000d77635ed6cef5b800d92ed711309204700d77b82408ad934600d924aab26683a4a00d7556d65149a8d600d7c4479d49ab3c800d57507a14da965f00d37a80184d4341800cda41fedd537545⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨49,69138,0xd704536a41694ea00d706c263e4645ef0000000000000000000d54b222656a391e00d55c6f304d6527c0000000000000000000d10739db548fbf700d1ab41d9f07f9a600db96ba826ec07b600d7641df5c410ba000db77c8a7a2b3ef500d743fda6879804100db430fc4176447b00d7086d940571c4500d9ed61c01e801b500d567a8cfba47fa200d91bcdbabda557a00d3167f967a883dd00d33e404d3f6e6bd00cb344ba68e67b410000000000000000000d5f9a2fd188eebb00d5fe740061833570000000000000000000d53d722493f544700d54e93f26d9e8680000000000000000000cfb7b94a6043bc800d17ddd21ef688b100d91f0c429f2d09000d75bde697b698d900d90a0200ae92a1400d73bfb1fc292aa300d7cab2d401b891500d700e0c81a1211b00d75fb61b68bf65600d559b2226ced60f00d5954f1fb5767aa00d1fe5c839a4770500cfbb0dc3a15bec800c9909abba78053c⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨47,76628,0xd50799f5af70bc5000000000000000000000000000000000000d32502cbcb014b7000000000000000000000000000000000000cf03e4d32573d9800db10571b4f8fb5300d5cc53a567630d300d9c4c4587d01d4e00d576adcedfa66b500d9584c672d9a61300d50a22acc74c2f900d7c95ab4dce820700d333a4f9dcdf68900d5bc22e6aed26b800cf793d89a11233700cfc127aaa7c4c4000c77a5f6eb814994000000000000000000000000000000000000d3edef0b28ef556000000000000000000000000000000000000d3096ffc41e2d30000000000000000000000000000000000000cd82f306b41104a00d783078ec1c60c200d5b82e06511c5b700d742fc4225ec5af00d563f0b56c05f3200d5ecc7fa66667c300d3f2df9ff05b3b500d548dbce78c1d6f00d317a983d2f940600d3404c9890b6a2100cf3196d0211185000cd3bf58f4a8e1c900c5c98f5451b479c⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨172,82175,0xd584b8a7887aa5700d39f714057292a700d52f42558e34fd600d3365b66e38ce7600d3ab1c78d9afcc000d187273695da8b100d303a5af7520c6200cf7c683ec639a4100cfbf2910a44fcaa00cb3e43a50a66ea200c980186adcde9e000c1d6712b4824aa2⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨362,86475,0xcdff78ce762082f00cf06a819356b2c800cf0b33b27d18c4c00cb7803838090bf000cbadce404afe1e900cbcc74a1259c38400c3de8ae8d0ea8ab00c72d2835165be1f00c78fad91f3cbd7700d59b4b40575f7ce00d14b314cb857d9400d52a61288064a7100cfd1b7bc923258600d37e1d1eb2c064800cf0e4c730279c0e00d196b483b6586cb00cbdfe7a8e98a3db00cf1ad252bf7d6c800c7cbf94108b283b00c744db99f5e254c00bf0487220241af500cf005bf0c66fc8300cf0747a2c0cab3200cf0bd33c08784b800cb7948f2b988b2b00cbaf13af83f612400cbcdba105e942c000c3e6d8bd5535d5b00c72ebdb342db53600c7914310204b48e00d507d5d9142dd1800d14be2656a2515b00d380e7d62392c7100cfd2b4574574f7800d1ef1c3a302b78e00cf0eebfc8dd947a00d109a9a06adbc7d00cbe12d18228231700cd7713da7d99a3c00c7cd8ebf3531f5100c596fa1e82bcb5500bf07c2b3d0c9e3d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨418,89450,0xcb54407442b949b00cb5cce49bb4fa580000000000000000000c7ff4ea227a482000c920aaf5f5ed2950000000000000000000c19af19ec0ee22f00c39ce8e0ffea8d400d325bf4398d1c6400cdd2bd5a8abef3b00d19c2eb60a961d000cd3d0976def983800cffe6af8ef8c29600cb62bfe0de383bc00cf0ab2f2d85bfa300c9369a68f83a4f100cb80c1fd981cc0900c5226b70aa17ed700c38b02de3f15fba00bb4b2f0f304e3210000000000000000000cb55b911125740500cb5e4a9700192440000000000000000000c900cab3c4c4a3800c921db6433c1ba30000000000000000000c19d45e77c5103b00c39e40576511c1500d179c31537e071c00cdd4b5340cb3dbf00d10a83445dff50e00cd3e5e93828279800cf4b49d284f926100cb643eb196e609b00cd5c72be48398da00c937d31e5ebba2e00c9fb1c7ea3a924c00c5233d640f2752100c3035c743291f0a00bb2ce17ae97dc71⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨473,90868,0xc7c27a818b39b29000000000000000000000000000000000000c562c45ea4b6b0c000000000000000000000000000000000000bf65bd55e78ca7b00cf8a6afa48ceeae00cb375ba2bbd568c00cf10a576b0bd19500c9a0ccbeb12245d00cd4cd29f33d732700c7cb3cb8cda8e0200cb57611c0b631b500c58779bc7e9816b00c7e4e8431bcd1e600c13b42921add68200bfeb28d0b4368c900b7672eda565eba7000000000000000000000000000000000000c7c4e008c640d43000000000000000000000000000000000000c564256f6063ab4000000000000000000000000000000000000bf61e4cf5fe64da00cdfbca206fa246300cb3939bddacea7e00cd60f39d8c7df1700c9a33346796afab00cbb0618002d86d400c7cda9a62f101f300c9c0cdadf26e55a00c588f2fdbb4a33c00c73f712598c252c00c1398bf9e72a3ed00bf3931f28b52d7c00b742a4538f8d463⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨522,91810,0xcf22b66788f647200c79d7417ebfa92100cd8d510b1e110d500c7110624e0324d000cbdc89243cf84a700c525d8030faabd800c9dbfc57857b5c600c1d72309851869400c7378c29b1bf11800bd2ecfd1b8473c900bf2fe4070a826be00b3524ebf5a76dd5⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨773,93085,0xc1485ad0a34929700c152c0b23c63b2800c15994f1962e9ef00bda74eaa45c08bc00bde9edd0b8acf2600bf07f1cdb94bc8100b724dfa11849d7000b92fb7e3e9d985a00b98d74b30254e8a00c94ba674d72267c00c50340ed2907dc500c7bd9d23bce5ea200c34fbc93453d65700c70427033344edf00c15e3c03530fc7f00c3f241932e4208800bf13fd15b1ebbba00c12e15c0b27e71100b9c6d2f230de28a00b933ce75ce6b95900b113b8fa25a3fea00c1485ad0a34929700c152c0b23c63b2800c15994f1962e9ef00bda74eaa45c08bc00bde9edd0b8acf2600bf07f1cdb94bc8100b724dfa11849d7000b92fb7e3e9d985a00b98d74b30254e8a00c94ba674d72267c00c50340ed2907dc500c7bd9d23bce5ea200c34fbc93453d65700c70427033344edf00c15e3c03530fc7f00c3f241932e4208800bf13fd15b1ebbba00c12e15c0b27e71100b9c6d2f230de28a00b933ce75ce6b95900b113b8fa25a3fea⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨408,93970,0xbd8e73d5676fd1200bd9a032a55e81990000000000000000000bb10743b54ccaa200bb37a4ab4154fb00000000000000000000b3cb498ced5282000b5a68e89792066900c5919f007330d0f00c138b3112f67a3000c50b878e3b0151800bf91cb902f1e68000c3372655140fa0600bda20feaf3a3e8100c12ef75c089445600bb51bb6ad9bc73000bd91ecb49b87db400b724c940a1ca91b00b59e5fd969bbb2800ad4ab15627610db0000000000000000000bd8e73d5676fd1200bd9a032a55e81990000000000000000000bb10743b54ccaa200bb37a4ab4154fb00000000000000000000b3cb498ced5282000b5a68e89792066900c5919f007330d0f00c138b3112f67a3000c50b878e3b0151800bf91cb902f1e68000c3372655140fa0600bda20feaf3a3e8100c12ef75c089445600bb51bb6ad9bc73000bd91ecb49b87db400b724c940a1ca91b00b59e5fd969bbb2800ad4ab15627610db⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨479,93965,0xb9f1f253968385b000000000000000000000000000000000000b77270cd0dedab8000000000000000000000000000000000000b1819005e7530b800c1e2beb2d5e8fda00bd77dd3b5fe489800c1422e1d22389ef00bbe496957b0a5fa00bf79328a8dd217c00b9fcd0f547cb73a00bd742e0252a67bc00b79c6fe5bb3aaf700b9f67b06ec29a8a00b3434184b40ea6200b1f3bda0335470400a96f55c702e7b79000000000000000000000000000000000000b9f1f253968385b000000000000000000000000000000000000b77270cd0dedab8000000000000000000000000000000000000b1819005e7530b800c1e2beb2d5e8fda00bd77dd3b5fe489800c1422e1d22389ef00bbe496957b0a5fa00bf79328a8dd217c00b9fcd0f547cb73a00bd742e0252a67bc00b79c6fe5bb3aaf700b9f67b06ec29a8a00b3434184b40ea6200b1f3bda0335470400a96f55c702e7b79⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨578,93805,0xbf23eaedff355fd00b9c6e523c54f9b200bd8617e08e2c36200b92577c9775e76b00bbc7fd59127670500b732a8b8d4cde2f00b9bc18c8bb1c04400b3ddfa820c78aaa00b71d98593b0621c00af3a7106ab093b200af15578003aff9e00a565bb2a588873c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨333,99543,0xb38537426945eb700b39186f00043c8a00b3999cde992ef7600afd93d46e17ba7900b11161806e544cd00b12653aee43935b7ca92d71775de588300ab3e3f38593bfd300aba3c45bab6a5cb00bd0110b53969a0900b75fc2ff3f0228800bb42cfe8c71963a00b5a9a9b8189a84f00b9603a70c2b3c9400b39f1f19b05e45500b73bfa5a3d8a4ed00b1339e54cd95d8500b36b20ee1efae2300abe1e5ed44219db00ab657c9f323068e00a30579522a81ca3⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨311,100671,0xafddd5a1884042e00afeb881c83b13f20000000000000000000ad341051cec3a2f00ad5f8e5ed251a030000000000000000000a5edfe0cefb81b600a7bdd36d7ab094e00b93d046808d777200b3ac53ab5428b9000b78a695156674ad00b301159f8228be100b5ad044fb095dcc00aff511d5d61f53e00b387a249e9c790800ad7c8088da536ec00afe90c58612bc3a00a9362e35e0e2bf300a7e2f5680be0271009f5106ce38f6577⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨374,100885,0xad2eca571006e35000000000000000000000000000000000000a9a6ae6035b5f4a000000000000000000000000000000000000a3a30029b756dc200b58752d24a1630700b10627b5cadd11400b3e6bf1e5fa796900af3b1e8b144522000b309ef1c9e1e5f200ad35466a41b1f0700afea78c8919a56c00a9d59423bd01d5d00ad3609d334aceed00a558f2c1d38e4ca00a52949bfd603331009b7c573d75efaee⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨450,101117,0xb1ea4342008e97400ad452ffc71aef1800b13004fb292bb9c00ab859ad96441b2a00af4a54c1edcb35900a97b0ac40f4503400ad2b6713a38e0f200a713b7dc4fa659800a9679db491111eb00a15956bdf24b5af00a153af8c03784b5009780266f48f47c6⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨307,102181,0xa5a94c2275e519400a5b6b5cffcfef5b00a5bf84f42f81b7400a1fcdb60c716e2100a3256aaf800579f00a33ba1b8a0996967c9b492b3aefd2f28009d54d4e8b812ffe009dbfbbd791219ce00af34dbea613e4d100a99395d439bd8d700ad7a168e7442d8200a7dc32f8389a7da00ab928f72cad07b700a5c5855dd82090500a9614a67870a60800a349ba8295cbba000a590679d187d612009f009451002e501009d93f39a3a9cd1b00951e7edb8c40de3⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨285,102984,0xa3071e63c4647ed00a30e98388780d1e00000000000000000009f4f4957343cf7d009f7db136e91615f000000000000000000099114f0493a57050099e480aa39b357100ab7c17ba33280f900a5eb67c7460214100a9ce8e3d7b1a7c700a5209a8796791e900a7eccdc488b8b7500a313ccda894a85600a5b9c54a3a3122f009f9c918bb95b6c500a310881ea27c9a0009b4eaf0bd379043009b13ffa48d0d5ac0091754012581205b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨346,102982,0x9f50b3cf47b3ac30000000000000000000000000000000000009bd10cb6dcae47700000000000000000000000000000000000095d3e073fa7bce600a7d6de61c19c62300a32e4bb896a2b5b00a71f1017c88879800a164598c4df476500a533f14dadbe914009f57d149eccb25000a3177753e2d8e40009d01b63d272a553009f5d9fdb0b05be600977ad76f7ec9c6e0097584f9e728e410008dababf8ea8f934⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103072,0xa528dec56bdc735009f79e059c07d64000a3696e0e864e333009dbca27ac1bc25d00a18221edb1c9396009ba9fb40b70cde9009f59088708f9b14009932c9014a7c6d1009b9b433b9b0cec800938416bf576a05400938de2319ec7fed008996d6d8b81ce1d⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103713,0x97e833a39e95de20097f6a1fe5ce3b8100990021b5c426f0c009528463bfc449be0095521dc24ff6aed009569c5348f16a39008d789b7ac00840e008f9be7a4517bc96009105f76ac4b343700a173327e0fd872a009bd74ee9af031bc009fc0020388065a7009b1244c6113157a009dd7bbc5683654a009903520d23e2fc0009b9ae0964231861009578a2c245f8c830097d410047d8ae110091297e3d70f2599008fb6ef4e8cc9e0500872f6b695d9e4fa⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103941,0x9524d41d8be285e00952d14d43e730f30000000000000000000917249339079a8d0091a564bf8ca6102000000000000000000089d397a6e7eb274008bfaef2e3970ba6009db743c3f5eb44c00991628d53c03f9d009d087b26babb43600974366a4aec0a18009b17442f0e975f5009532bd347bba1b60097f06d78ab296b80091c6d9ee4f8658e00952e8c76a34d63d008d63dcbb8210b73008b8cb0b41931cc6007f2a10901a6199b⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103751,0x91589f2ad7ac5cc0000000000000000000000000000000000008dc60e5ac6595ce00000000000000000000000000000000000087029c5a73f9f010099f727720b4d8eb00953e7d44f50f2fd00992f97e280d932100937359a846247b100974167a8c84dcba00916046bab22cb7e00951d934e89ece54008dfd14476190d630091516c1366eab0b0089353163022d7220083a82a4d3507681007799981070b4946⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104122,0x971ecee6cfc922300916a86284b4c0d9009557a541c47da20008fa29a80832bc630093654cc401d0809008d81dccc1b86dc600912ed7948cac2f20089f6cef2b4b5e29008d3648f23f69a1400833019b109210f6007b798ffd73bbcdf00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106069,0x895a30f975bf2e600896c0828cddc815008976221d4402a1f00852761b5e44da6500857d09dc81cab0f0085a735804bae536007977c25443ff1b1007dcb7f36e5f8b79007f3a84ff91b929d00933b55bf3b2eae0008d8b7e6a3af238d0091703b9f3c6b525008bba361a9d52aef008f6c3995cfcd5d700897d0421ad0f379008d186fe7b1be2770085c1d9aa92832e00087bf60cb1c09c71007f6ca2b8b8b98d30000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108754,0x854a644b5d9c6a400855a32f51e2784000000000000000000008112b996f478d32008164f26df3046e00000000000000000000751b09a59e260350079d9d1a226b18ea008f41fa7e22cb3cc00898f8f07a4ab076008d6dc3b230369170087b1305cd6f979e008b5d841da82e205008564afd33dc840e0089068e8b6bf12710081979f7ef9871ce0083c7502769eab6c007b7800391803fb10000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110645,0x813c87aaf85d2ad0000000000000000000000000000000000007d20b3d868186080000000000000000000000000000000000007123dc0fd6a33ab008b37151001cfa2400857f2f6ded23bca00895b541e2ce872d008397f534d1d8aae008745f221e3c74bb008148afc80ffdee10083e50f168e155e0007d6ac64efea654b007fb38753d7341ad00771b38449d36e380000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111912,0x87229800e5535940081642f3798effc50085405e66a48e0b6007f75d182b07fbd60083270952cfda786007d24e844e75f5dd007fa7a0e7776306400791fa0070b479e2007b59fb43e83ca32006d5ce95630393a30000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1468640767590968111101430955642344933344921268529710652843158265

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K1N63
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
