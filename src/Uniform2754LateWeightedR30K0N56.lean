import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N56

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,56,30⟩
def factors := Factors.ofNum 4291 5303 4473

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34d1917bca7bb900d34d1917bca7bb90000000000000000000d54d1917bca7bb900d54d1917bca7bb90000000000000000000d74d1917bca7bb900d74d1917bca7bb900cfa05f5dabd1aa800cf4d1917bca7bb900d1a05f5dabd1aa800d14d1917bca7bb900d3a05f5dabd1aa800d34d1917bca7bb900d5a05f5dabd1aa800d54d1917bca7bb900d7a05f5dabd1aa800d74d1917bca7bb900d9a05f5dabd1aa800d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨62,65538,0xd5ce330acf69cd6000000000000000000000000000000000000d72ce8a46fd8c08000000000000000000000000000000000000d75e16189c64c4c00d90cda185cb95b500d50545826346cc400d966d7fcf97d7f500d55cdd97b18eba400d9de63fe2b81dc500d5ceb4c0ac9ff0800db3ded283190f7d00d72e8b7c057694900db9e3feff9baa5c00d76a3619c87e54e00dbb660f5c1597d800d1a9eb93b48b4c7000000000000000000000000000000000000d72718b2a2a50e7000000000000000000000000000000000000d780017ad1f2458000000000000000000000000000000000000d7bdade03775fd600d57bc0d5462ee6c00d54dd210b693ba900d5fad29321b6e3b00d5bda1428b72fba00d751b0115c0629600d7276caa14eff2000d7c03b13dc7ddef00d7821fbeceb6cbd00d9221037c618afb00d7cd608fbbfe55f00d91eddc5691ae3800d1d537a32c37574⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨169,65538,0xd7a20aed3cf55c500d759374dfcba95c00d7c6652adaf0fe100d77434cd49160c200d7da7097eefd36a00d77958eb55e939000d7cae429c5bf3e400d75349e73fc69d300d76338c5c369aaa00d56b1893416f38b00d33e8de8a16fdbe00cf3c527754899f1⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69179,0xd5e4f9b9633dbac00d5eba6e31484d6000d5f0096a937d49300d52127d3f184e5e00d53924f3992f36900d546d0147cec83000cf3880e884c5cfe00d16b57c7a0873b800d1dbbde85c80d1e00db840fb8b990c8800d753566714adae600db6589d43b635ab00d733c5a31e6907400db31c18d38144f000d5f306302062dba00d9ce57eb816243100d54f7c806189c3300d9065726ed7ff6900d31043f4ea0af5700d331f330ffa0afe00c93a5d422a3f3fc00d5e25236eeb2f5400d5e8ff609ffa10800d5ed61e81ef283c00d51f298ec1bf10d00d53726ae696961700d544d1cf4d26adf00cf2f72c1d2f787d00d166d0b447a017700d1d736d50399add00d9182083db999fa00d751a8cc64ac37c00d902e1e4866757800d7323902ae92f0900d7bc0e066ff479f00d5f05eadabd816200d7511b38059007900d54d7e3b31c3ee100d57f3826c3c353900d30e006b3d9763600cf9d20a3cb2050000c9286b41f2ab3a0⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨591,76526,0xd3d4d024bf8009d00d3dbb1adfcc448e0000000000000000000d1e4cac3f04ccda00d305fcf0ea5e0390000000000000000000cbbe393d718ea2800cdd1db87c2087fa00d9f1acb368725f300d5a3e3130374b5900d99c370e0deb80600d5548333c23e18400d937cbdda52c15500d3e0701d4719fdf00d79ab3236119a7d00d312dc2a93167d100d58628a6ad147f000cf4a958201e278100cda691cde12838100c56eaca75a909a00000000000000000000d3ceeee9741edf600d3d5c89759d884e0000000000000000000d1dca191f111b4f00d301d3e39d5f9b20000000000000000000cb9dee5e0fa2ba600cdc051143b89d6a00d769baa0d987f4c00d59f776035c654700d72cca857efe46600d550bf169d54e8700d5c8679971a6e9600d3da81ac53d8aae00d52df51916b7c7000d30ea622811068d00d31fcada9a23bfd00cf416308bd3668800cb2cda9a21eb65400c52d7d62949de12⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨480,81806,0xd17cf541b1f4030000000000000000000000000000000000000cf66b6eac565832000000000000000000000000000000000000c96fd4eac0a504900d7e7d91411384cd00d391898bb7df18100d778a93be2570a400d32e378f4ba5c7300d7059d346d0caab00d182048e03d9ef600d53602cf7b47cd600cf811cb0c98605d00d1f77cc547025b900cb55e32759a97ca00c9f468cf8e72d0d00c162491edaa59f7000000000000000000000000000000000000d1742fbc25ace65000000000000000000000000000000000000cf5b45f04d68f00000000000000000000000000000000000000c9488c36b0bee9e00d56436e2a6a61a300d38a538616479b100d5144ac524928f600d32850b4ba6d8c900d3812171cd122df00d179319d7ce57f400d1caf745cc8f5c900cf7567e288fb71600cf76d960dd4ef6d00cb3fefcd21b1f0500c767c7d9c0af43100c1217a8a2a00344⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨458,86061,0xd3256b9105173fa00d13a1ac188a6b6000d1af6cf8297597c00cfbc348c48bf0a100d11865e7c67ff6000cf02a691279147c00cf3035d30fde96e00cbbcb07129e683d00cba9dcdef6e42b200c701dcd7e6eb5b900c388773d171876700bbc674015784394⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨317,89949,0xcb2800a46fb34a100cb3127b6ff2ef6600cb372a93ecde27d00c7743e2451309fb00c7b31fe3489612c00c7d6f429f296cc36ebf7ec026231d3c800c1d930effb04c9500c33c6b3639fb67b00d314c066abc60f000cdb6bb3c46ace7200d1800d6c54e0d9900cd2584341080aea00cfce3f064c1f41100cb3b42feb1176f500cdc0c7e26ab89a200c7edb08fb2f49d300cb03051ac091f8300c36d4571d6477e900c19533513e1bdd900b9411b10ef689bf00cb28ba5bc7ea5b400cb31e16e576607700cb37e44b451538e00c77591df028840400c7b4739df9edb3500c7d847e4a3ee6ce6ebf8668fcf897cb900c1dbae4ad04e40700c33da9e3a4a023200d1689329b5d82ed00cdb7a23fbc961ab00cff780833434d6500cd2621524180e8600cf30a1e4f05e0e300cb3bfcb6094e80800cd2af0bedd70ba500c7ef044a644c3dc00c96202e875c6ad500c36e841f40ec3a100c111829c73f63e700b9446f208194d11⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨432,92890,0xc75dca8b2d2cc3400c76820ba946e5d30000000000000000000c3c5cbec446730c00c506cb0d9b19f630000000000000000000bd3b272bab55bdc00bf3e5526e948b1600cf5e4569a3c8fc400cb12052ecec7c3500cdd6b33836e8c7c00c9628eb30e2ce7900cd122fb6e03057a00c76f52cc1f2837100cb06ceec8f2f7ba00c51eb919da9d49600c74982f6ea403ea00bfc4fee5274bb3a00bf11efeae2b322300b59dc4b204815430000000000000000000c75f54b340152b100c769af2e170a03e0000000000000000000c3c7f7dba4bfa5f00c507eea388fcbf70000000000000000000bd3b6e2b21e63e700bf3f91c73e8d99b00cdc966dbe82a3de00cb132a1ae3570dd00cd354b52240f3cf00c9640acbf41914800cb6a0509113a76200c770e42caba60a600c95de746eeff18100c51fe55406daad600c5bd06c4c0b430d00bfc6779850a38ed00bd7440bed741a2800b593b3ff9eff232⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨454,94204,0xc3a3862759da8fa000000000000000000000000000000000000c127ab548351000000000000000000000000000000000000000bb08b7a6a14859000cba341d252e76ca00c7461503877481e00cb1643aa187b65300c5a11d57251fa4000c9416d2ddac81bf00c3ad2420833fae900c734adc0ab6dc6b00c14cfba64c0136300c38aea88e87568e00bbdbcca220a405800bb4cf12d1e68cc600b1d3eac93a5ffea000000000000000000000000000000000000c3adabafc9e2e10000000000000000000000000000000000000c1305ed8acc19b7000000000000000000000000000000000000bb18e2955f847c100cde107ad080e75b00c74d46016cfbbaf00cd3f43725046d3700c5aa5cb156695f300cb70c8fbf45c47c00c3b751936c77fb500c96228ba66afdb600c155c715877767e00c5c51a47447575900bbed3b727baaac100bd7dff55fc3bcd200b1d082a2399103b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1000,94711,0xcb1a4a80e9303e500c38dca5bb12702600c974a35770393e100c1fab72449f9a5500c7ab115ff32f02700c1031f4d65ed79300c59337e4354382a00bd8585fa1c8f52900c1eae671e3cb23000b7e1003f2c24d7e00b99acb09db65de200af0412c967969ee⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨583,100777,0xbd401ef084c6de700bd4aa9c05541cc500bd519640f15185b00b978127324488eb00b9b485c00c3024300b9d6f75d80153c96eb1da66e1558c5b100b3e85693fa162d100b542297af02a7fb00c5ba9c2ee8fe65d00c12d3d6a272250800c512297d231d28000bf670deda7369bb00c325b7fb5c912fd00bd564dd901c6a7c00c101520770f03d200b9ecd2b522b1d1900bd1d65d6846127200b571e4f4964866900b50b4b2362933ca00ab7a2a9d57df023⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨306,101910,0xb97de1cfad4617600b9894e7cb4019c90000000000000000000b5dc3704057bc6900b7115849542eb6e0000000000000000000af68725b1cbf4ba00b14b5e4c3f7630b00c309f9741cb3f7b00bd63538d3b937b000c14677c990090b700bba453180b6e0c700bf5d0e3ab76c6cf00b991443f486bdf300bd37f37de74b62100b728d01f79d98b000b97a0788c723f2200b1d164deabf749600b15534aaa1aa3ec00a7bfb26f349130b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨363,102058,0xb5d7151e7f78f25000000000000000000000000000000000000b33ecfe36b2c842000000000000000000000000000000000000ad25a8b950bdf1500bf3e5c58451c14200b9a5ed9d03f582f00bd86fea53c53d2400b7f443ba79a3dea00bba4733f6a2c22500b5e1a326c5fcb6500b97c1a139973a2a00b3643959dc40fca00b5d2bd471c0533b00adf22a8a2e50eae00ad8d6b347e8f4a800a3e176573c2daea⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨447,102238,0xbb82fe061e33fc200b5fc0ded032de6600b9da1f7285436a800b52c5582d8199e200b7fb136ff989eeb00b31e95009de022d00b5c21ba26a6dd0200af9474ead547f9400b30524ddf83c6b300a9d6384a0f410dc00a9adf538ac01540009fc71512cab441c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨312,103339,0xaf36134985ce11b00af403762aaf0df900af46e06db0cda7400ab63e0558847a8800ab9d11a9cc18fb300abbda817c6d18c66ea396da467a2b4af00a5bc99d9d6f9d6100a7271497831c6f300b7d8ba784db558900b331a1beb45087700b71da8c679a595100b1639004d649ac700b52ae8f15a9f7f000af4b6a1019e58c300b1ffe4eb1e978af00abd255e6498f2bc00af1502f5508549800a7539f53a49ab8a00a5e615b9fca178f009d404787f3c0f8c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨275,104248,0xab71ee268186c1400ab7cf82c46fd3cf0000000000000000000a7c254f98ba9da000a90281dc22aa8cd0000000000000000000a14b8e44bc5e86a00a32f9e54d758cad00b5198cad9e4cf1800af68055afc05c6300b351e3e7c36e6ba00ada0691e6c7b6ac00b16139076a0436700ab84a900412b93700af34763f27c872200a918b664a86f57e00ab6c53d25de8cca00a3aba3d932eae9b00a34175d8702dc4c009995a4947c83f0c⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨329,104337,0xa7c8564b4ad6565000000000000000000000000000000000000a52dbd3d86256620000000000000000000000000000000000009f11e9faf0ba58e00b15090cc23af7f900abab61e9e4e8f0100af945520ecd461900a9efa11a201e6c300ada930929b01fe600a7d28ceeb88f0ba00ab77b05cb71adaa00a55121a980e081600a7c273dd28c308c009fccafdbccbced9009f824f03a5829790095c17bfa984d694⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨407,104473,0xad98c9e9713ab5f00a9015ef96010b8b00abea29d909036f500a729cb1ba003daa00ab00868575dd49a00a5161d974800a8f00a7bdc4e6971c5d400a1807b6023a419a00a3fb3201b3aefea009bbc06bfed83484009ba8673d50e1eaa0091b8d8ae996a77e⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨273,105497,0xa12f13c141d665a00a138eb28303dd0400a13f61d405745d9009d57a98af97a1ea009d8e07c912e26ba009dad0235ce60e5a6e9592accd483d2ab0097adcd8867193b500991ba08f24fd46400a9f3f95e0220ede00a5367c0d5477b7800a9280df978a523e00a361ff2698a020200a72fc5607e3544500a143c9250674e0400a3ff02aba3f062d009dc0aa92c6c4bde00a111877bdf8a5fd009945b01b53a6bd80097f16f2b7792deb008f41445ef94cb54⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨240,106261,0x9d6d501a3708d1e009d78136fea9a7c3000000000000000000099b97b336964c720099f94cea994423a0000000000000000000934f3ac572eaf6000952bcb7182ea9a200a72ad2285d3c4c700a16f993fabdc74c00a5600b397a74ea2009fa186590feaf6600a369c210d27a347009d7f92d25753f7900a13750a4c369ea0009b11e52a125e6fc009d6cc4dc6d5ac450095a1d8e2c828ce0009550094fd3f8c42008ba0228e4e82aa6⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨294,106174,0x99c81d73e7cda73000000000000000000000000000000000000972c059a75fe0000000000000000000000000000000000000009119067b0f75e3600a3677ee3803360c009db7d4abbb0955700a1a8b6eb29a74f6009bf5d97130e87da009fb7fa7ffdd94c10099d225634c34ced009d80107ac2a4af200974e2940b5124dd0099ca2fb9e9e231f0091cdc1f9ba3fd0400919aa3479c9f3500087d67c203e53197⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106152,0x9fb852615ad5822009b0b7b362512101009f0403b4f032d1100993104ee7d1e5ac009d0c9f1657f7b80009719b96e87c4d310099ce5b8d2fda2f800938409602ab1299009706f07db0a434b008dcb57b362f8afe008dcbcd410de92180083b5ecc6433e7bc⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106743,0x932d8f133bff5900093371a597aa78a500933d78de37010d1008f5354512df1ea7008f8840c49a3903e008fa62bfcbb767df008712ba40c19c09800899204bb541aa52008b0b4ebc0071c1d009d04da2fedb1d3500973baf0aeaee79b009b30e434d1be19b0095634c002bd040a00993539380eb2312009341b0a600824a10097014e8b7f75be5008fb8f96f248f24c0093102811097d80f008b355b618fe43dd008932a333a5a88a4007bc78cce023a907⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107334,0x8f4fa611c149e13008f5a168c94838d200000000000000000008b806e76b924a37008bbe5fc7392f7ab000000000000000000081d79cb7ded5f130085a0c60fe8c7205009921e37a29a77a800935d94f8cd00cab00975121c8c40f646009187bbe36d9ca5e00955525c36ea70b9008f6141850f36fa500931f0bde13faaeb008be6feee71cd18d008f3e421ca1daa40008741d6c4cf6405000814ba3eb1ca81a900750b1e35ee858ec⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107540,0x8b77a640314dd4600000000000000000000000000000000000087bc748625b6f010000000000000000000000000000000000007dd826b4f7c978e00953f3a1ef9b918b008f809fe86e7f7960093725d9f3104de9008dade8094850cf300917547f4d47c36d008b80d13457912c2008f368a2beec6f770087fc0f1728cdfda008b48d2edb5066af0081e6bb37420b2ff0079012c70e63521c00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,108335,0x915a98e594721d3008ba04f64599a156008f8dbfca1d164ca0089cad3575192af5008d87a6ea464726f00878c2f23c7570af008b342ffdb53e5a10083ce0954e3129fd00871400cbc6e53e4007b125ce1c25fcc80000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110717,0x83475079485ee30008359a1d430b007500836400f4fa2308f007dd171314f88caa007f376ea0c397a33007f5e2eddcb0ef9c007153039faa157b500759e903a09983d500771bc35b463d9fb008d67e5011a68aac0087ac4f25da8e34d008b90ed0b73a25ab0085c6d595d8f5828008974b6e34845f5900836b121b7b2b3490087058f7bd3ddfed007f76a9febe1deb100814813a1e579720007748fa7ac444da20000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,114004,0x7f1cc6bdbddc080007f2c45a50b91b7b0000000000000000000796ed471946cb670079ff774301a171b00000000000000000006bfeb83c33415050071ab7c1c9fde083008957e096c6e84f50083941f83898bda9008772a8ede01d88500819d4ecfb5fc7bb008549a49ee99cb90007f368a3a58cf37c0081bba4f2b71a6df007b2c4140f576ff0007d2b7c9794b7b220073533b770cb06ad0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116674,0x79ebbc1a61074f300000000000000000000000000000000000075566e6fbb7f4c7000000000000000000000000000000000000690751af72e47fb008532caf27b2952b007f64e8ff516104f008342b64a25ace84007d635fbdd908480008116b74d5fa23b7007b0116cbd3edd47007d6e79b2ea9d5180075d2947ea382a1d00790642434b721fb006dff0c5bfb069480000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118679,0x8104c87cfa5540e007b2d1bb648ad946007f0d3cf5cfb699f0079258a859601417007bc5193d5665f7300759900afb25d1ba00791e74d117a84650071406cf5f0bbc300073891d0a5d26abe00653acabb34fa6370000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 716227251806022714018752115253097648694218941322715403031109398

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N56
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
