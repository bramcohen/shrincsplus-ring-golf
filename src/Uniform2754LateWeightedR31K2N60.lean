import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N60

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,60,31⟩
def factors := Factors.ofNum 4280 5233 4452

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d348b37b4161ca100d348b37b4161ca100d348b37b4161ca100d548b37b4161ca100d548b37b4161ca100d548b37b4161ca100d748b37b4161ca100d748b37b4161ca100d748b37b4161ca100cf9ae05a11ba3ca00cf48b37b4161ca100d19ae05a11ba3ca00d148b37b4161ca100d39ae05a11ba3ca00d348b37b4161ca100d59ae05a11ba3ca00d548b37b4161ca100d79ae05a11ba3ca00d748b37b4161ca100d99ae05a11ba3ca00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨55,65538,0xd5cfde9a38e101e00d5d09cfdad4d1b70000000000000000000d72c05caf41a14600d72e99d6f910cd80000000000000000000d74cde756e96e0300d760ae4aeb5d23400d90e390b65e243f00d50699793cf96f500d968adf1127025300d55ea547be4177200d9e0e0dcaffe71700d5d11eb38a833ea00db3faadab06417700d7303cae8eaea1900dba0e865b86c06d00d76cce4c1776b3600dbbb4b7979a93d300d1d09d8d048c5580000000000000000000d723f6653c731b600d7247003b469c910000000000000000000d77965b6bab5f9d00d77cb0fb55cd6fb0000000000000000000d7a1419bf5e19c200d7ba9152a59aa8200d578a6c8577576500d54ac456a21b87900d5f6b0e867e190500d5b990372d29cce00d74ef6c2661e2c200d724c2df68e0c6400d7bcbd9712b414200d77ec816e36363800d92016383c49a1400d7ca0ef6250210d00d91e816735579e100d1faaa5698e061a⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨71,65538,0xd73065e14068154000000000000000000000000000000000000d70ffd8043b1c48000000000000000000000000000000000000d5076cc5d2db8b100db2ea899295ed6500d716335e6611b8800db48e4450f966da00d72c59f764f42db00db577f9680447de00d7315932315a23d00db4c9c87306e66500d71444cfed117d600db04bee8c020ee100d531f9d55995a8100d712bf02daf35d100cf3baaeb63d97e6000000000000000000000000000000000000d77f2236281573e000000000000000000000000000000000000d755eb631b1989a000000000000000000000000000000000000d547c499b08367b00d7aaf1438e1163f00d75e6e49f72757e00d7d093ba1b16ce000d77a3f0c143f7e100d7e5f79fbcbbe5e00d7805911c0e9b3a00d7d7b30359276fd00d75b62be516d64d00d77123ff848e5c100d57e217156938e600d371f3f302804bd00cf7fac12f47be03⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨185,69015,0xd7c0ef8013cea3300d75dd6f9ac2634000d7a0d6fa91122fd00d73f01ebd4e4fa500d7688dad4bb306d00d7053d1179c48d800d716589a14d861000d5661c468de571100d5472127ba51ff200d31bd67fcf5975800cfcdc74b3fd545e00cb367cd3d22cf39⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨336,76182,0xd3ee9949261f2f300d3f7d7cd323895600d3fdea0fbabff9300d1f1f6e95abb09c00d3124d40d93e3af00d320ba7e3d823e900cba1103a6c2a84000cf0a26f9e98dd0100cf62042ada9bfe000db06db2da32251a00d5bc3d1265437b500d9b562cc943effc00d569f438e0baf1200d94c7b74375b88e00d501067bf14728f00d7b840904bf7d9600d329e21736948de00d5a8babff7afa6900cf97ca3006a055400cf581f16cba564900c5cf6120b5722d400d3eb9307b55b31e00d3f4d18bc17498000d3fae3ce49fbfbd00d1ee046c24fb29900d31054023e5e4ae00d31ec13fa2a24e900cb921d8d10bb60d00cf066a4e92b207400cf5e477f83c035300d778f39448d4db400d5b9d4a23594bd600d73ad702124ae9700d567f5df0c494c900d5e022fa3ee76c800d3ff06b671ca54800d53f6a1f9fd7dca00d327e8d89bb49dd00d3357710b71338900cf940d84afc48c800cbd53c8078debd000c5b861590a76ee8⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨478,81279,0xd1a0248a5c4fe1e00d1a79ff2a2ba1660000000000000000000cf8490f88387eb200cfa96ad6edebadc0000000000000000000c94ded46bc95a3700cb5f36f64f88ecf00d906cde8dbeb21c00d3b19408e030a6e00d798fe420fede4000d3495c2fd60e2a200d7200cb193bc15f00d1acccb7eaf78fa00d55f08284d0fe9500cfc1bac879b611100d331d6e17d5c5b200cbf4858f072aa5400cb47fa37120902e00c31c327a9c6b9180000000000000000000d19a587dda5b11800d1a1caf256b3cf50000000000000000000cf7d25a159206da00cfa1d6fe4e19f720000000000000000000c93338ba67f334600cb50b60485bbc8400d57a90ec7b209d700d3ac94b1d3e99af00d527db2ffdf37a900d3455d305911c6b00d3a200d2ec6437b00d1a6f19e3d7a5fb00d1ffe08611ffe9e00cfba0d3bc3b711c00cfbfff4ded1b5ee00cbe5504602b80c000c7d0a2b4349338a00c1db5cb74be5611⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨476,84843,0xcf3c276d62d2389000000000000000000000000000000000000cd1a2c41638a4e6000000000000000000000000000000000000c71e922f6cb605d00d5c016707eeecfc00d16ba9ed2b14ef100d54d52e915b219f00d10746af4f14d7700d3bc198b4129c4000cf40eb124c6d88900d1f81c1df24212500cd314907ec14eb800cf889f81ef9196c00c906f73ccb6f49200c791125ec188f5e00bf21a810602f18b000000000000000000000000000000000000cf342d4fbda6d17000000000000000000000000000000000000cd1043b7b4f5737000000000000000000000000000000000000c5fcc271807ad9b00d343af59b1dbd5700d1648a0d5a2b50600d1e3e1bc124704900d101a9eb27f05a800d1436fc18b0695d00cf38e37cb054ad600cf713b6d4406baa00cd2721a3c6ea7ad00cd21670ace0705300c7e9ecaa954f55d00c51de58154074d300bdd52606bc9ec43⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨446,87893,0xcfedbd1cc1cc99b00cf088de15fe353d00cf637574e07a2ee00cd6df1170c30b4f00cdc383400811b3800cb9f3514a9eec8500cbdf1ed3d41024d00c95bee0db2752c900c94a4196ae7adc100c39714ab0fabe1500c1431ee0c4ae6f700b97d20434ae51c1⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨305,90987,0xc7d5c9a5aaa426200c7e47af0b3cb08d00c7ee213ffe5dc7200c526d83f0721dca00c5580b4e278711300c57413cc521585176bd3fe931642e6eb00bf7d44806f260ce00bffb484565bf00c00cfc43dbe330eeb500cb64ce2689de4b800cf36450484d6dd300c9d7e20e68d11e000cd7117a2250aa3c00c7f4b441653344d00cb63194450e4aa400c585ddbe3eb3ef800c79ae14b60726a400c12433c25c0da5700bf567edc4c15d5e00b71582730be43c600c7d6f295500c12400c7e5a3e05932f4e00c7ef4a2fa3c5b3500c527e515c31468900c5591824e3799d400c57520a30e0811176bd45f6e4bd8d85400bf7f406b0760c7400bffd442ffdf9bb200cf24a67c2d9fa1200cb658bbd6aeceb200cd9413ff5be2fb100c9d8e08e30182e300cbe33828fe31a6500c7f5dd310a9b30d00c9d5d174d0b7ea700c586ea94faa67b700c71692ef3d7014b00c12531b7a82b02b00bdcb27a1c7005d400b7184bfe93546eb⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨369,93376,0xc5168aa645b254b00c51ec6a985ceddf0000000000000000000c16c167797a6af200c1a48b9b0b443670000000000000000000bb17c02d2fe697900bd058afc8321d8800cd199a8d56057ca00c7b7aa17a7bd52b00cb78aa50e579fde00c71b28b25e44d4600c9b530f9e533e7300c52482553fc053d00c7a2ddc3686207c00c1ca2ca3dc9d68f00c508ae705a93a5b00bd70919ee3eeef800bbed7d9600764fc00b37f152b9755c010000000000000000000c51d5372816e5ab00c52592e4af22be70000000000000000000c177f02499ca67600c1b07ad59a9d34f0000000000000000000bb292d7ec2a8e0900bd11ef74f80e5bf00cf40b048c3ddef900c7c0fbf7a0662d100cdacf1b46fd394000c7213a010dcb77900cbf1deee144bc3600c52b50e737e1f1800c9dd009aef76e3100c1d6298ba980ad000c72d6ae662a5f3d00bd7d25f6efbe52300bf18fdf61d1b5dc00b37c81febd7d0e5⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨818,94317,0xc151307c770bb67000000000000000000000000000000000000bde0e64f48fb6d3000000000000000000000000000000000000b7d4db277541a4900c950417f4dbfc1b00c50566a6b633d8000c7be1e13d35defd00c34e5634fd605b000c701ef8e96f664800c158d94e943bde500c3f19cf7fc768c000bf0dfa51e88c24200c1426dadf6e380f00b98e120a801776200b92814188d5127f00af87da0aec98655000000000000000000000000000000000000c1623a0d438c09d000000000000000000000000000000000000bf00c957680e9bc000000000000000000000000000000000000b90e888b47a09e000cb7eed16810247100c5106f996d9d81700c9fc093083cc11600c35d1a2919ba64f00c925bc56595a47100c169ff99746d48700c71b56e4a3dc70200bf1ea568f8ee4cf00c36f2df7040fc4700b9b7f82182ebd3300bb512c2295ae53900affdf9485c8b638⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨912,94586,0xc7c41c770b0453500c14949e5e9cd5cd00c72b09d1ac0785f00bfa5dca9bef4eb800c5582ff0193f36200bdb4b726ddb85d800c347a60d2157c0400bb514f68c616aa400bf9693428653f2e00b5cd110b733a75000b762c2f0ca2df4900ad0b0cde2ab7e87⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨527,100078,0xbb157c7994852f100bb1e4d452a53d6000bb241778000a99600b754c4cb904d93500b788d91c37c5e5e00b7a685ae73d351d76afd17ee6ef667bd00b1d7721d686dd6400b3364ab77f13c1700c37318c9e3d972c00bdf9cb74ea3dc1000c1cfc799d8e65ab00bd3096c4ac00b1500bff80cbdd458ab500bb280947dcba8d000bdc46c36c4edf9700b7b95a3172a910a00bb085868319727c00b363edbf470b4c600b30c33eb3f5987700a984c8d6fa7a375⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨315,100975,0xb756f4de946941200b760bc865918a530000000000000000000b3be94b528e673900b3fca42defe99ff0000000000000000000ad64089a7779bba00af44bb8451a9fe000bfcacace4a114fd00bb338f306bc067c00bf1cb5766cbe1ca00b97084ddfaa94e300bd358bfadb9c4a400b7678c0b35bd2b500bb1b8e72961343c00b512f73472c3eab00b765daeae7ca53f00afc54d84b2dead200af5959f3141f79300a5d772e4eedbfe1⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨370,101044,0xb3b4af0509de52f000000000000000000000000000000000000b131d65a39a7426000000000000000000000000000000000000ab2807bd7b6cb4200bd1c0a335b24c2800b779d3d3a1d98eb00bb60e37350a981100b5c5dacd100152d00b981aaa410593f400b3bdf8cedb4aaa600b7643aec8000e5b00b15379956a3b8af00b3c3170ff189e6400abef1fb6ad4a18300ab9d7ebd0267c8900a3023e946227c55⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨452,101300,0xb964f1165896d0300b3d618a557d163a00b7b9e0c484a6c9f00b319235825c0ed300b5df4e18b91cdbd00b1110e1fed2a20800b3b14f357d1aa7e00ad8b9652b81ca5200b102218cb4cd58000a7e0f4a207f325000a7cc1af051d4668009df6567a984bd3a⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨307,102518,0xad2f9c65a6ad8d800ad3945f52c45c9a00ad3f9e858649c0100a9656ceafe4678e00a99d5d2bc4db38c00a9bd3ca7e145f7176a1b679ccef7e45d00a3cfb7d01c23f6600a5324cf51bf9e6a00b5c13f9229b212d00b12331db3b7bbc400b511ef650070c0500af5636e1b3683e900b3223ac531d0fb400ad43f153791eecf00aff95a7ddb6357300a9d1765f4c150dc00ad1902a80682c0300a55fdc08015502200a50ab75af4fb7e7009b6b6cdebed11bd⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨282,103528,0xa9726552a26668900a97d1a5453dc81a0000000000000000000a5ce36e3d7a186d00a708179fac07cc000000000000000000009f678891340cbee00a1428299f344c7c00b312978dbe9b2a300ad5fea056c4246f00b14c2671dd1522f00ab9aa5f305805db00af5f083a777592700a9848f2f39c514400ad370d160f3b13a00a71e0c67bb814f600a97813db7512fda00a1c2355908489b200a1651c4b09cfa970097d03621665ca47⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨346,103696,0xa5d23f0786969fd000000000000000000000000000000000000a33b0fc1b00c9c30000000000000000000000000000000000009d2cf89b55bdece00af50216ab06f1bc00a9ab91f31967b2400ad96a93a165734000a7f3c7ed40fb4ea00abafdabfcbbe65900a5dc55c5f6aaf1a00a982a13dc3de35d00a35e801503f4ec700a5d94e1e6fe964f009defe9afeb350c9009dae28d94311efb00950346c36d9587e⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨421,103903,0xaba161daa5cfea000a7070b75f83a9b000a9f79f48c1cdd8300a532874917284b000a909eff779e8a7900a32196f9788903e00a5d3eee83c93fe1009f97f17f447846500a30fdd6cb4fc61c0099ebb635ab6cd5e0099e58cb180e718c009102457ff3ada0b⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨283,104972,0x9f41bcd547052a5009f4bfc2d7827926009f52b71d80e7a25009b744086b279934009badf01257efc32009bcece6ae83e2727693ca6c11adffa6a0095df1f51a9d972c00973baae7b3275bf00a90451def8b14ae00a3437313310ec3300a73614d466d576500a1733d5c79e943200a540e5eb9e6b4cb009f574cf0ed25e7100a31150df668f78c009be3a9dc1d525ea009f2b67bf13f368700976a3ed04305cc300971f08c8921585e008d79ba5d4f2e48f⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨259,105776,0x9b8a4a789d768ec009b95a3eda9fceca000000000000000000097e56583c048f08009914dc45d2f0acf0000000000000000000917cc22e2f1ef1b00935062cb79ec6a900a53d081412dde2f009f85ff5bf11310700a3777a7466466b9009dbdab12d8a9d5300a184db5edea81d4009b9d8b54be4d1cd009f5251a2dffffd600992b9877d05d7ed009b937f7623c7cd90093d36a198aa7e0e0093843b270eb343e0089e835852ef3b7c⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨323,105757,0x97f3738b8f4801a000000000000000000000000000000000000954d4412ca3886f0000000000000000000000000000000000008f40668277938a900a1846318ba4cd66009bdad4b5fc74978009fcceea39ab0897009b104e12e4260ba009de0a8c7d73d00b0097fe2bfda5ed414009ba74fa52b29cae00957223b33ba1de20097ffb9fdf82c92e0091048323d5195e8008fd7cfb27286862008713bd32baab237⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105838,0x9de3fc147f64072009925774da58b8af009d1ec7ca40ee47800974ffbd17e621d6009b29cb676ccf4950095386c7f776781000990214f3da485290091b2d2d05b76fae009528c4064385a97008d06dc7a97585bc008d0c69340ca82950083012c24240b86b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106511,0x916171f2059162000916c077693971d100917317a8bde8ed6008d9de090b84e9ab008dd92e991885a4d008dfab5509aec82f0085eff2c0a9ec9260089136fe7fabf7a900895f50f6972fe94009b2b1f4623d9b27009569d271e22fa4b00995f57a73d19ca60093999fa3b690941009767734d3b238be009177c51a67b10e300952f7cfc7100dea008f07e3914b2e8cf00914d26050de60ed00898f71376717202008923539b451e419007f7c76ebbfa69d1⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106758,0x8db5d4bafb0b506008dc1d5580cf566e00000000000000000008b11da3fed21002008b35d737e028758000000000000000000083a0da6115be0a700858869f8c51498c0097689c9fa0481600091b3c69988a0d2f0095a78600bce0f70008fee1d27a0350a60093b465dec891f92008dca1065b8270f300917aef51b05c5bb008b4d681000f9106008dc726b98f695c00087093d5292e48e900859278f9014c1d9007bf72bd16c11e2a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106167,0x8b0dd0effa7a5f000000000000000000000000000000000000087675ec033629b400000000000000000000000000000000000081240b06aca4ed10093aab74b0bb883f008f02029d9c814fc0091f7e300a5ae9ef008d268e39037f8a3009105df4153ae19e008b13788abdde779008dcbfad0c54527400878ebe6acf4bb6d008b14676602a08a100830fceaa120b39300815899a897c0bf40073dc90df2b4f317⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106036,0x8fecd76b24cf0ec008b29cb71062c4f0008f22aa8523ba785008953286db8f9ff7008d2ba194deb2ccd008737f8f4bf988100089ff72a6b69385f0083a40652ad8812a008715b64628eedbf007d6b02d92136de70079600bbb5a6e06e006d3890d126f6c99⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107338,0x8329865595d8a6b008337f2ef521fbfa0083401db27ea7c2d007f17a72fc055ad0007f5f3507745edd3007f826f3f19101000073d6cb1b4f84f19007915092fd918cea00797a3a9a7625ee9008d16b882bcd102a00874f17f990e0271008b42befa2bfc31d008574bfdfd58301e0089403d94d9e43aa008345ae4ce25e02c0085fb74010682a1c007f98b08591455570081cd6c70d938ff00079b60db82e19e6a00712ef696606b95700000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109341,0x7f3196b72eea53c007f3ed43f36f80e400000000000000000007b20ba3c0b125af007b6829e46e8d62800000000000000000006f629f1d154850500751dabb657e122600892a01ce54b1b9e008363801538ffbff00875236696806cad008182c8109df4f0b008547b75908e7241007f479f3b3b92dbc00830084c139ea21f007b943c042180938007df3dc94f38afa80075c429fb3f073f70000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110649,0x7b3b5eef7105524000000000000000000000000000000000000774235bf73b5b170000000000000000000000000000000000006b6dacb5e8adad90085322fc1546b49d007f6b6a689b9031100835771e99045eca007d86a32c70d8114008148d61c49a009f007b461105035e563007dfec4b03363c4d00778535736db05760079f36f15a4f72ca007155834879effdf0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111677,0x8132a701aa89bc0007b6a885936f553c007f5421e627432e40079808f46855409f007d3f65c2893a8e00077379cf85a54f950079db371aa62d60e00734a50b9de040d5007597a127ec9f3000067b527d8ad0b21d0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 36031368550705313914568446088038323314533811434251638429726941

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N60
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
