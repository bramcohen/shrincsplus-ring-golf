import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N66

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,66,31⟩
def factors := Factors.ofNum 4265 5142 4425

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d342fc2fd453a9c00d342fc2fd453a9c00d342fc2fd453a9c00d542fc2fd453a9c00d542fc2fd453a9c00d542fc2fd453a9c00d742fc2fd453a9c00d742fc2fd453a9c00d742fc2fd453a9c00cf93bb3bc96894300cf42fc2fd453a9c00d193bb3bc96894300d142fc2fd453a9c00d393bb3bc96894300d342fc2fd453a9c00d593bb3bc96894300d542fc2fd453a9c00d793bb3bc96894300d742fc2fd453a9c00d993bb3bc96894300d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨48,65538,0xd5d37f0c068285d00d5d43d6f7aee9f60000000000000000000d72e937036d328100d731277c3bc9e130000000000000000000d750d334314f7e400d764a309ae15c1400d910473d76a78d000d5089733813f4c300d96b6eed0b2d58500d56150e224f950b00d9e49db56a3722c00d5d4bf255824c2900db424b5a339ed8f00d732ca53d167b5500dba4f607430981100d770c30ada2f51700dbc2f07d3e799da00d30660f487c24810000000000000000000d720b61e945680100d7212d9fa17a1a60000000000000000000d77570771f55f7f00d778ad11b6113290000000000000000000d79e2a79d16d68600d7b7098272f0ccd00d574eac8794507b00d54702071e85e5500d5f1b889f48617700d5b48fb4e898dbd00d74bb2c870e8f7700d7217f0a78c405900d7b89ab33d9f39400d77abadf198434c00d91dda3ece4bc8e00d7c6422febad64300d91ec203b42664a00d31a6837e85633a⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨60,65538,0xd736dff75716104000000000000000000000000000000000000d7177d508a4a2f1000000000000000000000000000000000000d51820e969cf61700db33e1ed4bff23500d71b0e36543103500db4eec7d64f414100d731f68ec61eb8800db5e80e982a30ff00d737d51c5c9a9c100db54d8fcc6b033b00d71bccf066ad5e900db0e99a37b6c62b00d5430d6d9df090200d73d211913eca2200cf7f5a0f74523a5000000000000000000000000000000000000d77fed6f1040e5a000000000000000000000000000000000000d758b8dc26bf94c000000000000000000000000000000000000d555e6f6cdb9edf00d7aabd96362a44900d75dd82609e452600d7d0d6386742f7c00d77a12c449ff63b00d7e732756c2c7dd00d781212e6a0e2aa00d7dadef10121ca000d75e2251760a98700d778489f0a0914000d58bc9a144ab16000d3a3dc138654dfa00cfc94bb5d151ad5⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨169,68838,0xd7c6a8bece6616300d762697b2c5a5f800d7a7a55b0c6e3de00d74482df33d6ecd00d7709b3bc2d79e200d70bc2c7f07ffc200d71fa4c773a40d700d574d5852e422d700d55a947a6482feb00d336153092d279900d116e5c3ea4a06f00cb90ef04703241e⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨346,75796,0xd50582107253c2e00d50a3edd4afa2d500d50d5b659aeac6700d30e69f90d3090c00d328c644889dcce00d337cb5aa31402b00cbf9eedc1351c1700cf2f56a062c3fe200cf8f53a2ca59cb000db0fd5d2278ab1300d5cc44bc652736100d9c7315bc7020b600d579b4e5b907d6400d95d58b6759294700d50f7a11b2a2cb400d7d5b90ea03305300d341534ed6c1bd200d5d2bdbe42b601a00cfca1285ac476ac00cfb4ecfb18363f300c7245e97c0fc51900d503b5133b458a200d50871e013ebf4900d50b8e6863dc8d900d30c06d8538a80a00d3266323cef7bcc00d3356839e96df2800cbe73d1cdaaa31000cf2aaa30949a1a000cf8aa732fc2fe6e00d77ee9eabdf653700d5c97103f0637c700d741cc9fa8f55ee00d5775a850d350cc00d5ef618a64f47ba00d50dad147b9492800d54e866ce82160f00d33ef02e1d1bad000d34d816fc05976b00cfc56615de1d86b00cd23ac1a96e64b500c7143c7d5597839⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨503,80754,0xd1c577a82f8033700d1cd52730ef6b600000000000000000000cfb252f532634f800cfd99675011d67a0000000000000000000c99a6e04b8d857f00cb9a606944ced7900d9172a0b52748b100d3cdb6947885db400d7b5cc73b08c60700d361bdbb0bdfbc700d737acffa45840200d1d2c0b339a3fb700d581a29bd1751ba00cff37817ed3c52700d358537473d11bf00cd1fee142a3929700cb9c3ccf818ccec00c36d9170a7584f50000000000000000000d1be576bd8aef7000d1c6278dac258f50000000000000000000cfa9039e25a659400cfd0161f62a27a50000000000000000000c977845f931fc8e00cb877b10d868fb300d58af56f73a6db500d3c7b1e528efe7e00d536ffe52beb10700d35ce412f3f9d8800d3bc19905d4473900d1cb8e8a8ecbcb500d31403b5264589000cfe9d8ab3e2f9c400cfeedcab7ffd5b800cd160aa2f46154900c91e6f8f7c6030300c32c66e04d48d5f⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨483,84297,0xcf61aad2a201b50000000000000000000000000000000000000cd42d357449f9b9000000000000000000000000000000000000c76550d3b41e93500d5e93afeae99d4600d18e15bf04ef2f300d56eb247788e3c500d1229d639675aca00d3ed9efffb2c70100cf66ccaeaae030600d31c1fc4ff7ccc000cd5bf7cb62fd9ee00cfc507ff226e87b00c939bd68e18863100c9017d2e472378100bf7fd06569e9b5a000000000000000000000000000000000000cf578cb78ee6a00000000000000000000000000000000000000cd36001e980e0ae000000000000000000000000000000000000c73a1c1a9a3bb1500d35b18d9b9dd19300d185405514c74a100d305619b907457000d11b97d4d3034d200d16102d1241cdd200cf5c9e16c04ffe900cf989ec60bea2b600cd4ed65c754c45d00cd47abc24e1757200c921adf19914e5800c568292e8334e6100bf31031bf3a8b7e⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨423,87371,0xd10faab3c43497c00cf27df56f48461000cf89fa56f661f2b00cd9c6111114608000cdf98b2c78fc7b300cbd9900c086a99b00cd1034fb2e3adb200c995147d935ce9300c981deca7cdf29100c3fccb2313991be00c1a58aebf7a53bd00bb064e2ed526ecc⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨288,90444,0xc9136a19188ccd900c91bcb0f65dc13e00c9214bcf569fa5c00c564cf67aa1829200c59e174c7a6b4df00c5beba95db3709f82bda955c2d42294300bfe784e870d323600c1428288edf0e9800d102569bd84f56800cb98a5afc4052e200cf64fee6c6d6eac00cb1068a4307bda200cdad2cf6f27ee9f00c9250b94ea19a7900cba3d64c9aad10400c5d3708cf87ad4900c7f8460d98dfa8900c172b4ac1381ef900bfd2813298f28ee00b78a35c1e40e34700c91418c6190d4a000c91c79bc665c90700c921fa7c572022400c56611779552fce00c59f595c65a621c00c5bffca5c671ddc82bdb0eaa342e502f00bfea07e8085afd500c143c408b9b4d6700cf4af17b97e5ead00cb998138201748500cdcc21b00b4e75f00cb10fce5e498e1500cd15fe3e63b504300c925ba41ea9a24100cb12b173d38442700c5d4b29ce3b5a8600c7516bfe216ea8300c173f62bdf45dc900bf351363832bc4b00b78e09dde2f95e7⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨378,92756,0xc54ffcd565b7ff000c5598d8f97f511d0000000000000000000c1c6d60ba3032a600c304d3812de3d0c0000000000000000000bb758c31cbea9c900bd56f3584c2a41100cd49cb30aed21ae00c9022b1455a6d6d00cbbca9df54b204800c74f9aa67047a8800cb052f3210bae6700c56035c8ef8077300c7fdb558001cdb900c31b134ef1596a900c54d0f8069cc20e00bdddc0ea6e33f1200bd52efacf099de600b5130c2d56ef6750000000000000000000c558a866c2ce4c400c5623d2b08d98750000000000000000000c1d6396e899fe7000c30c921b9302f3e0000000000000000000bb8b6762024c6a000bd6795ef5b884e800cf73e75276248ec00c90807a013fbf0800cdf570d008d27fa00c75748571daf26200cd2688a8c53dc3a00c568e824e2f326f00cb1f6537d65045500c322da1a897fb5d00c777966b1f4e61600bdeea01c7e7113200bf7e36a7559284100b50e64058325d0d⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨804,93615,0xc1a26b2fb9a764b000000000000000000000000000000000000bf3416002d720fb000000000000000000000000000000000000b941455ad9e07e300c9948a6e5e8689500c53b78c601ac4a200c90ebdb7694c36900c3979639d420caf00c73d26828d1e8ed00c1ab830c38d27d700c537a01fea0f23200bf57a4095121f3200c1a04355cd306fc00bb0a585325a404700b9a821194384e8700b121c626d41802a000000000000000000000000000000000000c1b8ee5a2056724000000000000000000000000000000000000bf4a2383596853c000000000000000000000000000000000000b973478189b4fd000cbc831db563857000c549bcf0e3dd3a200cb314f90c48e21e00c3aad55c1c3c01a00c965a55d588365d00c1c22ac9760e84a00c75f6a61fd41f1f00bf6e1f05b36e4e800c3d569eed1d38f200bb27994a399392200bbde48d32d53f1000b17a63b86a665ed⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨892,93842,0xc9151107f68022100c19aca1094d7e6a00c771e9b969e1d0400c109f6738c292c500c5af70a4c46f88200bf183919caeaa6d00c3a27f28f3d21d500bbbdc4c34e33f2600c10be8c5058fdbc00b743b45add6648a00b9037a7f6fc0bbf00ad9e7f9f94c3aa3⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨534,99021,0xbb6d6947dcd66f800bb789b2124f866e00bb7ff556434285200b7d1790c1d360f700b90ae8785d9e7cd00b91e60ee462d53482b154d744d67a22700b3541711ba4c75800b3bc6df88bfc9ec00c3d465c0f009e4900bf410fe55ff7ddc00c328443d47cc4a500bd87f4fd585706a00c1476f56a5edb7e00bb84f7ac1d5d5e200bf2cccbe3fd61a600b92abbe405684b400bb6db52a7b48c5f00b3fc4943d68538800b391a7cc8b8c66100ab344f10e7849ad⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨325,99946,0xb7d289f38604f1500b7df4277d9e1af60000000000000000000b53ae291dc1e5e100b56456b4e8108ca0000000000000000000af0cee01b9d0f9300afe0df473af5a5000c12bae7ca10ba3800bb93ff87e42e4d300bf784fe351e144900b9ea6a8654481da00bd9fc0d4cc0182900b7e81d1b534a15500bb8522f19d0222800b57fe56355b09aa00b7fc050e7a0451c00b14b5a5dfdd416100b10bbe5853260b300a77ec34524fd8cd⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨378,100063,0xb53224975c0c292000000000000000000000000000000000000b1ba9c2ad5329ae000000000000000000000000000000000000abcb4945d54fe9800bd7fcc45bdb4b9100b9008c431f22f1800bbe223e66cceab300b737fbd9a18a85f00bb0b72ed337dda500b538583d3046b9700b7f7ef3b5b4bd6d00b1e8640fb2cc2bc00b548e373dbb2caa00ad768e49ab10f7e00ad4f49b71993d9500a3b25b72eac8153⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨458,100378,0xb9f237014bb62e200b5499466409742f00b9379b493b8aff700b38ec8fa980782a00b756d76266b207500b18a53bca023a2e00b53c04469248ce100af25ecd96d24e4900b184d40b6cf67e300a97ce21e861bde600a98258786f14d60009fba91e8cca950b⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨323,101616,0xadc55f81de6a65300add353a656a75e300addc7dbb12ca4f500ab142d3dbfe5dd200ab3dbd549c4a42300ab556be881f2ee082a36dc7100a2030e00a57a340ec53809400a5f01bc471af82c00b74387ed7207c4f00b1a539e9af1973300b58e9b541db1a7600aff4bf53024908200b3ac775e7c74f8d00ade2bc199b3e58a00b17cd2b71e36f0a00ab647300ae6ea0500adb7e45e24c9c3c00a71c223974e916c00a5c7e423fd545f1009d46d0f5e38aee6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨295,102627,0xab1d560ac25346800ab253d6361ce5f10000000000000000000a770c8e89b02f5500a7a2a6ccda716b70000000000000000000a1318dbff53a02100a30e3658dc3ec3500b3984c15eb728e100af06a7f12d6d67400b1f2eade9475e5d00ad36042ef1d02eb00b10b75f9a61ad0500ab2abdcadacc62200ade39b08da90c8e00a7c3d1857b3bee400ab2e380cdfcd29300a3745fdbf2610f800a339c3fadf74c4f0099ab226bdd4d9aa⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨357,102805,0xa77223388a8abfc000000000000000000000000000000000000a5021a22738cf510000000000000000000000000000000000009f07841ef35a3c600b10210c21f3872b00ab496dee4d427c900af3b588ebfa70a400a985678f36e8c4500ad5399a13fd8bc300a779c5cff0c063400ab35df77ccc7e5f00a51d623525eac8000a786f6c3a7d7165009fa8d0c91a43249009f8b7baa8872e850095ed4661b86b184⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨429,103041,0xad4adfe9bb3449500a7a25c2e9ef62cd00ab931ac4dba8f6400a5ecd330e500ab400a9af8bd3820c12a00a3d9c6957aa9e5f00a782f613d71588d00a1575e59f937af100a3d04a8372cf7ea009bb8168c2b870ff009bcdee84b90ce180093014fdc457f836⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨297,104115,0xa110519bf4c120000a118b389474105c00a11e34eb746542c009d45d41fb40e1cd009d76621006c69ed009d920c78dd9886d8295b23bfc572e54b0097ba30ce7ea7b4f0099213625e2fcf5800a9aa0dc29c72ad900a50974c4f3c44de00a900337c3aa956d00a3340621fa7504d00a70cdcefb9968e900a121f51f8f9a54200a3d3550e3814bff009da39ab71ae06e100a1099591505a5c300994ae6315fe1381009916cef72ebcf85008f816f5c88e889b⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨274,104919,0x9d5871afb529d51009d61f0749eda80a000000000000000000099b6cfb9dd973060099f1529e8996dd60000000000000000000936e94ec8906c4b00953f4b0bebae42000a70bf2b416a308f00a14a74f7c90fbcc00a54064ceeac5956009f7dbfa07ebf44e00a3506d4139d1869009d688c7600448aa00a12a72cbb579ccf009b0c1d9d1c5cc4d009d6fabe4d5e09000095b5d35495e27f3009582e588dc39fe6008bfd12232a094e8⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨334,104915,0x99c1ceaa9c8790800000000000000000000000000000000000097358558f79535d000000000000000000000000000000000000913dff96b41afc800a3532d003d09ba3009d9f8adc70b818200a1964ef6f31219d009be1ad0be5b47f6009fad670de11e5bb0099cb01803eac2fe009d813243fb63964009755afd4548638f0099dfb1fc3ac92c90091f9ffa2217c8520091ebee046652ca3008929b379e869026⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105028,0x9fb49f5d6a3692e009b0933722fe6f46009f050eb88d02086009932bd405a7fc73009d12a2c7663e23600972215d7ef114830099e4ee58fa6fb8f00939f3ec30b69eca00971fd47f6dfd07c008f0add6387ffcd8008f2233e99147607008522f6bbf1927b9⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105700,0x9353a84e90f178700935d7c17af122e80093640b005908e2c008f9ae41e2d679a3008fd38690cacdefe008ff38ad6737198200890c4a42f1491af008b1fe6dc515e0c7008b6cefc6416b251009d16923dfacfd710097518a5a640ffd0009b4a319b6ad1ee90095822299532777f0099566246aab622600936862d3cf17b12009726d6a839f024a009103d4e5ea7caa000934f91b93dd9621008b9dcbac6331200008b47b4aa524b36c0081b5f0b735316ef⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105937,0x8fb24eaebd25994008fbdb55804eac2100000000000000000008d18bcef2eec2c4008d3bb3d80a86a53000000000000000000085d009121c05da50087a52b27822b08800995aba657b269ca0093a3bb05b5cadb700979af5ee25ad3030091e0ea5153da3800095ad2556cf96aa1008fc58547147b76c00937bc0aa584b9ce008d52950ee57fb25008fd6a7cfb11440f0089196ac373b07c80087ceedcf8b96e81007f282683fccbfcf⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105355,0x8d12e3601539ca30000000000000000000000000000000000008978c789fd19c4b000000000000000000000000000000000000834b98197b37fe00095a66151a50feb0008fffa529a6c748a0093f73c24455b840008f270655a1987fa009308e01776ca3bb008d18655a14a243e008fd96cf99c723d000899fbc8d57a0eb8008d24689a1287c3b008528b8268a9e61c00839a6c2846b84d700773d9078c7fc503⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105277,0x91f3e897d252a7c008d2e8488fd5b65c0091294b25808e477008b5bc9b07272827008f361318c16065d008944b701458b620008d0cfeefe4a53d80085bffe1dd21dc2e00892c308b8275faa007fa01a4f2e2ea3c007bd4145505d612c006fc2720d2a1b463⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106631,0x853cd9c33beff9800854bdd2f90ca64c0085545d582f2a9b7008132b12017a5af700817f02b007c3c630081a4956555862f70077111e5be3d5367007b3e607e730f6d4007bb25eab04d3725008f2123d3975bc0500895c101b20d8843008d515fa791a281a0087869239ab8da7e008b527eabce2e52400855a282284c7d5b008910a3c6135f3b70081bc5208452767c0085006a08b2de970007bf6f1ac60c3a9e0073b56e5d85bf83700000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108675,0x814bbde3ca48dd3008159b5cc126364600000000000000000007d432c77d7ccdb4007d90120786bcbe20000000000000000000719b72f1c2f081c0077484ce34acc954008b3b8c5547aed8b008578d6a5a70ebcd008968abbf94dc04f00839d5eb770167a50087612b9cecec4ed008162fd61caf7e49008518b8dfbc9c855007dbf853a2c7e8060081190af8f5536ce007903a3ba37142670000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110018,0x7d5c0402012b2c1000000000000000000000000000000000000796c86f99c37ad70000000000000000000000000000000000006da845faabe920400874a7452146df9300818897eb91ea97f00857520d5825dffb007fa93c97d2d620a008368ba17ef60bb4007d6777375a1d27e00811be46638ba7b00079b54d1dee83d12007d1af6b1f7fccf900738879bbe6184530000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111114,0x8350bea03065f51007d8e610afcf5a1f008177a7fcc02a39f007ba95dd4aa6d8ec007f639fac478fdb700795c5aba11ce5a3007d0b53b6c55ca120075778942c0b9c160077d013ab75639a10069fb3584c3fca7e0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 99391699424490301793038187322010027076846437702960528430972279

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N66
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
