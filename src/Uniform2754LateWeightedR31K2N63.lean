import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N63

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,63,31⟩
def factors := Factors.ofNum 4272 5185 4438

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d345afa23d4f15e00d345afa23d4f15e00d345afa23d4f15e00d545afa23d4f15e00d545afa23d4f15e00d545afa23d4f15e00d745afa23d4f15e00d745afa23d4f15e00d745afa23d4f15e00cf971b8acca2db600cf45afa23d4f15e00d1971b8acca2db600d145afa23d4f15e00d3971b8acca2db600d345afa23d4f15e00d5971b8acca2db600d545afa23d4f15e00d7971b8acca2db600d745afa23d4f15e00d9971b8acca2db600d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨51,65538,0xd5d1ae716ae319c00d5d26cd4df4f3360000000000000000000d72d4bef2e024be00d72fdffb32f90500000000000000000000d74ed639238e5df00d762a60ea054a0f00d90f4017c2092db00d507984954910cb00d96a0e4ffb77cdc00d55ffaf52eb179d00d9e2bee6886513500d5d2ee8abc8556800db40fa6815d11e600d73182d2c896d9200dba2ec87f1f245b00d76ec60fcc6e31100dbbf1367b0e54ca00d1ee5d997d14a5e0000000000000000000d722344363dfd6e00d722acc446a7e260000000000000000000d7773edbfeb156600d77a826475b9e810000000000000000000d79f842b4928b5a00d7b89872786b6ee00d5769da9ad23d9400d548bccc7ba385000d5f3fb1cf7b960100d5b6dcaa63c9e5900d74d2e4755e887000d722fedd6a530e600d7ba78a449e29c900d77c94977c8f02600d91ed61e4e1f15c00d7c7f1b5f44e8ae00d91e7cf81566b1e00d30baf906d007ea⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨65,65538,0xd7339d9e9624706000000000000000000000000000000000000d713b507568c8a1000000000000000000000000000000000000d50fab438a6dbd100db3142aad90304400d7189e466e0336d00db4be4bba6bd75f00d72f24b376ea41e00db5afad557de76d00d73491d9601d65d00db50b22a439547700d718007ce196b4d00db099d983e36ad000d53a67ce797778400d7278e07802ed2800cf5c856f88a6272000000000000000000000000000000000000d77f5ac4e0de2f2000000000000000000000000000000000000d75727c07e5c97a000000000000000000000000000000000000d54ea1d48a55c7f00d7aaa75a9cbcf5700d75dfb6bd80eda500d7d0800ca649b3a00d779fd6c57b8a8200d7e65c808d010c400d7808fee8c29e5600d7d90f9f3bcc1c400d75c9785f9ae26700d7748378cd3dbd700d584bb20298d09700d38a7276cea256500cfa3764c3ec010f⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨177,68927,0xd7c393d35cda63e00d75ff3ec53e0af200d7a4074ce62a9bb00d74197b8129caa900d76c60e1a02dc0200d708593c43d800900d71ad018bab47e300d56d373d80a7e3000d5508c49e11f63100d328951361f84d700cffc27bcd75815d00cb615d414a09bff⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨341,75989,0xd3fc57c3713f6a900d502d939eaa396e00d505eb9b9d1984c00d3035be920f015b00d31d2e508d42e6800d32be4d529c3b5c00cbcb8601c7bb42100cf1c0939a832fd100cf77d85ebb504f000db0b2bd63550c0c00d5c3f31ce83872100d9bdf7a3eb5659b00d5718d5f3a156eb00d954a117e5ba51900d508035d49876c900d7c682c2b30e91500d3353aee107013600d5bd0a4f365298800cfb0087d834a2ea00cf843265333a53900c70487c2fc3978f00d3f9099004f174400d5013220347c9ba00d5044481e6f289900d3012f65627ba8f00d31b01cccece79a00d329b8516b4f48e00cbbac7b140eefdb00cf17d9a5867febf00cf73a8ca999d3de00d77b8ef26b6696400d5c15614993d8a700d73dfe4ac1e45bc00d56f620764a3cc200d5e739782011ee900d5065c43936071700d54690ecc6d830700d3330e6a51fba6900d340f893a8bdeda00cfabd8e961971d800cd05c2979dc16c600c5edb80738e6fea⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨491,81016,0xd1b22d8f5e038a100d1b9d706046428f0000000000000000000cf9aa1f167af7d700cfc0a6923c1e9320000000000000000000c9726a68339bf7a00cb7b8f453c58dc300d90eb67cd5a511400d3bf2e1f0813d2600d7a6eb4927ef5fa00d355259b625cc5b00d72b77d1986955700d1bf2368658a04a00d56fbccd400f4d000cfd9b8cf5e6d7bb00d3445e8e788525800cd0c5835227755900cb6ffef85feafc200c3428ce2ca906220000000000000000000d1abbda6dd096e700d1b35d54c44abaf0000000000000000000cf924ef547b5e6400cfb826f86710f120000000000000000000c953d371a4458e700cb6af9b975f554000d5824b032a6008d00d3b9aff619d07b200d52f0861b81548500d350bcd2ea17b1600d3ae6e1127ada1000d1b8a30caddf17b00d3098822101d96200cfd11ce5bb0f99a00cfd66d435eb60d100cd03a86ef7d36f500c9020c475dd18a400c30b5dc744e8d35⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨480,84569,0xcf4e3811475dd8a000000000000000000000000000000000000cd2db22842738eb000000000000000000000000000000000000c7402d8d0ed597b00d5d3f32cc74e8af00d17c470bfbe21c100d55d6c596b3643f00d11475e1d529dab00d3d3f67c7abca8200cf53293acc904b800d30b7afc5d79ba600cd45c9dee523ea200cfa593bdf439ffd00c91f2fdbd96f24f00c7c6c7d949885a800bf4da9381e93746000000000000000000000000000000000000cf45389b63ca839000000000000000000000000000000000000cd22679796b898a000000000000000000000000000000000000c71ad0d8fbad54a00d34eda8688cbe2000d17454ff280f48e00d1f6738ccb28d0500d10e2c52d28607e00d151930f60f9e0400cf4a1ad8348b04b00cf84110aa7fe45000cd3a39159cdfbfb00cd33ae16b54c83000c90a5640de2ee5800c540f696b6b798000bf0bb0304668f5b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨434,87631,0xd102b84eeb26be100cf17a141389007600cf75dd8ceb2d0d100cd8446056910c2d00cddd525e837e54100cbbb399f87b0b4f00cbfe46c83357c1c00c9774a4f11c4a4000c964b77c43d98d100c3c7572f7c0f30d00c17136869b1b3a800b9bfcf04a0294a6⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨296,90713,0xc7fc837733e067100c90619488b21ffb00c90b3fc9000cc9500c544507bdb9d49300c57961fcf6f983700c5979ed2bad3d597cbd71436ec6ac34600bfaf5fffbfe5a4d00c11e2a192e0893000cfe32759e8bd3c000cb7daac328cf8ba00cf4ca9677b4de6300c9fad12126ce3d200cd8dd6b1511733f00c90ec21253d7e7a00cb81fdfb2d706a800c5aacee12671dce00c7c73506191c4e600c1494c0354aa6b500bf903f21b1a196a00b74b446714e9e8a00c7fdc5538d10e0900c906ba36b7ba3c700c90be0b72ca506100c545768f8cb709a00c57a8810a81343e00c598c4e66bed95f7cbd780a1de8af36f00bfb19b90171b4e400c11f47e159a367a00cf36fa63926c63d00cb7e76a2fc630d400cdaee2e3c84606f00c9fbe3a4ce44e8e00cd02fd685bc9dc900c90f6300807024600c9fbc093874577d00c5abf4f4d78b9d500c73282635acd3a300c14a69cb80453ff00bf0aa7602dc00ea00b74e89a4254c968⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨374,93063,0xc531d978f5c0f9e00c53ab8869b9d9530000000000000000000c196fefda78797b00c1d465a7e7522600000000000000000000bb439265833877c00bd2bad370ef341700cd309f12698f99f00c7dc45178cb466c00cb9919d1f1c86b500c73428e5a294fb600c9ddbda6f4761db00c540e56680ec85f00c7cdfbe860cd32900c1fd4e0be76c01000c528f6e999cf79200bda3da67b3fb08d00bd2187ba368266900b3cbaa416c0cd020000000000000000000c539855e9f2d0e400c5426824f9730490000000000000000000c1a481685bebfc400c1e1ffa6234ea8d0000000000000000000bb56274592acceb00bd3a0c6e22aa61300cf591db7d427f8f00c7e6b981dcf0e6a00cdcf7c08a27497c00c73afca0ee0384d00cd0e9fe28712b8c00c548978df10630600cb05b2e68e75bce00c3057b8008d577400c75070fc5789d5b00bdb26f7e20c8a3500bf4804cd2f916c400b3c6353e95aa6cb⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨811,93961,0xc17796cd58d6e70000000000000000000000000000000000000bf1040b5eadd205000000000000000000000000000000000000b912b5e80aaf60700c970b4fc9eaae8e00c51f155ba93cc0f00c7eb5e2b3e65ac300c371117fc33588400c71df862a05311200c17fee87774091900c516739614875a300bf30a593a1a65cd00c16e76428da17ae00b9ccc99ad2e539d00b962d7e327c329300afdd50515831d97000000000000000000000000000000000000c18b2eebcda6c0f000000000000000000000000000000000000bf233f3ca92648c000000000000000000000000000000000000b93ccadebf6e17f00cba1b88bd3a291300c52ba28acf583e700cb165803f70490300c381eecc4d0af1200c943fc4f7cb31c000c193a71140d3e2b00c73b77a39ff1f8500bf4404896fec11000c39f2d6b16855a200b9fe5a8fed80a1800bb9203a6122452d00b13724679caf0aa⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨903,94208,0xc7f450fa62cabcd00c16fbd0c4fd484000c74c79758fdd00f00bfd9aed152c1f5900c581419bc3b433e00bdeec70b36378ea00c37243c1e22879a00bb83eb0eccabd7700bfd2d347c66adc600b71133c9a638d0500b7ada2aec5a453a00ad4cf3f5d69f38a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨531,99537,0xbb3e691dcd53fbb00bb4857a5590e17000bb4edd81abc82ab00b78e474d6edc62200b7c9f2a75588f1000b7ebf257213c7807cb119eb80df71a8300b31b3101b05f1bf00b37365a6e223c8700c3a0bf7d4a5512a00bf1cd7cdef365d200c306084d478eaa300bd59702e17e319b00c11f38df2c8ad7f00bb534f2be09887500bf04d88afb6d86f00b900c2b1a47885e00bb36eb5ba11467200b3a96131da3275100b3488ce2891e1e400a9ea5519a803b6b⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨320,100454,0xb78ffd5281517c900b79b2440eba87960000000000000000000b5092dd96eccb0f00b52d0bd0e782d800000000000000000000adb472c54381ee900af8b4e88053b75a00c10625dceafcefc00bb606f1fc276bd800bf4747c5d7c777500b9a911cd462ac7400bd66b772a052f4900b7a2e7e13d89f0300bb4c2bc0371a0c700b544e645d689f3d00b7aa66d3e760cb900b1121b0a83d703000afaebd6a355de3800a72cee85fc713e7⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨375,100551,0xb5028a325aadd13000000000000000000000000000000000000b16ff99cb73a10e000000000000000000000000000000000000ab70615031a4d9500bd4a256010dacff00b7b841895740aba00bb9c751afb8a78800b70a0f5769dd63500b9c62e9379ad2ac00b507e7e03faf75f00b7a7b466e2e96ec00b197375e76ff75000b51066cfe3e1ff600ad30a8628f34f3100ad07b7d6eaabd3800a34f616c854fdcf⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨456,100838,0xb9a5b7d5969cf2700b51653b061a92ee00b90665c1ddd810900b34ed66e604880600b71eaa09c7b7d1300b148293b147b69f00b505b3d04254c6000ade25a618dbdd3200b13ce6908f2623500a92e8aa4f2cb85000a92a867a854acf9009f4db43a8fc2e6e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨316,102067,0xad730dbbd0f574600ad7eaa7d39b13bd00ad864ae8f269cd400a9bc508c59bd2ae00ab0042dcb5ffb7300ab13b16e9e3e83a7ca31b50c2c2ee95f00a5281bfbac4813400a585c360e49cbb600b70da011ff75ef300b15e42fb36184eb00b54a7f5bf46b12400af9e00368c237a600b360b22c0d55e9800ad8b7d14c694c6900b1363d62140c2cd00ab20061da5e046000ad5f8dfaf35c60200a5bf14851f0e61500a55cf14c0f87a98009be7bcabe1ff5f4⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨289,103081,0xa9cbc454277aa8d00a9d8c7083ffd33e0000000000000000000a723ec9ad217e9d00a74c7c0a640e5a100000000000000000009fd501100ecb39700a1a187407362b2700b34eebdd266434900adae05218233fbf00b19729e39e06b7a00abf8a34c2d4e15a00afb16390b5b6d1100a9e1d601085ccd600ad83dd4e3bbcecf00a76778f5d4f972400a9dcc072d72916200a32181ee3ea27a200a1d9cecf18fdab900993b2a63d734875⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨352,103257,0xa725bda6c1deee8000000000000000000000000000000000000a3934725beddeea0000000000000000000000000000000000009d8e89bf994986700afa09f2a113db1700ab096936141590000adfa8617ec0c03700a937f46685fd3e900ad0ed1d9b67985000a72bf260b4862e800a9e98485952764f00a3bf3fd0771268e00a7302f6517188d7009f449fc0d190fb8009f23fa7f4ef296c00956613b0f5e298a⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨425,103479,0xad06d6d146fd8a800a74bc41da861bd800ab3ea7ee908b18200a584aed7002a42b00a952cf5a5f0978000a372681e2e5bcc100a72cec79fc9409f00a108aaef4e6bba400a3635bb7419a70a009b492d10fbe54ef009b4f5bfd0c0691600916d576d8cc8845⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨289,104549,0x9fa2a87d4ce143f009fafc3f0f1307ec009fb85fb4b5db760009becb0739dcf579009d1bc531d4cbda8009d31184ccbf71c37c953c5bd1e542b1f009745c093f6780590097aba6aa08275eb00a94d1f010c82bea00a39e729d71afb9300a78eb17985cd95e00a1de4528c6d1e8e00a59f7bbdb06db53009fbe3d1db50bf2d00a3657c1a9d113e2009d3ea073d59044e009f8f01addde40ff0097ea0390e8a4f8e00979155e2b0f02e5008f0ead72dccae79⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨267,105350,0x9d04a8c82819821009d0c000a28dc8e70000000000000000000994687ad0ab7dcb0099733eca99d268200000000000000000009308b57211839f10093cffbbf2313f2f00a59c4eb4223b934009ffbcb33ae617cf00a3eaa677800f89d009f23b7a3c16c0a000a1ffab22194aaf3009d111c768363e58009fc18f3a5584c3c009990fdd96c6b9a1009d108aed225d9b90095402e28a456520009512b9ffb5e017b008b617adcb28bee5⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨329,105336,0x994f4f5399d3baf00000000000000000000000000000000000095c68e474e6c90c0000000000000000000000000000000000008fc44859e51662900a300c21839fe467009d3a33bee0addfa00a1322528826fd97009b6a4b0d34bf8dc009f4167c6f97a7960099565526f9e005f009d1db538817abce0095f7454d88b05f100995ea4c5a62b02600916b827eca59bb40091555871753a63800879642b3d144624⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105432,0x9f4543fdab56a3200998abe3818296ab009d8335e735e71700097c64244428e1ba009b94bb0e66b023c0095aa07b9b3aa11f0099621118bc5ecba00932cbe9c7b9a02400959dca52df887ed008d77471931a35cc008d8bba3cd00aa1400838408321d9cd9c⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106104,0x91ea764d083414b0091f8e513f1e990a0093014364a696d8e008f23f9bf2e9795a008f4cfe5c904cf0c008f642e937b8713300876d9b5b59b45fe00898f05fa90f223b0089fb5a72935c2ed009b98963f20843560095ee991b768c5d60099e21d6db1a000300951971706973b000097f09a6c279b27800930473d3ed4ac0b0095a783a7c69065b008f72c132c4fbf980091d9983a42367e4008b2007d1b81cefb0089b6415ebec52bf00812180ddec31570⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106345,0x8f34b7d72a7685f008f3cff1b2169c9500000000000000000008b88c07f933f205008bbaf8656d6db9d00000000000000000008537c9018ce53680087200e3a629bbf40097f49f112e03b6400932eb6ef02e3098009727561c34285590091590d840a713ba0095326119d3c3591008f42abd38d2500d00930c9bf34ee37b4008bdbd7c33c58b35008f47d944deb34a400878322a54ba742800873225425b9a2b3007d833168ded3dc5⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105758,0x8b81b41cf4ac8fb0000000000000000000000000000000000008904a746dcf633700000000000000000000000000000000000081b941035113b2600952c9a9fa3d1b07008f6bc8c533860d100936490f087fa966008da16fe47460492009175026fa179400008b899a8c21985c5008f4a81fe2a88bf5008920610b7211614008b92cd56df14b61008392749bedcfa2a00830ac854217bfe8007586c7cb5debb23⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105654,0x915f8b144202bc8008ba91a9e3c46248008fa06665c41997f0089e672afe8e3454008dafcaceec6345f0087c2d9b2c0795f0008b739467961cd2b0085334bc9e16142c00879921ae01fc2e6007f1388e844c4db8007b20598ed183981006f0ac902f83a763⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106983,0x83b3006ce3333f80083c7d8d39d709cf0083d3a650785b42b007f9efec7d9b5bac008103d8fc17f45fe00811d9ed747d439600756774ea39ec2690079a515354ea7f26007b1f597b80b3a6c008d923301b91a7ec0087e3cc1ef16784b008bd3831219e1ca000870e43c821d64150089d27c9e6c8d1470083dbb11842e0810008774aebfd1f96b800812de70c733f5a2008358ba0e36312ee007b4cc20cccf46c8007302df4d5d1feb900000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109009,0x7fc328e092eb703007fd66ce8644fd2100000000000000000007bb0f3b41fe0879007d0cfb6df5d3dac0000000000000000000710ec20dee9d6ba0075b2351d090fe170089b28893b4102d30085034b177cc9c600087eee8c1bdca37900831b44ca179d0790085e216fb45b6f4a007fe338d862bea2900837c4aea7cf82d6007d2d60cd8794c17007f77b015af3529c00775785103f2465d0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110335,0x7bd580446f6930f00000000000000000000000000000000000077e5d2d56a29a670000000000000000000000000000000000006d17327ccacbfb60085c2ced67ea862b00810ba0d1bf1ef990083fb568ef1278d9007f20c701a1140c30081e8205270b681e007be52e014b7be5b007f7da60b9b3762600792461a78d6bad6007b78d9ad26e90b40073038ae37b8f2270000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111397,0x81c77eeeab3c405007d0d4eccf4231a3007ffaac94c898154007b1e9cb6f554793007dddbb8845a19da0077d2fe5bd9f427d007b6547b572b05290073f34e159226f46007734529035f04d700694dc61be0aea4d0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 60134820394240495000756877142977316420770071131808916134874273

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N63
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
