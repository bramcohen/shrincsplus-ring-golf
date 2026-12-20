import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N63

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,63,31⟩
def factors := Factors.ofNum 4272 5185 4438

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d345afa23d4f15e00d345afa23d4f15e00d345afa23d4f15e00d545afa23d4f15e00d545afa23d4f15e00d545afa23d4f15e00d745afa23d4f15e00d745afa23d4f15e00d745afa23d4f15e00cf971b8acca2db600cf45afa23d4f15e00d1971b8acca2db600d145afa23d4f15e00d3971b8acca2db600d345afa23d4f15e00d5971b8acca2db600d545afa23d4f15e00d7971b8acca2db600d745afa23d4f15e00d9971b8acca2db600d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨51,65538,0xd5d1ae716b71cfb00d5d26cd4dfdde940000000000000000000d72d4bef2e6305a00d72fdffb3359bec0000000000000000000d74ed639241172f00d762a60ea0d7b5f00d90f4017c2569c900d507984954deb7f00d96a0e4ffbe0b0400d55ffaf52f1ab9a00d9e2bee688f357000d5d2ee8abd140c700db40fa68163198d00d73182d2c8f792e00dba2ec87f27517000d76ec60fccf146200dbbf1367b196a1500d1ee5d9982a16900000000000000000000d7223443643a2a600d722acc447023600000000000000000000d7773edbff2bc7a00d77a826476345950000000000000000000d79f842b49cea4800d7b8987279115db00d5769da9ad8ecf500d548bccc7c05d6b00d5f3fb1cf84a39100d5b6dcaa644f20f00d74d2e47564ac1d00d722fedd6aad61e00d7ba78a44a67d7d00d77c94977d0973a00d91ed61e4e7969500d7c7f1b5f4f479c00d91e7cf815e123200d30baf907083be8⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨65,65538,0xd7339d9e9711d47000000000000000000000000000000000000d713b507578a90b000000000000000000000000000000000000d50fab438c4fc2000db3142aad9cbea500d7189e466ec044700db4be4bba7a163200d72f24b377c056200db5afad558de05300d73491d9610b11e00db50b22a44ad9dd00d718007ce295f6800db099d983f5b06a00d53a67ce7b65d8100d7278e078403e4300cf5c856f8e5e8db000000000000000000000000000000000000d77f5ac4e208404000000000000000000000000000000000000d75727c07f9b4da000000000000000000000000000000000000d54ea1d48cb148200d7aaa75a9dd550e00d75dfb6bd8fc63e00d7d0800ca787dd400d779fd6c58c591a00d7e65c808e65e3500d7808fee8d5451900d7d90f9f3d53aa900d75c9785faee6b100d7748378ced52ab00d584bb202bf82d800d38a7276d3c96ca00cfa3764c45bf625⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨177,68927,0xd7c393d35fdd47300d75ff3ec562105700d7a4074ce92183600d74197b814cf8a800d76c60e1a2fa86a00d708593c45df39f00d71ad018bd2d45300d56d373d841005200d5508c49e4dff4a00d3289513664d01a00cffc27bce4a02b500cb615d41598e518⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨341,75989,0xd3fc57c3fee62e900d502d93a318028900d505eb9be3fc1f300d3035be983529e800d31d2e50efe318d00d32be4d58c870a800cbcb86051b89b0300cf1c093a7f9ef1900cf77d85f941378700db0b2bd671da43c00d5c3f31d528008e00d9bdf7a453e4c8d00d5718d5f942f29600d954a1183a7842f00d508035d906e23400d7c682c32f6c58600d3353aee7349b3c00d5bd0a4fcf37cf500cfb0087e5cdf63c00cf84326730f8cc400c70487c3032255300d3f9099084b061d00d5013220746542400d504448226e138b00d3012f65bbb7e8700d31b01cd284862e00d329b851c4ec54800cbbac7b44e320dc00cf17d9a64c4908e00cf73a8cb60bd8fe00d77b8ef2c1520d800d5c15614f887ec400d73dfe4b0c5684f00d56f6207b59defd00d5e73978995981300d5065c43d3533cf00d54690ed209339400d3330e6aabaefdb00d340f89418cbbe600cfabd8ea29897b200cd05c29922033e200c5edb807458555c⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨491,81016,0xd1b22d90e85c42400d1b9d7079063abc0000000000000000000cf9aa1f35e0248b00cfc0a6943a7db7e0000000000000000000c9726a6ec82211400cb7b8f48ca85e7400d90eb67d992be0900d3bf2e205589fbd00d7a6eb4a690b51600d355259c6f1d5d300d72b77d28f7009000d1bf2369f2a9ba700d56fbcce988956700cfd9b8d161ea4fb00d3445e8ffd6f82000cd0c5836fe9d69e00cb6ffefe5f8948800c3428ce3c5460770000000000000000000d1abbda83cb74a000d1b35d5625763820000000000000000000cf924ef7058446300cfb826fa2c2fe270000000000000000000c953d3775dbe42c00cb6af9bc912d06a00d5824b0440cda1000d3b9aff7436445700d52f08629d7948000d350bcd3da054e600d3ae6e1289fda5d00d1b8a30e100ebce00d309882308bcf5800cfd11ce784d511200cfd66d4596aac5a00cd03a87098d54c500c9020c4c07d82c300c30b5dd08a29002⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨480,84569,0xcf4e381444ea0b9000000000000000000000000000000000000cd2db22bd33bb24000000000000000000000000000000000000c7402d97d6b231600d5d3f330116d76200d17c470ebe789aa00d55d6c5c061d03a00d11475e3f98480d00d3d3f68050c111900cf53293dcd8bb7900d30b7afee54c32a00cd45c9e28596afd00cfa593c3321613500c91f2fe1b3109ca00c7c6c7e966f408600bf4da93ba9e6c75000000000000000000000000000000000000cf45389e08fdddd000000000000000000000000000000000000cd22679ac2850a0000000000000000000000000000000000000c71ad0e33e0e87d00d34eda88e1be24f00d174550199c3dc600d1f67390865eec100d10e2c54b7cee2d00d151931222f7de500cf4a1adadccf60000cf84110e5171f9c00cd3a3918d6a363600cd33ae1a8b3486d00c90a564667af5f700c540f6a348b80cd00bf0bb045038316d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨434,87631,0xd102b85308622cf00cf17a1456c2cd1d00cf75dd9342de66700cd84460bbaac9db00cddd526787b232e00cbbb39a8053641200cbfe46d394791b100c9774a58cc2d61400c964b7874b2b67300c3c7574ce2732cf00c171368c862098000b9bfcf51b429138⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨296,90713,0xc7fc838f2197e7c00c9061954a87288600c90b3fd5369f17800c5445093966466200c579621611e96a200c5979eec9e6b9067cbd7143861a4342c00bfaf603a72acabd00c11e2a3b145891300cfe32769faeb47b00cb7daad05587aa700cf4ca9737557e7900c9fad1344e845d200cd8dd6c1a6a956d00c90ec21e9b9f4c100cb81fe0ebe7db2400c5aacefb895dc6500c7c73529d7c333400c1494c2803ebd3c00bf903f45f14a84f00b74b447f0d1025c00c7fdc56bd7ac1dc00c906ba43037ca3600c90be0c391a932900c54576a79f098ca00c57a882a1a8e90800c598c500a710b6e7cbd780a35b1d743800bfb19bcb86891f800c11f48039e46cb100cf36fa6ddfed04100cb7e76b0628c1a700cdaee2f3340f52300c9fbe3b84403c2b00cd02fd72ebb1fcd00c90f630cf6a967200c9fbc0ad0375bff00c5abf50f9202ecd00c732827ae286bfd00c14a69f08dda0db00bf0aa7768d22f4e00b74e89bcad8e740⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨374,93063,0xc531d99838a0fe100c53ab8a633fd5660000000000000000000c196ff3b552949b00c1d465e866e318f0000000000000000000bb43927f91b955300bd2bad82e5f8f3c00cd309f288bd030800c7dc453b7c7b5dd00cb9919f236e1e9000c73428ff2a9dc5100c9ddbdd1e91c4a300c540e58654311f000c7cdfc1a94903d100c1fd4e4e3e020ed00c528f715f137f0600bda3dabe35b344b00bd2187d2f70931b00b3cbaa701ebf6c00000000000000000000c5398582297808800c5426848da50afa0000000000000000000c1a481add39091a00c1e1ffee73e73a90000000000000000000bb5627627204b8c00bd3a0cc2c94b85800cf591dd0e7a635500c7e6b9ab7a0fbd700cdcf7c2d31bda0d00c73afcbe331729900cd0e9ffadc50aa600c54897b20d8406000cb05b302fe9004c00c3057ba51ede5fe00c750712e93f0e8300bdb26fdd83e451700bf4804e93a7022a00b3c6356b9b6ad17⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨811,93961,0xc17797295b93082000000000000000000000000000000000000bf104112421b143000000000000000000000000000000000000b912b6963ecb5d300c970b53fa544ed400c51f1591d587bf400c7eb5e8b47a65b000c37111cb55a345f00c71df8a166c1d2600c17feee41a0901c00c51673de0d020ae00bf30a5f28daee5c00c16e76bff3f743200b9ccca925a28d2900b962d92b6c91e8900afdd5390f0b55c5000000000000000000000000000000000000c18b2f5e1d0f53d000000000000000000000000000000000000bf233faf88de0df000000000000000000000000000000000000b93ccbc3ee9161700cba1b8d7c3353e800c52ba2cedb52c2600cb16583a5dc258400c381ef2a918bfc800c943fc969b72c6900c193a78441f813e00c73b77f529acb8700bf4404ff19abf8400c39f2df9285db9d00b9fe5bc70e086d100bb920519fa58adf00b13724933023ee2⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨903,94208,0xc7f451d45680bc400c16fbdd8f231db500c74c7a11110209000bfd9afece59199700c581426665eae8b00bdeec865789735c00c37244aa375fedf00bb83ec7209b04e600bfd2d4e02ef51b000b711357e2749cd300b7ada7beb4a7f9100ad4cf520e7b9a7e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨531,99537,0xbb3e6b0c41a26a700bb48599ac0b200300bb4edf7ba409acb00b78e4ac180d7ae900b7c9f6520c022d300b7ebf620fa296197cb119ecb6c6833b100b31b350342250e900b3736a3561bdf9f00c3a0c1528d2587600bf1cd91a0be91f700c306098b6b7000700bd5971e4f992de400c11f3a692bdee7100bb535128f5058de00bf04da374bc51f500b900c4a071d0a2f00bb36ee1aa8591a400b3a9661699bb27a00b3488e79277c28d00a9ea59535842593⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨320,100454,0xb7900250de3547f00b79b294d5e810d00000000000000000000b50932714fc088600b52d109e72527b60000000000000000000adb48229c428d3c00af8b599c2d9a43900c10628490d5445000bb60727f2ad01de00bf474b06caa389c00b9a916382927b9900bd66bb71d68fd0600b7a2ecf766e5d4900bb4c3015426e6ba00b544eb366f3b49000b7aa6e06a915fb400b1122144c30702300afaec15ef418b2f00a72cf13ff962637⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨374,100550,0xb50290a97382582000000000000000000000000000000000000b17005d9c29af78000000000000000000000000000000000000ab707b176a1358000bd4a2baa9c5869600b7b84a367468c8600bb9c7d870338d9800b70a150206fbc0700b9c638e699ce86300b507ee6436b624300b7a7bf942d4dcba00b19743fddb9647600b510700c2b274c200ad30b7e85d9a86500ad07cc9a78a8fc700a34fc9c67f7e095⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨456,100836,0xb9a5bf5f54ef25100b5165ae4de3784c00b9066b9f8da544000b34ee0b64a51b3100b71eb22d2d4097e00b14835d2296525800b505bdaf54294ef00ade2743caf8f0a900b13cf93ba6ef5e000a92eadd69130d8a00a92ad21848c470f009f4df1449fa660f⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨315,102064,0xad7328c28ae719c00ad7ec5f600fceea00ad8666aca1b1cba00a9bc81f0e8135cb00ab005d62fb6d98e00ab13ccff8ba57937ca31bc08c1a99db600a5285268b05308b00a58604b2e66c0aa00b70daa44cad80c800b15e538281fd6df00b54a8e6d3d195da00af9e1750b2e825500b360c63f850180c00ad8b990b7e5538300b13654b93e7e8df00ab202257c925ccb00ad5fb6e75a5c2c000a5bf5c8203a649b00a55d837ca1bfc31009be8c92b3b4db47⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨288,103077,0xa9cc01701af9c9000a9d904efb4ad67d0000000000000000000a724259573b83b700a74cb83811a310b00000000000000000009fd6170ebd2af5500a1a2124f2997ac000b34f0317365550500adae2ad780ee13c00b1974bf088a01eb00abf8d77b26b210100afb19087b4eca9e00a9e214750b7f4e800ad84111721e183600a767b73c662077c00a9dd1bba58bde5900a321d2bc3a03c9a00a1db071da1febe200993c331a233cc0d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨350,103250,0xa7260596f508308000000000000000000000000000000000000a393d1b3f7a2f900000000000000000000000000000000000009d8fdd287718e6b00afa0da15a05958400ab099666fa1475300adfad9e4012267a00a93831c8ccfaf6f00ad0f07ebed2aaea00a72c3af48f41b2100a9e9ff1096019b200a3bfcf90ca5a40500a7309a5f58c6c70009f455697d00aa6b009f2533f953ebb36009568364717581d2⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨421,103466,0xad07215af73d6b200a74c32a3391d6f300ab3f1004b86e42c00a58542efc7dcf2a00a953538cdbbd9cc00a37315285d7250100a72d7fe4a55b52600a10953a5b7452eb00a364584a4aa47da009b4adcbd85f8e77009b52145cb84fb590091717b18ef962ad⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨283,104523,0x9fa43e298b26086009fb15fbcb936496009fb9ff86018331c009bef7e819ebd9ff009d1d441439b1f4c009d32a4c71985b697c9540e08b10f7a1c009748eef096522640097af5aa75b6eb7800a94ddd07e5ea7ee00a39f8535602074b00a78fb6efb7323a200a1dfb01f2d8f29300a5a0c2e67cc48b5009fbfdfac6763a3200a366e364932132a009d40358e5ccfaaf009f915e26b4a84c90097ee09563e648dc009797bf0378f49c9008f146b4e40c3506⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨263,105302,0x9d0644218cffeae009d0da13f5731353000000000000000000099496f679c296e00099765337cec87860000000000000000000930d58b304fb0b80093d6be61bb1f48d00a59dcd6b052cd17009ffdf0098a3b51e00a3ecb7f526c1098009f252476a44b9bc00a301228ceafb9bd009d12c1b69d71bb9009fc4712464a24290099942f838bbeec3009d12fd363336171009544279e3c165fa00951851b78c5fd08008b6aa28e24919b7⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨324,105262,0x995254c38a5f85600000000000000000000000000000000000095cc1c1f5d1fb810000000000000000000000000000000000008fce54647834e0f00a30231c177e8ad5009d3c3594f9db49c00a1341f1b228359d009b6cf4e3ca05455009f43dfd02bf00560099596365c499a5c009d206a92477964e0095fd1912d184b5c0099631e47aa116e20091722af652b97b000915ecfcf73f9c000087a3212a79ccf33⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105331,0x9f47e372616fce000998e54a4f433f62009d86c799df33fb90097caf8ad0e82cbd009b991e21b12ccf30095af555e50cbba9009966c152b6288290093319a063b709d20095a51d5e1c9110b008d80eb06eb86227008d98e05f3cec531008394d71e958aec5⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105976,0x91f2ccbccdcebad009300b4c0fc7afc100930594f47009bd2008f2a6ee19e42ba9008f541d1541585f2008f6bad2b265b7c600877ae5e5973c0eb00899b392b7fc2fa4008b052b05e403f82009b9d3da7210b4320095f4cabd496ed460099e84df1e6f532b00951d6cc25d986060097f7ff288a35468009308cf8d786fdfd0095af1bd47d73b10008f7a7c0a80f5b8b0091e4d18522e8f6a008b286789fa7ef800089c88b8128339d100812f1dc6e534810⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106194,0x8f2d8ec77a26ddf008f35f6d0b20a50b00000000000000000008b77ec352ffd437008bab15be2c302b7000000000000000000083da229eb3e78270085fcbd8bf8f08330097ecc465a3c442b009329d61d76f67e40097228473873f68400915331b0629162f00952cba73e3aa5f1008f3bb9d9c5ffbe200930676ca51decce008bcc9264dc23b56008f3b3fa789943990087642bf56dcbff20085a05ef734a6353007932df01c67ea52⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105998,0x8b651dfe525f6e800000000000000000000000000000000000087cf18a2ab3de0100000000000000000000000000000000000081072cdac42117e00951c333f3a2971b008f57678e2afb03400934fcd8eee3159e008d882c36d02ae3400915c6f8154d3d1e008b6cf6753aa66e3008f2fce9d6320cd200890336f627a10bf008b61132cdb8abe2008336eb7db7ebfed007dc90696e2fb43c0071adea36b17bd0d⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106401,0x91461c3de6174c3008b8964e37013944008f7e75c893426bc0089bcbf51b8f8e64008d858b9b5e0eb54008791ea087c739cc008b43c021ab6736d0085014475a47da3a008745ef3b285f6bc007d35abb7a7d434f00759f9cdbff05c9d00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108425,0x836a641b4ec5bab00837cf948ceeb3030083877ed05a09f94007f2febb88107be1007f8793471dd3f69007fb2bab1464533300737ea462e1654420077d3e9f2112395300794047e20fb97fe008d68874ca203cf30087af7d6e57a5afd008b9bf19be8d4b040085d8308421c43a200898efc96e49ceb100838eaa215574b5200872d22a864ad822007fcdfdeab7753190081d8c546a415b72007973509df987f1b0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111199,0x7f5b38056405f82007f6bbb0a1848ad700000000000000000007b1c133a8774fb7007b705a4b1361c5600000000000000000006f2038e72e1f6030073e27f865af28bc008971d03208a298e0083b5e1b2d1108ce00879af33857104260081d080fe21be0650085806bbcb7c649b007f76afc8a6ab2d000831b01c99a2a992007ba44c3bc7a485b007de2a03dc58339000757ee369f2fcaec0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113145,0x7b4ddddaa321c79000000000000000000000000000000000000772b7241bba7ed60000000000000000000000000000000000006b2934afd881e43008566bf5fc079c46007fa59f56f2d22f6008387c6e5cdada9e007db728a8ad1bdd6008167e0634cee8aa007b5a9a3d8ee1240007f0661890b6a3aa0077778059a95213c0079ceb06871e1cdf0071206860cc486bd0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114449,0x815065af0bf1826007b8965b6a0060da007f6ab6cf344b2dc007993e4a2442b51c007d46e9df1fed48f007735f49d69045610079cbc43e209593100732ac5490d6b2fd0075700f9605348a20067634d7f18f8c520000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 199890551293273693688483383064921218679144092279736615566385386

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N63
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
