import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K0N60

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,60,29⟩
def factors := Factors.ofNum 4280 5233 4452

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d348b37b4161ca1000000000000000000000000000000000000d548b37b4161ca1000000000000000000000000000000000000d748b37b4161ca100cf9ae05a11ba3ca00cf48b37b4161ca100d19ae05a11ba3ca00d148b37b4161ca100d39ae05a11ba3ca00d348b37b4161ca100d59ae05a11ba3ca00d548b37b4161ca100d79ae05a11ba3ca00d748b37b4161ca100d99ae05a11ba3ca00d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨55,65538,0xd578a6c872b930600d54ac456bb37cec00d5f6b0e88cd6f4800d5b990374f38c8000d74ef6c27f34a2b00d724c2df7ffd39d00d7bcbd9734c30f300d77ec81702be63000d9201638536614d00d7ca0ef64f8942400d91e816754b29db00d1faaa586632bf3⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨46,65538,0xd77a58611bd637400d77cef65de9fc2f00d77ea2d97e01cb500d73e96c69b7522400d74c1ef2cc3ff8100d753d4c966ed3b800d302edc81c5d62f00d504173ecbd12c500d54afd0912b88b200db7e442da58839e00d75f4b8c785f73700db9ed95b5db62d100d77ab1c5caed4a300dbb01bcd731438e00d77fcb85165817f00db9fd078d1d8ebd00d758b95050ba95100db3ffe96b4bd42800d57660dbaa1072d00d70c3cb7210906300cd9bd662a598d0c00d7763e5125f43a900d778d555e8bdc6400d77a88c9881fce900d73aa3825990b6c00d7482bae8a5b8c800d74fe1852508d0000d1ed3fd24ead2e600d3fbe09ea29b8cf00d544d619983525400d90da1c8d5a313e00d75bba4d9fde83d00d9250536e2b31e300d776c92894d721200d931b509d42bffe00d77bb17520761b500d926f13afca3c8400d754c60c0ed629a00d7c58f3aab989d700d57039ec2f8d0ce00d367e0c9a3bdfa000cd8384d06ec6948⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨52,69207,0xd7017bb547d510500d703eae40cf18990000000000000000000d545179ca3d1f6b00d5566058c0d73da0000000000000000000cfeb60299250d5000d19852d1df64db200db945e9da9aef6800d761ed997292d1100db7511f7bfe686a00d7417a5d9cc01d200db3ff796e57f12300d705963caa3be0300d9e68e2c705f21d00d561979a6e6e9c600d9152140b03fa9b00d30cac2bec559f600d322e0eea62f39000cb11409059d46c60000000000000000000d5f50d8376adc5300d5f9dfbcd433b600000000000000000000d5388322b8906eb00d549a3556594a700000000000000000000cf9d0350d0a59c000d16f3f4a216243e00d9200b94566b38000d75a3d322b0a50200d90a8f46479ffbb00d73a0668f3b146e00d7ca943479876b800d5fd2e287aad07200d75e22e8565502c00d554c0ddecd759900d58f9845a11407e00d1ef1bec676125000cf98f04232803fa00c96a6acc098118b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨50,76759,0xd500ffb363f6e17000000000000000000000000000000000000d31a83d0325e873000000000000000000000000000000000000cddc4c647df543200db0bf279e835ba700d5c4920ff2db23000d9bc4df7ee7fcb400d56f4808ff7ce0700d95079e2f00e99600d50382b9870a61900d7bbdce5987234000d328fd1c02997e200d5a8a817e4d8e2d00cf610e2f93ed66800cf8e9849564f1cd00c74579af6b944ca000000000000000000000000000000000000d3e3bbe51db3bea000000000000000000000000000000000000d301ae92535d961000000000000000000000000000000000000cd671bc02d581e400d7805d6add2ad2000d5b20bb661674dc00d73ff22dfc6cf7a00d55e1fabb3e2a5000d5e62c63aa3603b00d3e8a379073ecea00d5423e0f4e6894300d30fc765dc728db00d3354d7361e6cf800cf21b2c900cb79e00cd1b7541d1b50bf00c593853dfd324b6⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨177,82371,0xd57d570943b8e9c00d39577236fa810900d5285adc7da93d300d32de05223cbb4400d39ee1363c1031f00d17a35f4bca18b800d1f36f0499a096700cf6ba51f760ea1200cfa543014f2cd0800cb2406a5dfad2c700c94ec2d73e252da00c1910776e740e4a⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨356,86754,0xcde64d4fdbc7b2e00cdf3af7593e999b00cdfc79a7a547cfd00cb5ebce6c6b094b00cb9228d8fa5fe3000cbaf757c05f8f0800c3ac6bfea3ffe9d00c7104586cd1dc3000c76aab986d1753e00d58cde5cc9029b800d13f2a9667bbef000d51ec7aee17871700cfbec5e512e21a800d36d04b81b0bea800cf013b59597185f00d18095aced7421600cbc20d1ea34e8ff00cf0583f6a01228e00c7a1febbf1570fc00c71895eb2a07a3800bdbea1318f1335400cde77c47076b1c600cdf4de6cbf8d03200cdfda89ed0eb39500cb5fee730eaaa6d00cb935a654259f5400cbb0a7084df302b00c3b4d762819251200c711b6ba53f013500c76c1ccbf3e9a4300d3ffea20561c0a000d13fd458b396ab000d373f9cd12d9c9c00cfbfb72bf81166100d1db9ddf8b31c0200cf01d2d4ef433aa00cff966cdeed281800cbc33eaaeb48a2200cd5d4756419876300c7a36fef782960200c562302c782b04b00bdc43ccc14a9273⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨410,89812,0xcb3df1794e8b80700cb461e710c243310000000000000000000c7d488cfeb7770200c9097a4951f0c8d0000000000000000000c16bf2171c8527000c370bc201ff361900d31758263beab9d00cdbb1ff6149d0ab00d18611e59b5c77300cd2b535ba5a982d00cfdf8abd046c2ca00cb4bcd0e5391b0c00cdefbc207fec5c100c91e399910eabfd00cb5f0637a5d574200c50507127a4076f00c356b2e5487cfe600bb19ae88ac2dbc90000000000000000000cb3f5627398d43b00cb47869fbd8f15b0000000000000000000c7d6b6389161f0a00c90a9d3d1f737d10000000000000000000c16bdb4ed5d99ac00c3722978bd2004c00d16933c6f36814c00cdbcfdc9aa8e03700cffb3d5c6b2a74f00cd2c96658962df600cf39047b048cbf000cb4d379ffc7eb9d00cd45c2ad21fd2a000c91f645287fe14200c9d1ae227a1fd9e00c505e08b4bed1a900c1c86b2a15422b800bb00fa786f33966⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨472,91274,0xc79e365b87fefaf000000000000000000000000000000000000c540ce76d15b39d000000000000000000000000000000000000bf38528af08a69900cf7116f389424d300cb22d3f2b42b92900cdfb9e172ee477000c9830850d9fb00000cd338ca9e2fbfe400c7a6781e469620500cb3a1ad6b8f054d00c56321c804b002f00c7b49a94c7bbabf00c116ac2f0d7013f00bfa2a7635e55c7700b72d1b649c1cad7000000000000000000000000000000000000c7a0831a2fb4fe2000000000000000000000000000000000000c54239d6c995330000000000000000000000000000000000000bf3480f29982ce100cdddcaadad8da6b00cb249737f189ce100cd4a6745d95586500c9854e721b9650800cb91d0aa5a038f200c7a8cbdfbe67bfe00c99ceee842cb5ac00c564a420d359b5300c7216be132d86bf00c11596d83475f4e00bf0f942d05a953c00b70fc45133623b8⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨532,92211,0xcf0d115b3e3ed3d00c77bd20049bc36d00cd6ddf20d138afd00c5f2d84bf0c24d400cbb3ba2fd683fa400c50a17d9a3b56ac00c9aefcd07bc347d00c1a4ad0b650b44400c715936859b02cd00bd058df91b7905700bf00698a267187300b315c6b86e12f52⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨772,93476,0xc124809adf8640d00c12deb1912405a100c1341a3da2d7c1000bd729d0d17dfe0600bdae19845326ab900bdcffe7d29c5b8900b5f09f1e2c73b1a00b902709616f579600b95367e6a76649d00c92c940bf85f54200c3d51b581e18ab400c791e40ac0460e400c32e12c2cc8744800c5d1f6fb7ab259500c13850d34bb525e00c3b9ad03f9f94ae00bde580958fa93c500c1069cbf2195af700b984f530aa1e55200b901e3b67d96d0300afc02794fbee7dc00c124809adf8640d00c12deb1912405a100c1341a3da2d7c1000bd729d0d17dfe0600bdae19845326ab900bdcffe7d29c5b8900b5f09f1e2c73b1a00b902709616f579600b95367e6a76649d00c92c940bf85f54200c3d51b581e18ab400c791e40ac0460e400c32e12c2cc8744800c5d1f6fb7ab259500c13850d34bb525e00c3b9ad03f9f94ae00bde580958fa93c500c1069cbf2195af700b984f530aa1e55200b901e3b67d96d0300afc02794fbee7dc⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨408,94368,0xbd5d8e95e30f3c500bd67e9c51fe3fd80000000000000000000b9d57ec53cf5d3100bb0d71d1f3881ae0000000000000000000b37d94d170bcbd000b5633a90e30e0e500c56689ffcd7887e00c116a96c270fac800c3db500003b66b400bf641007669ca7500c31272fd20388a100bd6f205fa995ad000c1088bcd7fa698b00bb248d587a5311900bd58fee5d154fa400b5ef4c93399125b00b55209256cc0a7d00ad09f289dcd7c2b0000000000000000000bd5d8e95e30f3c500bd67e9c51fe3fd80000000000000000000b9d57ec53cf5d3100bb0d71d1f3881ae0000000000000000000b37d94d170bcbd000b5633a90e30e0e500c56689ffcd7887e00c116a96c270fac800c3db500003b66b400bf641007669ca7500c31272fd20388a100bd6f205fa995ad000c1088bcd7fa698b00bb248d587a5311900bd58fee5d154fa400b5ef4c93399125b00b55209256cc0a7d00ad09f289dcd7c2b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨477,94369,0xb9ae7aafa90fc99000000000000000000000000000000000000b73b234ddb5e597000000000000000000000000000000000000b13ca3fd5550a0900c1a870fe14448b400bd49e03a1ca740900c119dd1b426a46800bba6eae9390d32400bf47aea63e593c800b9b819b366fbd4c00bd403906868281900b75ffdaf94a9f3f00b9a9ccd694decc700b30d11aaa09b3b200b19204b9eadd1f900a922519ba952ebd000000000000000000000000000000000000b9ae7aafa90fc99000000000000000000000000000000000000b73b234ddb5e597000000000000000000000000000000000000b13ca3fd5550a0900c1a870fe14448b400bd49e03a1ca740900c119dd1b426a46800bba6eae9390d32400bf47aea63e593c800b9b819b366fbd4c00bd403906868281900b75ffdaf94a9f3f00b9a9ccd694decc700b30d11aaa09b3b200b19204b9eadd1f900a922519ba952ebd⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨580,94203,0xbdf997a776fa3e700b9893c6cb5b20b700bd502c17bcb2eb900b7f89aef4766fcb00bb8645f8a762a6800b7055659845197600b9787deeb2c992200b3918f0f52f0c3400b5dca861717d1d300adffb96c08f52ff00adb6dd899e1722a00a5148a92cf92a68⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨326,100063,0xb347b3fa6c2ace000b35240fb1ce39f800b3592eec16f944f00af874cd784df16500afc54c9be30a74800afe8a02011b37a176a7df4ac6fb405e500a9ffe44f74199b200ab52b5359c4b3fc00bbb9bc819d0615600b72d7cd5af2bc8800bb13ba0a6d7aa5000b56a6fdfc7d4ef500b92a6bb77f4870800b35de77f1ec49e000b708b6b31a2c97300afff0ad102f86f100b32a370ad39e92200ab855bdce98734100ab18c427bc78ce000a190b66b41ce6d6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨304,101157,0xaf8c03cab6bc0ee00af979e309ecb35b0000000000000000000abf578f6f3e247e00ad1f19c3f2bb2d50000000000000000000a585accac0357c100a76234cd3f870bc00b90bc5f0123dd0300b36905fbd0319bb00b74b50ffa2074ef00b1aeb5a2a6e8f7d00b565a0e3d9c9cfc00af9fb3230cb966000b3430d244dd901200ad374ff1076782100af8c933f2fcc6ce00a7efd52c9d85e5400a776d56811b0a9c009dffc93e60176b9⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨366,101344,0xabeea45f6f82427000000000000000000000000000000000000a953db47fd67b22000000000000000000000000000000000000a346899bd227f5300b5452fb74f2c5ba00afb2e5f9ee75c0800b392633443dbfee00af03dd8e562402700b1b4892c996ea4700abf97d9198da25700af8eb29f2d2ba2b00a97ab858ec75a1c00abf093640316c6d00a50f8a02e4d05c100a3c5027ebcf1e82009b1d841c3339a4d⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨437,101543,0xb1912dfb4b7f94a00ad09b4d84cd7e5000afef2db4dcdb35900ab3ca2ee62c3a7200af0b3abc49f1d8900a931740fe24dcf800abe002412e9c26a00a5b66a09908c6ad00a91c081df34e1af00a10b3bedf6f8c9200a1006dcd77efe5900971d5535ba04115⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨288,102575,0xa55222b19aa9dc600a55cf1be804c6db00a5640b104dfa35300a18f18a569ac1e800a1cd173c8b532f600a1f06a15160bc5d7699f8602804173de009d06381ed976927009d58f1848a157e300adf26486e78fa5800a9454e22b318ce800ad2fb6af193421b00a77decfb0d7818800ab4159e76b63ae100a568e130fa9f4f200a9178b8aac7cb2f00a3036a2c8e4d82e00a53809de15f6b3c009d8b9242d67f60b009d32acd626862600093acd5d049d5912⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨270,103332,0xa19da5abead852300a1a99706b36b78300000000000000000009f04515e1891e99009f28fe42ae5b4dc000000000000000000097a1e84c33722c9009973150dc09c38c00ab2e7e3fc02847400a586f4015bb07b100a96eb5501e5962000a3c936e620b2e3600a7848cdcc3aa6d000a1b1e8527c0e9dd00a559b7b479704bd009f4166eebb2140700a1a594cd405733d009b00eca279855ac0099a12e205bec98c009116d5d50f80efe⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨330,103271,0x9f06102d703d0b60000000000000000000000000000000000009b6684671613fb90000000000000000000000000000000000009563a261ef0d0be00a771fb91bd1446600a1db2f4560cde1f00a5c1ad3ed380f2c00a1170faa3891f6f00a3e031d8cb3b510009f0bb19acd9c62200a1b12f1fc1d7bd1009b8e17693541dac009f0c977cb50b4bf009720f992ea88be50097021151d1e0312008d3db826f658f19⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103291,0xa3cd1ab89c5c8a4009f25bd531a4ed3700a31801ee93d7796009d58aba43177c7600a12a1555847ef74009b48aefc3c85ac7009f09141dcc4bcd30097d612a8732c538009b399fb4d5d92d0009325af3ca9c528d00932835f1af5ae4300892dad65e674099⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103878,0x976539cbad12ec70097705c53b2d90ae009777caa0d57a1c00093a1f7bd68bef020093e21484d730c34009503298043ab2d7008b6a830cd021458008f03d6515967998008f589d2b4e928a200a11525fd4e1187b009b5fb898a99a56b009f4d177afb65c8a0099974f581b9b512009d5c1b700553ec100977cb6644abd351009b2b63a6635934a00950e8d09ef436fd009749ea8072537ce008f8e621a58feb61008d955dbc9de73ef00814c4e9e076076c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104468,0x939231c7fd789e600939e7ea52a1eb8200000000000000000008fdeb2009d0d9fe009115213c9e283720000000000000000000873b06dc4ab5c8d008b0ea47e4c7326a009d37d32a104f46500978a51b7c0df206009b74d3f6e0549c00095c68e409b231c80099849b8a8dda61b0093a6eff48f0d830009751a6f4fa75fd500912de666ff01dff009384affdea098e8008ba0392abdb87910085cce2cda87bec90079955ec64723cd8⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104699,0x8fc6619b9e2a4cb0000000000000000000000000000000000008d16740fa4e1962000000000000000000000000000000000000833c156245d683400995b64a8754c0dc0093b6db5f313dd5c00979e2d07e920a2c0091f85552dfe86550095ad9f51a9a5a75008fd1485fc4516bd0093707ac5bd98921008d3d7b562e6e613008f938df5e9f1ba000873c4a1aa405f1d007d74d7a234ce44500000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105534,0x957d01375a128fe008fdfb6f9c6d0a1d0093c0fd434fe6953008f0f91eb362d84a0091c6862f50b1abe008be2bcee477e568008f7030102916086008922a8a924c638e008b545278512a26f007f6f58bac79c70b0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107923,0x87918b00b51462d0087a7dcd5eb845340087b48006bd5a5fb008326c4e97b4bbb9008389ccf5378d2ca0083ba8e3ed16ee1c0075c5e8a6db3134d007b1587f889a5a1f007b7beec72c3e97100918ed9374c13c55008bf170da615f1e6008fc7f30ee134dc3008b0f224a9ce39df008db36ab9fb2749e0087bd1c6b6d8e753008b3a55017675b1e0083d95b525073d9700859805cf41a203f007bb878cdcd14b3e0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111182,0x835f29eb6e9b83c0083721da57df3eb900000000000000000007dd48d1d0663663007f456d9697544a500000000000000000007155e741dfdc99300771e2e72aaebcdf008d7f8954d42ea6d0087d842db249f042008ba8019fcd1742d0085ef8b8959fe45400898326be60ad6fe00837eace12edd27600870beb099d4caaa007f7d8c47db2be39008176a7c98b828f90077c6336b10298940000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113810,0x7f30ca6c9daa8cf00000000000000000000000000000000000079b866795a3236c0000000000000000000000000000000000006d608f5f907bc0e008958098e20e02a90083a353ab7e46d510087731ce8284cb960081ac5419099380900854915130348faa007f3e90fe93f5e700081bd2bb374c986e007b2a9abc245dfea007d49cd331b6d0840073561f9316fb1550000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115758,0x85260119c8abf26007f63ab1cf846ca80083374eb3f8c2f72007d63c403a9bc81300810d051c468d7b40079fde343fd0db03007d5e18a8d1fd34300759dbb43c51c2070077f02ebc27371f90069a57a3a0be91b90000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 4054213527874592973924316571671278864508292331132706496231439604

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K0N60
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
