import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K1N69

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,69,29⟩
def factors := Factors.ofNum 4259 5102 4413

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d34078fafb9968f000000000000000000000000000000000000d54078fafb9968f000000000000000000000000000000000000d74078fafb9968f00cf909739ba7fc3200cf4078fafb9968f00d1909739ba7fc3200d14078fafb9968f00d3909739ba7fc3200d34078fafb9968f00d5909739ba7fc3200d54078fafb9968f00d7909739ba7fc3200d74078fafb9968f00d9909739ba7fc3200d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨44,65538,0xd57369fac13debf00d5457428fb3359700d5efb8eb2c8de4600d5b27eccaa8862000d74a641d091d3e200d7202733ac6b64400d7b6f915342d75000d779161528310d100d91d06fe91f287500d7c4d46ef15f4fc00d91f356498052c900d3296bcd164c3e4⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨37,65538,0xd77b997f184bac200d77e26143ecec6e00d77fd2ad3b08d0600d742970b5ad40d400d74febac954b1c400d7578424e0bff3100d32a3262d18d27a00d5163bd572a4b5100d55c5272c9efcc300db7d7a604287d2100d75ea9e4b8345bd00db9e92e05fefa8000d77a9eb143dea4a00dbb0ee7343d820b00d780f6ad672ba0000dba2cb32dbc003500d75c5608f10eddd00db4731ba3cfef4f00d587377a55725e500d73f5562aa7708600cf0675d10b334b900d776af6eb059d8800d7793c03d6dcf3500d77ae89cd316fcd00d73dd7bbdd714c800d74b2c5d17e85b800d752c4d5635d32700d31b392de34f31200d50ebf3afb85b9b00d554d5d852d0d0f00d90652e557d4cba00d75a62f7ea9e4f200d91d77539fb942a00d775f0304d43c3f00d92a92a1b0cc24800d77c0c9cff39cc600d9218894d2624b200d75796b973ac1d300d7c3e7a04a6a52700d57fbadfde5363100d3a19d10552e45600cdeaa220e7b6055⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨44,68997,0xd70ac6f3fdf9a2e00d70d36ff376e6160000000000000000000d55869da25d503f00d569ca741b349970000000000000000000d12ce2431fd683100d1d42a7712e95ea00db9c79a0648b78f00d769679ddb6552e00db7e345a881c9f000d749e2e1925e2ee00db4a2b99a48cc8b00d70ee2e2d6e8d3000d9fca5e8d81d1f700d5750fe915ad70100d92a6d0196f483300d32bd8e450e44ee00d37ab4333d2982e00cb8556b1fff26140000000000000000000d7021e3e95a4b0500d7048703e14d6020000000000000000000d5485e4d293f5bb00d5598e2fd1fe28e0000000000000000000cff0b4ba2f6d3fc00d19d54385c11e6800d91e671792e052900d76001e81a84c3b00d90a2a544bbe21f00d740b97fdf2029700d7cd260fc888de500d7062df2fbbdaed00d7649fea33efb0400d564b4baf59728d00d5a30c930218f9500d30fb91ef400d5900d103195778951cb00c9e6fd485c9defb⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨42,76363,0xd516131f0a2f58a000000000000000000000000000000000000d33c00ef5339f51000000000000000000000000000000000000cf343f02f0ae5e300db1a116037440db00d5dd79558d5a67400d9d76c2ead2cc5a00d586f6647c25d1f00d9697a76c8d42cb00d518a90f003f82600d7e6f367dcb06ca00d34b009d4355a1d00d5e72208f58de1e00cfaef9db3b358c200d11b53b07ffbb8100c7faff619a9158a000000000000000000000000000000000000d5022bc449f50b5000000000000000000000000000000000000d31a5c2900d5f1a000000000000000000000000000000000000cdbfd36a67457d900d78a53750fbf41f00d5c5e051eca814400d74ac73850409ba00d570d4268c30b6500d5fcd071f0e581400d504aecc2ae6a7800d5584168dfad80300d328e1de956185000d359342a351ab6a00cf5463fdae7893f00cd87023982ee98b00c724a9cf862b8cd⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨162,81781,0xd59600b1b03682700d3b554a8a5f4f0c00d53f38849cebe5600d348f1b8991d1bf00d3c71233d704f5a00d1a385087541ed100d31a2ea1eceb30300cfa146979886fff00cffa08326d2697c00cb7906ac1ae9b5200c9f746c0b30e84400c34119f95ee3609⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨376,85919,0xcf1b98d9245c6bd00cf230506eb2730a00cf27e502975147600cbb09de2fa2992400cbeb9f43d78bd5d00cd069f0d406a5dc00c5314660157ba2700c76fac6e17660dc00c7e46277f06d1d400d5bafc573d2bc8600d165a0a46c188e000d543e992b5c59fe00cffb74d14e6016500d3a3df42ef57ddf00cf2b3740ad6cc5800d1c7df61875fa3e00cd1149d8e981bd100cf4ada81909b17800c915e809d1e223100c7b0c989b8ec58e00bf5f3a2ce9d222300cf1c4a58ab005c200cf23b68671cb20f00cf2896821df537b00cbb2100b5ae20da00cbed116c384451300cd07582170c69b600c53517530edaf8e00c77194e79415b9000c7e64af16d1cc8600d5197e8c0e8728100d16661e9adc584a00d39dd70ed87d60200cffc8a8676ba0b700d30d59348e7a5ce00cf2be8c03410b5d00d126b074c192d9a00cd1202ed19ddfad00cdb15176129e82c00c916dc469039f8b00c70b703a6fa2ced00bf637b0633b09f8⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨433,88737,0xcb8664b0526fb9a00cb8fc87995c5e940000000000000000000c9306406a78369e00c95569ac4c2cbba0000000000000000000c30b4d5231940f100c50233524778f8c00d345b68dc75c9ca00cf039b23b075cc600d1cd70a5511945f00cd648e28c69e04800d121c91499c812200cb964dfb3a37b4700cf3539bb3fc82d700c96dfca4b15e1a800cbce0dfad390b9b00c566b2515053cdb00c50807fe1413cd500bbc61b912f2bc340000000000000000000cb880910542749d00cb9170f4609fabc0000000000000000000c931a0fbaa350be00c956b577ccf03da0000000000000000000c30bbffb292d9a400c502b7e1724bd6e00d19ee33e5156d9300cf04b3ff3dea04300d12776de344794500cd660b692b2c01900cf747077925dac800cb97f941e9bd29000cd8fd4a1d3efb4800c96f51da953b15800cb2d01f21cec62700c56764eaf4ac84f00c34ca350396512f00bb99545949c3078⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨479,90082,0xc90aaaa4131f0a6000000000000000000000000000000000000c5b16f0a43dba20000000000000000000000000000000000000bfd922fd059deb500cfc374623f64d3300cb65a888c6bb29200cf3b4125e04ccf900c9e443635549c9600cd8657d3a980f8c00c90f9b5c685692100cb9a994aef720c600c5db7fc166e469c00c92ac50c818eacf00c19249fbb4080d300c14f823618ff86300b7faa3710305220000000000000000000000000000000000000c90bf51365a9f7c000000000000000000000000000000000000c5b2a50e61a4c9d000000000000000000000000000000000000bfd1852618a110800cf1fd4f62f3c1a100cb67c19c6d76cea00cd9421dc35e68c400c9e6ef68b674cc400cbf617191b2f73500c910e9ec2d27c7e00cb099a33e5d970a00c5dcd08c8d4fdea00c785562691931fa00c18edac003327dd00bfa6a9b1c2c1a8600b7c2d0ca748ccbd⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨506,91044,0xcf5459d38c559f200c7ea991a848ce2500cdd5b9395e0a02f00c74770020cd522800cd1d8806a56819000c5665a46f08a86e00cb2295300a1f99400c32708d3db1566800c78885099de19a000bd94f0bcaa64f6400bfa86420e5a738300b3f2ff50ea29a31⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨773,92339,0xc19d88e5e64d3cf00c1aa37276e8b98400c1b28b33bd8ac7800bf13c8318e8123100bf3d80706d61a1500bf5545e5bbd10d600b794f708f9acc4b00b9a242e0022c1f200bb0fce83a385d1700c9940a21d4ba5ad00c53ce6e1e67be7c00c9120330bec38e600c39ec9081902dfb00c74450146633f0200c1b837c08f71fbb00c53cd28b0a70ee800bf645b82cf2f3e000c18f35fbcaab6df00bb362a3c149b44000b9c2ea48a0c67eb00b19dd83f5e553ec00c19d88e5e64d3cf00c1aa37276e8b98400c1b28b33bd8ac7800bf13c8318e8123100bf3d80706d61a1500bf5545e5bbd10d600b794f708f9acc4b00b9a242e0022c1f200bb0fce83a385d1700c9940a21d4ba5ad00c53ce6e1e67be7c00c9120330bec38e600c39ec9081902dfb00c74450146633f0200c1b837c08f71fbb00c53cd28b0a70ee800bf645b82cf2f3e000c18f35fbcaab6df00bb362a3c149b44000b9c2ea48a0c67eb00b19dd83f5e553ec⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨415,93199,0xbf02af8986a1afe00bf09e2cd240eb760000000000000000000bb6e6dd9bcd1c8d00bba05e6da8b1d710000000000000000000b54ac5b074c982300b729f60969f1eeb00c5f801dddf346bf00c189c55f8be7c2100c552fc8228c40d100bfff87a37fd85ce00c38fc8a6312761800bf0ee5c9b6fc66d00c18d11a2630942200bbc1967a9521dbe00bf1055613ce412d00b798199bfc3eaac00b7362af88b0f1ed00adfd2bb8b9caeaa0000000000000000000bf02af8986a1afe00bf09e2cd240eb760000000000000000000bb6e6dd9bcd1c8d00bba05e6da8b1d710000000000000000000b54ac5b074c982300b729f60969f1eeb00c5f801dddf346bf00c189c55f8be7c2100c552fc8228c40d100bfff87a37fd85ce00c38fc8a6312761800bf0ee5c9b6fc66d00c18d11a2630942200bbc1967a9521dbe00bf1055613ce412d00b798199bfc3eaac00b7362af88b0f1ed00adfd2bb8b9caeaa⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨483,93176,0xbb4cdb8f400bbe4000000000000000000000000000000000000b7fee6037f872ec000000000000000000000000000000000000b31c4d6ef3148b300c33834159ff893a00bde7e0e22610d5400c1a4d2bcb9f97a700bd3dfd559678bc700bff3899af33ea6300bb53cb207e54b3200bdf6464d74909b800b91ab272ad71db100bb5d41f70e4bd6f00b3d10f7bd03ecb100b38007636da123b00ab23b1c3be95d50000000000000000000000000000000000000bb4cdb8f400bbe4000000000000000000000000000000000000b7fee6037f872ec000000000000000000000000000000000000b31c4d6ef3148b300c33834159ff893a00bde7e0e22610d5400c1a4d2bcb9f97a700bd3dfd559678bc700bff3899af33ea6300bb53cb207e54b3200bdf6464d74909b800b91ab272ad71db100bb5d41f70e4bd6f00b3d10f7bd03ecb100b38007636da123b00ab23b1c3be95d50⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨574,93029,0xbf8526d4e82380900bb3042b699e7b3e00bf0684021e4753600b98cd1c942e0aea00bd370220705d03900b7a5d1bb28fc16e00bb34938a6ae9e1d00b551f0f4177a0af00b7993efcae6f14600afd8740b36087c100afb7dcd513e800d00a72853adf4fe9ea⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨344,98576,0xb512ac9b0f5570a00b51b107e652422200b520932a477605700b159baf64ddc10100b18d6576f30ad6400b1aad5bece57e0a88a9d9c3e1c7f5e5f00abea31277d07e1500ad4121b4c99810400bd5d4ca117a5ce800b7e00047dab2f0d00bbbb8a116e8340b00b7260c52cf1816200b9eb75c531e8c8000b524543f0359db500b7c26c6d6caefff00b1bd83ffb2dd72c00b50cd0e46c9e20100ad6faa86f64b25e00ad1f991d7b317bb00a3b9c2a8f36048c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨321,99762,0xb15c00482c5fc4300b1658dbe538c4410000000000000000000add0859be14fba100af075a29afb251a0000000000000000000a78b49c21d58b4300a9605ed2f79212900b9bd800cf88eebf00b52e1350976623300b9180a379a4b34b00b36ee419d1b043000b7351a36e73c9c100b16c33ca9f3c55e00b51fe558163c87e00af1c0740a57aa3200b1736f4e8545f9200a9e45cca4fd6c0c00a98ee5417bab19700a122f786d106cd6⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨380,100018,0xadc65d1ea3dae60000000000000000000000000000000000000ab46fde4fb02eb4000000000000000000000000000000000000a55944aa4b06ee400b71c1bc33295aa800b17de7c427b6ade00b564eb1ddf9b3fa00afd0352a057de2100b38b7258517d05e00adcfa4230e4c60200b1738a05036750d00ab69212b7bb07ef00ade3b1ac8e8442100a7168ccdb493f1300a700b459d4539d7009d539e5d8989a0d⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨455,100294,0xb36f6d130dfa0bc00ade8d985860162400b1cc0317fcfdd1f00ad27f5f07c82d1100affa7fdc6439ac700ab24dd29ebaa68a00add3a229e5488ff00a7b5f9b2580643900ab21a5f6d167f9b00a322cccd6bc60d200a32f5ba159bb51000996630dfa0758ed⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨321,101371,0xa753b1e9c2b016d00a75e0eeaf79424200a764dd55e04afad00a3a3bd5e2576b9d00a3e1ac128b95cce00a5027aeef58e834889d23a9580eec1df009f27c1ae2f2433e009f81c6989d619ca00afdd99fee7bd6cc00ab38e468181d37200af2710d65ccf74200a9751d35acd9bf300ad3e6e03832138300a769806ed2cb18100ab1cf0cb4ff721900a50dad31c6a326800a74e8a2dc7a6309009fb8de46c0e3e69009f6e8e77e2058ee009710b108bf37ea0⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨296,102181,0xa3b16b9e34ef91800a3bd3ab2884d6ba0000000000000000000a11d5a1d9df668700a142d58ca9c9037000000000000000000099ed6610a201b3d009bb004a9e01fa7300ad2f4bd8acb85d500a7890a00bcd56c500ab748257f75089800a5d2827391e43c900a9922d5eaa0d19900a3c572bb62cc57b00a76f51a1a8611bd00a15bc0fe6e1d9ff00a3d37a3add196de009d26ab34b4b2fef009d015dd7ec6d81800936b745ff583081⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨353,102194,0xa11da212ec82fff0000000000000000000000000000000000009d964bfca997c4900000000000000000000000000000000000097b344c821e9f9500a983d1f922b490a00a3f2f538d05bdb200a7dd22abee306a400a32917e9eabb16000a7033af9836d04900a1236491855bd2800a3dee84c9e70007009dbfb950b00df0600a13439d307acf840099596eadac62fe000994fee37fcbb789008faf432c24e819d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102311,0xa5f897896c3f74100a141b10c1e15c8300a535d826c651c87009f7e44a15d9dcb200a34f3309a9cc86d009d74398fd55bdbd00a130ea3b5172d8e009b136455f296ed4009d76ba85e94506400957137cf2e3d966009591f58ed9cd564008bad68489d13e3b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,102949,0x99b90c968b58bbd0099c5a8bc0b6696e0099ce130987809f700971424b9f296ebc009739b424d07380e00974eeff02044b9e008f7d23e0e4a40ba0091934c7301d19270091fde11d0be9feb00a34556a210d50b7009d9dcb77152d68500a18c20b055407b5009be6773f0bf6d34009fa68b07a8383980099d3a5af15f3dc7009d7714021cd307500975c481202adefa0099ba51e10d3858c009320bd24a6dfaf10091ccd9d31580117008945d53beeb55a3⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103168,0x970fe0e50848870009717405f6af08b2000000000000000000093629608a6247b10093913da0c023f0100000000000000000008be76f0a8b44d67008dfad5c81b56f3d009f8bf14c7c99f910099f653f6237aa6a009de0fc5698fa19f009926f144eaac78b009d012dd6ce41cd700971c4d5f75578bb0099d16c8135bc6a60093afc3537ee5869009724216e76f2677008f5fde319b43b11008dae8c7fc57f479008168312fc1d7571⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103004,0x9346d012683e6500000000000000000000000000000000000008fb9f4642a0d7ec00000000000000000000000000000000000089118f8c324cc60009bd0946c5577e3e0097268e2476d625d009b1aac708b8ff9700955ab57a18e119a00992ecc500ac424c00934dcda738ed7e80097115cf14fa1fdf008fecfa3ec2ebb4100934af6a286ec51e008b37be64483c6120085fed1fabfba1b8007b0aa1ae149a2ff⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103450,0x990ec405d596b5f009356b3b0a144c2e009746cedf66987a100918efea5c4a7663009557408422fd92b008f748d3492a779d009326f2f50a69d81008bef9ebc7ccfc24008f34f3450e5e94f0085428cd148aeb21007dec68ea83abb6600000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105486,0x8b545e0079d03f9008b6597a288715af008b6f5862281266a00872992dbf0fc6d600877e01847164e9c0087a792d1a07199c007b8e8e6bb9e3372007fe75fe0ba177fc00814d99f30418b9800952f727c034566b008f7cf300b91143b00936495dd3615b1b008dad05605e27c93009163eaad705856d008b75fd9e023e819008f15b6c68687f870087c1d57b01b7bf50089c84df4e804df8008182c20ca5837be0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108230,0x8749cd0c0d1eff300875938feb78c8260000000000000000000831a3cd9a81473a00836bd2168734a400000000000000000000772c35a37aec5ce007bf690bcdc46d0000913af9b920ad0e5008b87250659c78f7008f67d28b70d890d0089aad8015ca29c0008d5ac39f0f7e15700876375196ad2214008b07e32ba4860a400839e1c705a4eedc0085d5fb7a61a62b9007d8ed011db6693b0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110136,0x8340817603f2c970000000000000000000000000000000000007f2c2a697b9d935000000000000000000000000000000000000733591123515c08008d34f53774ac08f00877ccf66378de02008b5ad5d59ff0605008598072dd2f640f008948377b7b0b15900834c7fa93a092ac0085ee937bd73a4a5007f762bf72afd1d00081c57d898b7192600792c6716920ad0c0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111413,0x8924db64a74ac120083672b75561c1070087448d401e09e4800817b4420a5223a300852d3f617015f30007f2c61255e68c400081b5582bc3a63d8007b2cc354a8f94d0007d6a29811d7805c006f721471f6a440d0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 3721810901190380626932069089539882126623150722825707118295831781

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K1N69
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
