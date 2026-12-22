import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N65

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,65,28⟩
def factors := Factors.ofNum 4268 5156 4429

private def p28 : Recipe := ⟨0,65537,0xcf94d4a2e83a10a00cf43dd4f202e73b00d194d4a2e83a10a00d143dd4f202e73b00d394d4a2e83a10a00d343dd4f202e73b00d594d4a2e83a10a00d543dd4f202e73b00d794d4a2e83a10a00d743dd4f202e73b00d994d4a2e83a10a00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨39,65538,0xd7144cc349d4e9c00d7150420a04df2d00d7157c8e5aada3800d75355c7c86647a00d7590f444fe82b200d75c5247f1524c800d72e819adada8cd00d75caf6597f4a4200d775bfb01254f9400d94f8ffabc7cdf100d54544ae37c757300d9ba3350912cc2a00d5ac3efa1edbf2600db2102fb96eca7000d715ce9a7101c0400db745d88b7b96cc00d75e6426ad6854d00dbcbed61107e98900d7851682dfe735500dbb9b9359031f7b00d1a89132ef5214900d7110902b7e50ff00d711c0600e5e19000d71238cdc8bdc9900d74f0e31e234cf900d754c7ae69b6b3200d7580ab20b20d4700d72900403903eb300d7572e0af61e02900d7703e55707e57c00d5cd19d96e0d5ac00d54195fff1c281800d72fe0cae621fbf00d5a752e66281a4e00d78d36d49584e0600d7128ad9df11e6600d7ff6395a09a20b00d75a1c90c736dcd00d939c81655e854f00d77f95283e1093c00d91941a581704e900d171a9ab5d4132d⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨62,65538,0xd7520f11ba52fc500d753b97ac7e47060000000000000000000d71f8cc2f311d4300d7274e41c48833a0000000000000000000d39c7faaf39cb5500d512895e45e92d300db60ae91018a4d400d742afa5b8fbeec00db7918c0719b9f800d7567ec489a167300db825ca014cf9fc00d754dcc202d515b00db6db070484e70400d72c479bab0212d00db16a1ef64e1a8a00d5418a84ea2f92d00d712db8884e8fa800cf62f7ae319ffd50000000000000000000d7483fa022e42fb00d749e53447ab0b00000000000000000000d714811b5830f3500d71c2ca4cfa6c310000000000000000000d36b71a145b3bcb00d3f25297fcee2ac00d7eaa7c82a797e400d73ae07c2d49c4c00d906b5d9f013a1000d74db56e478f78c00d90d9fc17559cb500d74b0530cfe846700d7ffb44932d558900d721180f9a71f0c00d7855d250ff8bef00d527a59c1fd436700d36ffa68ac1699300cd6c92b88da8efc⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨47,69919,0xd5cb017056b99cb000000000000000000000000000000000000d5306c944a70367000000000000000000000000000000000000d18a0c51b2847a600db692129167959f00d73b5e884551ecf00db4b3bcf6469ea900d71cd4dc650ae1d00db1af14ba04fc5600d5cdffdebd9acad00d9af4d1419309b700d53a85c88dc3d1a00d7f9c38d4a3f3b100d1fdf9918573cc000d39febc2d4b01a300cb570bd07fc57f6000000000000000000000000000000000000d5abb505b88e57f000000000000000000000000000000000000d5115501bf9f04f000000000000000000000000000000000000d12236a6a4dfd3100d7fb23e919898a000d72c85bc0f5bb1600d7d28e7a81b57bc00d70d70da0b59ce900d78fa22b028170e00d5ae9eb5d04a18600d731b86dac78d2100d51b1e6703cd31200d566718b471f1c400d1908f5a884495b00d118454a682f14c00c979f652e5ea670⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨176,77273,0xd74a053083cbdcf00d568882e547b8bd00d713725323afdcb00d520b153feb9d1a00d5a5720d198853d00d38effaea2d237b00d51bd06666cdd0300d1b6fef67b3170400d31add6a492950800cdcf99c7ed7ab4900cd336e6a5221da200c58fe9742e18477⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨380,82721,0xd127c6fbba3c52b00d12ed636e54880200d1337926f33045000cde7a523f8dcbbc00cf12dc651a12f8b00cf248bd142ac73600c75fe1989e285e600c9b85aba45a2b5800cb23eec1b4a4a6200d79a306b082eba300d35012c9b45548100d7383c2a4533e8100d1f1d3b736bd6de00d5a8ff0cf3badb700d136a1ce0b7159800d3e943885fa283f00cf2fc4c1e479ea400d180bf87ac3e8c700cb4fd8fa5c1cc8000cb00900040c87c000c1986b8899714d400d125bb9337ae4c000d12ccace62ba79700d1316dbe70a23e500cde3165d6e4fe2800cf109501d4cc8c300cf22446dfd6606e00c7528414c7c9f7b00c9b1abf85a7382300cb209760bf0d0c800d52372d2b3aeb7600d34e0d7cf3ac04e00d3bddf749e8de9300d1eecab34d7111700d330a470e0b071800d134966588e352f00d1612150e82c15500cf2d7d5e9f337dc00cf1899fc1033e4a00cb4c819966852e600c760cd59db4b37200c1890deefe63f82⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨437,86441,0xcdad06a474d8f0c00cdb68f13a4c5d110000000000000000000cb5fc9a0e420eee00cb880a37a68ea820000000000000000000c52d92fcc07fa2900c72e2090600d3bb00d5499b3e0d8b09400d1097bfe344898200d3e02f1f7d7a37000cf77b801d25154c00d337e8bc342c3e600cdbd2bfea1914cd00d159d8dbe4c0bd200cba2b857db2fa3a00cf0de06820ae40000c7a897b298c9e3600c72b2fe24a20d3000bdfdcd814fdf96f0000000000000000000cda646548ad37e500cdafc2a929a0d6e0000000000000000000cb57fa8150d02c400cb800c52d5376db0000000000000000000c514b3af2fffdd200c720a970f7bd54b00d1d5d2cd78ca88300d10617c2b4e7b9000d157f7f8f9dd24a00cf72a70c852507500cfc0666aa93687c00cdb657551e024ba00cdf407079d4521600cb9a9cc53f8cf9100cb88ceb09d6454f00c79a7f5411c1d4c00c3a58d930482aa200bdabe739884e0a1⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨480,88574,0xcb2d1f0813767d2000000000000000000000000000000000000c7f5e8e1d60f321000000000000000000000000000000000000c307deef25b481c00d1e42677fb0fe6800cd8251a9884d96600d15860335d145b500cd0ab2724537ba000cfb38a8f63dd43d00cb3264f028c5b1500cdd41921127e6ee00c9125a49b170e5400cb5a99c5475093400c3cf0c905b62fc300c37341d4762cd2e00bb12f4e47cd09d6000000000000000000000000000000000000cb24aac72b1ec9e000000000000000000000000000000000000c7e223af1998153000000000000000000000000000000000000c1d2a584005e9b100cf59a10bb278f4200cd79f582c726cd100cdee3d46a183b3800cd0468a2000d1b900cd3999e11f655d300cb29e0aa74f050500cb52fda952aafd200c908340c616598300c7f98d60854f3d800c3acfef8e84a91000c105ca5192427bf00b9b7c5bb65e6e8d⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨430,90260,0xcbe0d80ac35010800cb01748883446ad00cb51244cecfbd5500c95a41e18882d6d00c99ff5ccf34182a00c77c3adf1f77d1e00c7adcf3ae2cb7ec00c5359535bdbaba400c524c6e1f9332cc00bf7a0b08aea3d8c00bd349014c23c3ed00b57cc5154846f40⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨298,92284,0xc3aa5533e7d435300c3b7c9a4468a9d300c3c09fd9c641ed900c10d9611194a40a00c1395cf693be01700c1524e7ff74d9cc80b938351f300135400bb6986ec0dfa98000bbde8d8eadf888000cba82dd4e5ccb4900c74cbd15d1d2b2d00cb1f1467b7082bf00c5b20062437cdd900c9510a09837ea8c00c3c6a51419218d900c741f1e4914853d00c16222884fb86de00c37aa4d6ade949a00bd13163ee7dee5b00bb53c827417ad2e00b31c041b6ba2b8100c3b3309b95fbe6100c3c0a50bf4b24e200c3c97b4174699e900c1158dd57855a6d00c14154baf2c967a00c15a4644565902f80b966ef4a92e54e800bb7917691cdc31d00bbee1e0bbcda21d00cdb96bf1d5440ef00c752901eee24eed00cd2abfd40e50d8f00c5b9b301e498e3d00cb5ebd59f67f07000c3cf807bc7493e800c94f0821c3d02c800c16a1a4caec3d4200c58a091a07eb0d400bd1ade7d6f4fb2900bd61980219fc38f00b33315bef6c600b⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,93867,0xbfff2e2db99a77500c1071609b1d06ef0000000000000000000bd548ed2c23415700bd875f8e645a9ee0000000000000000000b709a58a49e938600b7fac7880385cba00c903a0e2b801e7d00c3947c0b4448a8c00c759d7cf750067800c303936f51c8aba00c590c3ab219b2db00c10c4e3f4fc5e0c00c381ca7c7aa64e200bda9392604c6ef600bff12317a5e3f1100b9617beb60588b400b7dac216160962300af703d7f0a2ad9e0000000000000000000c10b323d0d46a0b00c112cb67619bf920000000000000000000bd6a87c1484bfd700bd9dfc045dd48620000000000000000000b7424d08a0a7a1500b919a67b61eb1f700cb0e2ea4ef4cbba00c3a36905eac187c00c967e6bd3bd9f3c00c30da1af9c6683e00c7a10e1f4e70e4700c11815797f1af8c00c591791f9a02a0c00bdc03d6109b023700c302ac3669fd1e900b97f3631102408300b9ee0e89cbdeb3f00afd1a6d14865b60⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨708,94279,0xbd3acb18d4113c2000000000000000000000000000000000000b9ca4897709385e000000000000000000000000000000000000b3cac6b95b96efb00c536b079cb1493200bfe32565037f93000c39cdb9533962ce00bf35bbe1c10a1ee00c1df9b32a3094fb00bd41cc3e9e54f8600bfd3215bff303ff00bb000bbc333ef3200bd34913d9d60a3b00b586757177e734700b52866a84a425e300ab9c2b6b3a6f03a000000000000000000000000000000000000bd52c6680142a7d000000000000000000000000000000000000b9f9f8f9de9884a000000000000000000000000000000000000b522121b31a30a400c74351963e7de1000c1003aa33be45fe00c5ada3e23c36ffb00bf49e825bdcb6a400c3f31a19a9f9e8b00bd5a00c74343aa100c1e61e6f2487ce500bb18adb5a7a37e800bf411c45068e59600b5c867fddd51d8e00b7347314918720f00ad19e7bea554618⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨795,94266,0xc382a58b6752e8600bd3b3befa4b199a00c300e3313fe212100bb972fe8ec4f9ec00c129e3739dcd11d00b9abde0be2b41cd00bf1efd29e07657900b753bab38f89d1e00bb6b961151545d500b1ecba90f4b8ed100b35702834cd31d300a930f72b97a1942⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨476,99247,0xb716d735be616a700b71f67bc57c7ba400b72507b953be51400b361c8640006abb00b395f12173ef59100b3b3a956fc4d1ca80abfe2dd62528aaf00adff43eadb5406400af4f19569317f7300bf684ecc42956fb00b9ec825643f50bb00bdc6bc9541ca0dd00b92bef02c0abdff00bbf555291660ab800b728dcc73c4ce4f00b9cb48f6ab1d82b00b3c6853c8967f7200b715f6a20903c2800af7fbba7de0c46200af2cdd3ad3d8c2600a5c4acaf8d2f8d8⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨321,100100,0xb362ae5ae8ec50a00b36c6582b6872970000000000000000000afdc7d909d9f44e00b10dd2e0ef4df950000000000000000000a991321b2e764d600ab6841b5b339ddf00bbca428b7e7064700b7348518597586900bb1f3e204f908de00b575d962e1c47b400b93caedfac6300900b37328b64584adf00b727935b6d6966200b122d16f89d704a00b37ff4e6a1c3e1d00abf21b10e56151800ab8e99b724a6cc000a31b7a8524d3325⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨373,100204,0xafcfbabb19dbe6a000000000000000000000000000000000000ad4dac4ecd8a37d000000000000000000000000000000000000a75683ef11c4f1800b924486ad59307c00b38658dcd91faaf00b76e986a610fc2100b1d9de61bd9865300b595d893f89f94c00afd92d40b2b80e800b37d3d08a2b691900ad7077134992dee00afef3c73897af9c00a9183c0e02ef22c00a7f264493a92681009f4161eacdf3402⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨449,100518,0xb57a0701ee99de700aff3b46e858d15e00b3d823dfa06237e00af2dcc7023f47ab00b30330ecf33b23b00ad29a829b17be4300afdc7302eb141d600a9b9ef7fb20f0e200ad23c19ff5222d500a51c3c532bdf14a00a51f7d1c37a9197009b48a77d2e95784⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨309,101746,0xa9557be8ef125c000a9600455515eed900a966ef445b8375800a59ed7157c9b64a00a5dd552583b2df000a700784feaee8f7809f13c0477fda35500a11b7b81e543cb300a17378382c6a87700b1e98546099d44400ad3e7bedc85312a00b12d24c92e20aa300ab7a0836f504e4b00af431d6df2eb1d900a96ba5cad5b65c900ad1e80cc183bcca00a70bc47d673b04000a949cdfcbc6b43400a1a95187d8af27c00a157854862a76850097ecbbe277d168c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨286,102723,0xa5ad5d484e5f16900a5b9478447998dd0000000000000000000a3151801341de0500a33a90f9b7ea69f00000000000000000009bcda182a8666f1009d96f656d8c50f200af34017ac78b55600a98c3c512f1723600ad780193d7ddf3100a7d3305cb06b14b00ab92a7d4f34b80200a5c192c764eee6e00a96b87c24539d6100a3537d7bde0da5b00a5c5c3bb59b8c08009f17d669b82f68f009dda0dc5ed64b9d00954357d01c86a5f⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨346,102855,0xa31678a31728f9b0000000000000000000000000000000000009f84768c2e6399f000000000000000000000000000000000000998f696b07ccb6f00ab848fb90aedf2800a5f0286632bd16c00a9da9995df9ba1a00a5251b7f2ee0d1c00a7fede25382b91a00a31c385881aaf9e00a5d2081410c8e30009fad768e3ff067100a3262f86192bdfb009b40d51bbe3d91d009b2c5b8bf38bc940091770917c18b289⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103035,0xa7f188bcbd46d8600a33ac948867f53400a72f1fabcfd0abb00a172e44c453625a00a5449f770511f0f009f64bc5170f34a600a32355bb6874c25009d02f4dcd25028f009f5e6480d7f42c100974e0193b2ae5c100975f7d65e020321008d6b0b33c32e0ed⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103724,0x9b9e5761e1b85c1009baa6d32861aa7f009bb27dda9d12cfb0097fb6aa0b68f16f00992106e1a5fcc1a009934fe4433f218e00914bb2c02f37fce0093664a3f5a6d8c30093c6b4cef5f11b000a53b5125149f80e009f8dee166e5bbfd00a37cb9e639d8c10009dcf90c02932b0500a191b68e941645d009bb7d5225ca0e01009f5f65b46c175330099418a85fb2e64f009b946517e8ad70c009501edcdfd4ea070093897c4be31f335008b10722b733127e⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103977,0x97f666abdfeaedb0099022c5b6f4a4a800000000000000000009540659ed8f08b500956bd0283f3441200000000000000000008da0791819948b7008fbc646c21e53b000a17985a88cb5a9f009bdb2cc94982077009fc6ad4759082c2009b1466c7a246d52009de0e4cb8c8ced9009906f3b73f6c86a009bacf9571b1eeed0095883a77bfa42a10099078a6720a4d96009136aa28da99d66008f6819824673a51008317f1f2f4bb524⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103811,0x952a11e778c0a4d000000000000000000000000000000000000918b5540bb27f5400000000000000000000000000000000000089cf2bd222b88d5009db4a6cd912edc4009912a954933e3d5009d076d974187e23009740562af89db5d009b1734d65c44a6800953097e6974da390097f184b74b3b5020091ba5aef5e98bff009527aa079142c04008d0fe03a0d24e87008790929ac90e30e007b8bcb890cd0810⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104220,0x99f62aa03b844d500953b54ae68290a100992ca776180463100936c03a3dce76df009738bdea93c2cb40091500cb85ca43ce0095098d4c6ccf447008db7dce1f4c79640091116b845edafbc00871095f6d24ee70007f6fa3feae748da00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106213,0x8d2f96d2230b0c1008d3f20680bac326008d47ec873dd368f00890484066669afe00894f7308ed9739b0089745730b7fed4a007d50d182237de8b00819be0d8168cc07008319ecda308ad0d0097161c806d8734700915a8377a00072f0095446bab432840e008f832ae5da1e8ee009340e348e29d042008d4deb141444ef1008feeec28632c1b100898ba58d80163d5008b8dcdd4669706b008346d9011bb4d2b0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108933,0x89236563490f4d4008931379bb76f93b000000000000000000083e833113f3326400853c3487325f39f000000000000000000077fb696abd7ff03007da8b74de900e8b00931dc3993c46dff008d603f5e67182a30091442ff151d1f45008b7d83454851ed7008f35b3d0c207de200893a6362c8f6052008bd1f4d3a926217008568a616901c6ce008796b43c14cb99a007f5108fcef16cc40000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110838,0x8518ad77d4cdfcd0000000000000000000000000000000000008101b1ae3d88d6900000000000000000000000000000000000075059d14407f87d008f15af023e9c767008953bf308144a7b008d35981dce5a2a700876952f62495f40008b2270d1e24dd070085235a0447376cf0087b0c287ed69751008142d1f800d60bc008386546219fde630079fbbcff090c9d90000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112114,0x8b04d51726580f600853d8d180c7639d00891f1f5c101832800834ce206ca3c23c00870849156876d97008104fc6194f587400837bbee39c0cc44007d014c44640fbae007f36b503650cf57007138c0c74e9d7830000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 5653733175221777669282070147084636520306902691405638259313209155

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N65
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
