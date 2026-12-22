import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N33

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,33,28⟩
def factors := Factors.ofNum 5314 9934 5998

private def p28 : Recipe := ⟨0,65537,0xd185fdb2c82e01900d137fe28a024ce100d385fdb2c82e01900d337fe28a024ce100d585fdb2c82e01900d537fe28a024ce100d785fdb2c82e01900d737fe28a024ce100d985fdb2c82e01900d937fe28a024ce100db85fdb2c82e01900d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨484,65538,0xd7c14adadca009800d7c2ac2424cb91700d7c3942b640f27800d7f5dbac3a0391100d900719a7d95ffa00d9039602551c8fc00d728eb072f78e9a00d781e3ecd4cfd3200d7b22e1c99aa98400db283cf8d354c0300d71dc5efaa9ed5a00db7c74288a51bd200d76d9b18496a88600dbdcfd1c780f8d900d7c4323fb339a7300dd1e37b634b05b400d9059474c1b6a6f00dd33683e22ee91100d7cfbbdf7003fea00dba3b848522dcd800cfe16f883acc68a00d7c2d4049e6904800d7c4354de6948c600d7c51d5525d822700d7f7c04252403b000d90163e589b454900d904884d613ae4b00d72b1017579ec2d00d78408fcfcf5ac500d7b4532cc1d071700d988953130f17bb00d71eac863e8030100d9f89d1ff7f71ec00d76ecc2bc4305c600db3ca70551f508a00d7c5bb697502a2100db7c5bd0136f00300d90686bfcdd4fbf00db964cd77e9747400d7d1e0ef9829d7d00db00ab47b4a03ae00d100b633f4787a8⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨643,65538,0xd7b2831db6589e600d7b53dc2a84c1170000000000000000000d74c4f6fadb0e1100d758354d7d1b6550000000000000000000d33728254d1ce3b00d3e639d38ce31f400dbfffb13d22f25400d7cf34a68311e4800dd0676dcec350cd00d7d601b83415bf100dbfd27db14ebaf000d7b71b38a26483400dbbf0b935bd8e2900d75fdbf84e6e46500db2c88af3239aa200d532ba19ed2cacc00d50f79eb710547400cbd91d6f8b1118f0000000000000000000d7b5d8588de763700d7b895436104d900000000000000000000d74f36c3312273f00d75b26575f07c6c0000000000000000000d33d36dfdb6a2b700d3ecf1ad060398900db57e4cbd4a71b400d7d25f5df2b1ec500db615611cab2c4e00d7d95d285a87c6b00db577f3d4066d6900d7ba7445c95b9d000db2e915d7dd0b6a00d762d32bf3148ee00d9969adbae74fa100d53649c7168009500d35d9a0ff1961f400cb8e10ed01a04c6⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨365,72053,0xd5e8725e88c0398000000000000000000000000000000000000d51f0899c5d396f000000000000000000000000000000000000cfbfc77aa254a8c00dbb2ae2e895773e00d7772d4c45c0c3300db7f0df9b628f0400d744682174e6d6600db35bbc398a5e7b00d5ec6961c905c4a00d9b2dde6716dc8b00d52bc1ebcbd223d00d7b0e7579a7eaf300d15ffb0f56cfc7300d115faaddbd13ca00c754c0101c27c5a000000000000000000000000000000000000d5edeb7e2e24900000000000000000000000000000000000000d521f921321a637000000000000000000000000000000000000cfbb2c26bd7dbd100db26b6649361d8d00d77b3dfdb1998f500db04a72b9208cba00d747ff35f4069fd00d9a6f0591fce24f00d5f1e9ada5ab44700d92a62dedcc41f500d52ec8d8242a4e800d729dc448a2682b00d15e9ef77a1b46a00cf6dc80a3dd6e2b00c73c6cf5f1c5721⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨470,79396,0xd947bbe647c999200d594af719dace4400d90581566d2a0f300d5390c99282519000d77682166aa28df00d399c6c8f9256bd00d5c68f66c4712d900d19a6e47701575500d36faddb1ebe71b00cd40223cbc784db00cb36a4e663c06d500c305b8056411909⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨520,85156,0xd107b7f6dc4141600d10ef80326d126b00d113bb02f57dfba00cd76ead196335e800cdb0f468bb8bed300cdd2060fb9ebea840c5639b789ef3acb00c90992ad7f255e500c96cac3133749f100d79d13b68ec0b2000d34ec60d5c3608800d72fd7ee9b779bf00d1dd171811357db00d58929e95a0310f00d116f981f0db7df00d3a1bb5150fafb900cde7020f9265d4c00d1153708305b20200c9a9528bd2efd2600c77df845e2fd81600bf1e14112bb9b3700d10860004beaeaa00d10fa00c967acfd00d114630c6527a4d00cd7845aae9b3ba100cdb24f420f0c48a00cdd360e90d6c46040c56d98d3027f69900c90b2d4bce112ca00c96e46cf82606d500d71b531579f886f00d34f7604fcd45e400d5a323df01f1d7500d1de1a329d9eef900d5107972672f8bd00d117a18b608527200d3241e62e49c69200cde85ce8e5e630300cf8af443a3bbf2900c9aaed2a21dba0b00c70b4ea92e7f97200bf222728f849a27⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨611,89299,0xcd4ce5d7b5dc3df00cd55c31d034b8570000000000000000000c9d5da18f76274a00cb0d4ff2897a5ea0000000000000000000c3074abcdcecb2000c5450f1f2e9269700d52513e0430e77d00cfd2277b161bab700d39ac442c812eac00cf3bb65e6d9d3b200d1f8539ddf53f0200cd5bec3c767c3a200d101609ec25f9df00cb243234be53a8a00cd5cc461e53615b00c5e6ef0d1be307100c3b8386ae8a040300bb432e71a3d987d0000000000000000000cd4e904e311c78500cd57717644f436a0000000000000000000c9d8d23e32f5ab300cb0ed9ec748471c0000000000000000000c30d627c247402d00c54808fa98f853400d393626b878746300cfd42c6b7f484d200d31c5897094e2df00cf3d2170469b58300d15e982b6ed261b00cd5d9d3b73efeed00cf6879e63ae74c700cb25c5014450a7f00cbee0150448532b00c5ea3650449fd1200c33810c45a72bd400bb44657d68f9c62⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨650,91602,0xc99b3d0211da6d6000000000000000000000000000000000000c72c906da2e0d41000000000000000000000000000000000000bfa4dfd404dc44100d17a057f79b86a500cd2988b4a6e4f2400d10253eda3adb0300cb88bb85f81c83200cf34c8ecd58886000c9a4011e942525500cd32fa2fcde981b00c7513407b6afc5c00c990c1ac347cc0300c1c57a22dfaa19500bfead53ab97557c00b72ccbc3c7e99e8000000000000000000000000000000000000c99e530bcbafedd000000000000000000000000000000000000c72f343dc483c28000000000000000000000000000000000000bfad890629b142900d1049e6c95f5d5a00cd2b8abfd277d7500cf664ebef2cc29d00cb8b77f099b462c00cdae01120f31aa000c9a71f6b8044ba200cbae744d4cda3d200c753f529249f9b200c91bf5ccd72ee9500c1ca4d6b73662f300bf5dd889c09e47c00b72dc923cd1a110⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨707,93156,0xcd3eff891fcbfe100c96c965f1dba7de00cbae7d403e763b900c7d74b82a27194800c9f6de4fde60ddc00c5e64ec747131b600c7e0db780f6781b00c365b6dab6f435c00c51db7f401f27f300bd4a3d7aefd7bb700bb4f39da795a2d500b1b92288392400e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨520,95049,0xc1e36f69952ec6300c1f4a4cab7fe1dc00c1fff21e7c0942b00bf0c3b45d10a1f200bf3ed086b60980300bf5ba2d58da325840b5ae0fa9fdd121f00b91d7305b8f0eee00b983ad6fab2d28c00cb0fa849902532000c5a525e42e6581a00c96368ae76745d900c50845cefe1110600c78d362a93f2cdd00c303d2a9697241700c560bf58c99b2d000bf6decd8073f4f300c164dea9141e3c700b9c23df2818cf6c00b7a07f7b2b195b000af213f6a0eac4f100c1ebfe4e48364a600c1fd33af6b05a1f00c3044081978863600bf136bccd972d1c00bf46010dbe7232e00bf62d35c960bd8340b5f4b39789470e000b928caf9347856e00b98f056326b490a00cd4ebaec248cd4d00c5ab18309fb988900cbb5ed4c781501d00c50c204c4f8688300c9e96f6e16ac7d700c3081a1bc2f603800c7b2a5c5f6ea24500bf751d5f0fa801d00c3b7ba1b75ba01a00b9cd95e5fd145eb00bb00998a29f587100af38e512143c1eb⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨838,96687,0xbf0238edcebefa700bf0b1831aba7d070000000000000000000bb2902acf3a6a7700bb6041e3965668c0000000000000000000b33b6b3b623acb700b5660ae88543ae400c729d849ccec1c000c1ca72ad1e5601a00c57f33759897eb800c11ac1acbad08a000c3a5cfd57dc13df00bf11487b20b059e00c1786a3fe72112b00bb852b3ca20a99400bda621d2b16c14200b70798d60f8e32c00b3e582767f136ed00ab55feafdc1430d0000000000000000000bf0c1d3045ef72a00bf1515c928e32fc0000000000000000000bb39e914bf4089000bb71bbd9b5fa6860000000000000000000b3a06b501e04a2100b589b401e1dd22200c96eff716f702de00c1d84bde8bd617d00c7d82bf83635b1600c123d1b4fc2f22500c703dfa34f91e5f00bf1b5754d1ed3d200c3cfcf6b1d5ad0900bb9702d4fda316300c1041226863ece000b71a7f189b3311b00b72b1df8711a40f00aba68b3bbac11af⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨952,97271,0xbb1b4c2ef8b12c2000000000000000000000000000000000000b767151eb3433ce000000000000000000000000000000000000aff1e1d6ba4dd1700c33e401b932444400bde89ad50d86e7200c197add272bddd400bd2c624998ea04300bfc0c47fe3c25ba00bb22e3e72159c9c00bd94bab4c50f99000b79ddb5a9fd407400b9d6028a9e7cd1600b1f8b3b4d95d19000b110742b8d57bff00a7488a6103c1def000000000000000000000000000000000000bb2d45846400b29000000000000000000000000000000000000b78747e53e1c135000000000000000000000000000000000000b14b3f74a11590400c588241dfa1dfff00bf00779c1300ca300c3f6553dff41d2200bd3c842149efc8300c3147b0faa99e5e00bb350f31e74e91000bff2b2ce1d9068100b7bf542a6c0d91800bd219160d6d476300b321e484c36268400b34fb62469f8cfc00a7b662bfe4488ca⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1151,97399,0xc1a0e6708a5f0f600bb16f3ee3d8a1c500c10a9c9a462aee000b9589dd1ff3d10200bf2466554420b8300b74ff49124e8b4b00bd03f248fe2459f00b3d526f2d08ce9800b91e6f9d6c9f61900af011be97ecbd8800af40f69d50db68400a38765573e7342c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨667,118170,0xb542fff40870e9600b54ffac9446eb0800b5588120ba0c27d00b12ac0df789379800b162959be76682d00b182656a3e96d2d40a7bcbca47514f1d00ab1db2225fbb5b000ab84f3efd8f208c00bf7d3c7b62ef07d00b9bd96a6e753da400bd91b2449efd26900b7c0e2dbfa410ed00bb6705bd9b4e04b00b55e4ff14cfc76100b9028d03e60670c00b196952eaabbd0a00b3c2f216343664200abc425a4e487d1500a9d78b56bda90c3009fd75272fd6c8ee⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨293,115275,0xb14c6ea419b941600b158da6ad94199e0000000000000000000ad4af61305e7a0c00ad8827e9618ec5f0000000000000000000a52ff97455492d700a75b20628a804af00bb6ad273d7680aa00b5a5f6922ee90db00b987e774e8b34a900b3b48b86e9d794b00b769e27eb70e43b00b161886d2940cdf00b5129504097e9c100adb108b2e10b74900b10d13763e4db5c00a902be1c5c4de7c00a5ff1735ff4d958009d05b1eaff59167⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨319,113472,0xad687e5ba9e552e000000000000000000000000000000000000a98d88809b478bf000000000000000000000000000000000000a1cb09dc7ad6b7f00b76b1ddd692a37d00b1a63a53467d46800b58f1b6c2646c5200afbd7f5531f171200b37960ad94be0b200ad72aa48b51b94300b1267370796c66200a9ca4e0feb38ebe00ad29baf50acd98900a3de576098ffa3500a316e885597260f0097e328a7c298d6e⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨349,112641,0xb37b1191f25e14a00adb6cfcd6fcff8700b1a356d0c85c5d800abd1e3e766bb25c00af8de4200fc07ec00a98362487b6bdcd00ad324f708f4375100a5c4b09cbc15ac600a922299f1e07c38009f5783b83df9aba009f064a80c7d9753009367b4224a2b384⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨312,113372,0xa56a05d64ea6b6d00a577bb151feb3f000a580bbdac144a1f00a14bdc35f9b221100a18bdf94af3181500a1b058e17100ed14097a61bac299ef39009b2423c2b0d1548009b8e7a1f9ac5d0000af91ba9825d4edc00a9cbed022ef4e0200adb7d10f5e56b7900a7e1a973fe732cc00ab985e5e8b5429900a586de148a3e21a00a92c7d754ccab5200a1c77dff0c7079200a3f93fc1df7423a009bcf8e6fa6c59c80099ce784818f941f008fd4a85bb6c8416⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨263,114358,0xa17746b0dd32be100a184e098c90581e00000000000000000009d67e7651113400009dad35fb74e893400000000000000000009538a4bb3a49bfe0097679edb2723b3800aba17c43b036f6c00a5d8a9f84e5872800a9c5a9df537e9a100a3ebb3d6bd8933400a7a4268e7e07f6d00a18e5f910e8d5c000a53b1b6a79f15f6009ddb895da9c9aa000a127d1da052324400990b55b028b2a31009712c88fa937262008d0f4d29724ecc2⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨288,114570,0x9d93c425ebac44e00000000000000000000000000000000000099ac4d95f69fc5e00000000000000000000000000000000000091e1975b70755ed00a7b1b119bb1820800a1e78b103f17dc200a5d74c079818e51009ffc0e96bf9b7ae00a3b6ed8127dc0b7009d9f14e4a8bce3600a14e449ac3a64380099f05f14f356af6009d45c341552ccb30093f3a415509f47600933097d47fb8d470087fcb712385414f⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114671,0xa3c7d99ae5e2f15009dfcbe2bbf961b200a1eecdd2e006563009d08bf947fc1d5c009fcb6a3bcacc7610099addca78c81578009d58aa7bee2795b0095e6f922452158d00993db6b1d7ded85008f6b3befca05fd3008f15016686943de00836e8759fab2eeb⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115419,0x9593be03ebcd7670095a24e0602e4f4c0095ac05e8a157c83009173a8e4c4869340091b613c0ccdcf970091db9fd22af6b5f0087fcb02afb106af008b5073f2d8f5a2d008bb94e69c454e39009fdbf0f51be709f009b08dd1385ca34a009dff98ecba7bdf800991029acbad255f009bd270dfa9c60560095b27576d7f69fa009950f86e1951edc0091f33889cc494450095193d8e9149e62008bfbcf1f772a95c0089e1c8735e27d66007fff3f2caf19f85⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115837,0x91a39015ee586320091b23b0b05d3f9800000000000000000008d980c5d1b052f5008de1a6d5dd7b0bf0000000000000000000856f6910e84b4ea0087a956d5ce8d4d6009be38796feeb9cf00970cab373ea9090009b03766d9ea39010095140d467be21a90097dbb76675544070091bc5521f659e3300956204002aea565008f090448d6ef0c500914d7c0419c531c0089301048c1d0bcc00872ad6ffbf4ca8d007d33e74a11e90ad⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115312,0x8dbc515c00dfc0300000000000000000000000000000000000089d8e8ce52ff46a00000000000000000000000000000000000081d214b6ee446780097e6d36f9ae191600930e9b76d3932aa0097069d0230ca4a400911808a224778800093e6b8b8d53351a008dc86da7980fd63009171812bc473efa008b111333974ab25008d686e83830e72400851190c110f50aa0081ac3ee08334e6900731e30a8856b3a6⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114922,0x93e754782fd4244008f0ef21cc81c7020093076d8a820ea37008d18d73169460e1008fe7505e5c3e55f0089c61fe33537f57008d6b3578c80fc8b0085fab2eef9a3241008945c3f10b09e27007f17441026abeaf0077d0589d5f6e4d10069d601b6532e6a7⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,115845,0x857d343658ccfc5008592335e22c43ff00859e16cc53ff5df00812685fba75174700817cd7ce88ba8ee0081a756facf8029200755d62bc8b076190079a70cd9b9194a5007b215f901b9cd10008fe36985c663658008b0bd6711b5e362008f01d74c2a47455008910a343565094d008bcdeeab7ac47390085a63087a8a716600894128abba6e3890081c22feac6c4c060083d4977866f8b77007b4f658a93eeca0006de4e725155ea6e00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117450,0x8162021033b2c5c008173ed57bebeea200000000000000000007d0f5ac4699db2f007d61f32d44f6652000000000000000000071072c0fa4ebdae0075b43c741d54383008bcc49ddbad1fd90085fb077643867f10089e3c93f1a34d8d0083fbb7e23eaaf630087aa07151460b4700817fcdc254fe0640085273c9ab8a1a9b007d94da1bb664d91007fda35de4244fec007759f06ab3025c70000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,118466,0x7d4e6740f45cffc000000000000000000000000000000000000791b828df98555b0000000000000000000000000000000000006d0f5ff6f2665f90087aa23c4c12a5be0081d3a8fa2fd64dd0085bc3f91191cb0f007fd0755ff1596650083846d9b59cf9d3007d5bd1b2792e54700810d810eab9bd53007965acaa84b1c53007bc3b5e055f523f007304c15176d04cc0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119182,0x838416692f49c97007da8c84b8b6f8c9008191ae2ec3809a9007ba24d8ff508d91007f5acdef20e6ebe007932b6dcb41e134007bd2f7f77f1c8e5007519b5b8a42d3eb00776605cd9efd87c0069446c2389e53910000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 18507358559384716677333885563087091538067987481568601402240888

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N33
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
