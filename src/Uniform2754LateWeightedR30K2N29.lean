import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N29

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,29,30⟩
def factors := Factors.ofNum 5476 10506 6188

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d549f515adbeea800d549f515adbeea80000000000000000000d749f515adbeea800d749f515adbeea80000000000000000000d949f515adbeea800d949f515adbeea800d19c725b192ea5300d149f515adbeea800d39c725b192ea5300d349f515adbeea800d59c725b192ea5300d549f515adbeea800d79c725b192ea5300d749f515adbeea800d99c725b192ea5300d949f515adbeea800db9c725b192ea5300d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨688,65538,0xd5bee7174cf2551000000000000000000000000000000000000d72254699e9af30000000000000000000000000000000000000d74e58ae354aca000d9040881e401fd200d3f98a0644ac5da00d95b14182d4a14100d551833e5926e8100d9ce8cdacf30e7d00d5bf68cd2a2878400db32fe5540de43c00d723f7413438c7100db8e11a409e75b400d75a78af61645a300db9a2134cfc7da200cf97692c5a4aa6a000000000000000000000000000000000000d91c936fa279a5e000000000000000000000000000000000000d971942012a8ed8000000000000000000000000000000000000d9a8f8dc9cb678b00d76bd53433fdeb600d74219585bcdc7200d7e595619f954e900d7adf96c8815e9700d9436c4af031d3400d91ce69c689ae4d00d9acb5735d3195a00d973ad472db9e6900db14026cdbc271700d9b885a81d9501600db0866876ffaeca00d1b625a4dd904c6⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨971,65538,0xd986db7109d230100d94383ed865658300d9a74fd1f80018300d95b4a24078485a00d9b6d9377013e5c00d95ce58836a060200d9a1e76d70c2c5d00d932d97acda72e300d93412be977731e00d724eafdc98c13000d31578e87e638b400cd9d29071ed3201⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨453,69837,0xd79e635bd42a8dd00d7a48fa808f96e700d7a89d8cfae5df400d5ccee93e0bceb200d5f8528720df18200d70885d7d97b96900cf20eea2a51171c00d1de98b202a52b600d349f91a12717ca00dd5ae893ad7673700d92e838469860e600dd3bb4fdc71661e00d90e856f29ed9f300dd088f7438e2d7a00d7ab60a9411f7e600db81aa2a321d42800d7105df8bf6e46e00d99230c99bf645200d38177802654d7700d1b2e5427d1a26100c7fb5476cb556de00d79f8d9ac345ae800d7a5b9e6f8148f200d7a9c7cbea00ffe00d5cea46cd3290a300d5fa0860134b37500d70960c452b1a6138cf2b5f973a1323800d1e22cf72c0999800d34bc33ca723b3c00dbf070bf1269d0700d92f3f3a09ad1d800dbc552baa5d831000d90f33fd7bf02c500db7d2a643406f3e00d7ac8ae8303a9f000db173c22cebba1700d71138e538a456800d9248eb2803141100d38341a2bb070e900d127d0142ee5a0200c905e1395d95897⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨654,77746,0xd56ce52e9df444b00d572dd332f907010000000000000000000d35c9185770f71500d37d8470ffc8c520000000000000000000cb92fd9033285f800cf17ffc4af9887100db9e32c4775656d00d75b904d24595ab00db5075dcf72d24900d713bda037c026900d9ee75944c10cb700d576fb760fee76900d93777aee190e7100d393387c08ad61e00d7111426857f19e00cfab6a4d478568600cd5e38cfad3868b00c50b91a43459ec20000000000000000000d56f1f94fc848a500d5751b0c5c2b80d0000000000000000000d35f41c47634e4c00d380463d1bae77b0000000000000000000cba2f97dc796d5900cf1c072168bc8d000db2a8d591bbf92800d75d61b8923f4d800d9e726ce52b67f100d715411d4d2d6b500d9673388058380700d5793ba8af7d5f100d7c6f70bfb74c0500d396056b4f9230400d590fa65cf84b8600cfafc806d20e45b00cd0095f6f6ba77f00c50b235995d17c8⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨694,83291,0xd30fa03f59f4844000000000000000000000000000000000000cfda3bdd3b90a3d000000000000000000000000000000000000c93d776c718456e00d976063215fcb2600d531c41c20238c900d91a7ed7a3785ed00d3c11a8f53d565000d77c5a58a68360d00d313af99d0aa26b00d5aebda8635c0c900d101cfa74580d0c00d3420d5b90e127e00cb7bf867d7f122700c979d9cd73659c300bfcdf9392f7edae000000000000000000000000000000000000d3124b432085e13000000000000000000000000000000000000cfdfe10f442cd58000000000000000000000000000000000000c9491451081e73800d90ee4195294aaa00d53459f3d2471d300d79b3fdf546c51900d3c519fd13004ef00d715e91930ac17a00d3165fcb374286200d53cbd11c5c456200d104ba0ee8da18c00d1dd546e2458f8d00cb829126077c83500c91918eeb1d145500bfd59372eed1cd1⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨768,87604,0xd59ac2afdce158f00d1ca66c1d18136200d5272d559831f7500d13d03a7f15bf8200d373007e14e2ce000cf63fbc8da77a3800d17e25855efaf6100cd1e7f514be98d600cddf81ac3267ec600c5f561c672ad75100c502380edb7417b00bb3592a4fec4400⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨651,91599,0xcb73d1d2744208000cb806a9ddf8784300cb88b091ce2bce200c7a19ca57ef3cb100c7f2a30c5a653ad00c91066e4955c10f00bf289954d8aacd100c1a8f3a362ed9c300c322143aa7370a800d37946bc848d71100cf28f8288dbcdae00d3002efdb67743700cd839f6adacb4ef00d12a44d1b04b0d900cb8e5384433b5d600cf120b28433c60b00c91f0cc434b75e500cb13437ad36776600c35192a32af2d9300c1199e3519d132d00b788f71a25438d500cb76f44b6b99ce700cb838d16d6df4a900cb8bd30ac58394900c7a7143ffa1f49500c7f81aa6d590b9100c91322b1d2f1d0138bf41cd1ecaae3c200c1b13c56d32e6d700c32638945f5773200d37e544d349da3500cf2af51d5f1a19d00d3055ca49fa6cc800cd8651949d1756700d1321be2c89aaa300cb9175fd3a9323c00cf1cc3ebb1118c100c921c891724d1d800cb283eb7096f0d400c355b6fce31341d00c12a31dda05a4a400b7935c183ec4a46⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨678,94892,0xc78e59541a62f6200c79bc0b77676fbf0000000000000000000c3c3474baa903ec00c50d677a1775c9a0000000000000000000bbb1766941b220e00bf05330e0c0c43900cfb8a34cc2a8aa800cb55d0c6e6f874f00cf20854f503cdee00c9ad33e61d8004900cd42cf526b30cdf00c7a51881557353400cb220953b94199b00c52aa91d6b94d3600c73f7f0afe1aa0200bf84cf958f06ea000bd4c57b36e0bac500b3c7c6234db36dd0000000000000000000c795617d3b3006d00c7a2db6f3689a2e0000000000000000000c3ceb244544d39500c5135510e756b680000000000000000000bbe154bdb358c8100bf0f9c26764383000cfbfa8ff146924c00cb5ab390856f05c00cf272c026e5860200c9b3ac1f544dbcf00cd4c08e28a0b61f00c7ac3fdda6b0a8100cb2d5804285474a00c530ba4e25baa2600c752d5907a5788000bf900090ade49b600bd5e70dd0c6a83d00b3dc1bd68713ca4⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨705,96625,0xc3afb3354a65f41000000000000000000000000000000000000c10b94abf7fa1ec000000000000000000000000000000000000b952e15c21c76e600cbe1bb7a5e5423600c772dc41aab89db00cb362f1c024204400c5ca0e697fbee0300c9562e51cbfc58400c3bb4cf18f0c90200c732d9651d1023200c1367b125bab70900c35cd6f61a1466200bb6a4e8e28ea39100b96e6abca5af08b00afaa14dc3ef19fa000000000000000000000000000000000000c3c3d4daef60fa9000000000000000000000000000000000000c11ca9d06368592000000000000000000000000000000000000b996faf4fc6f90e00cfad563e4721acc00c7810f6d8f7cf9700cf14726c4e6326000c5dc8423534be1100cd30f6b816749e100c3cf9252d80d34b00cb11799005aee9e00c14802d80e60c4c00c736e5f4c5ae3e200bb8cdb434f211d700bd469050b109c7100affdcd33e9d2ee2⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1691,97420,0xcbc84b9235fe90900c3a2e7a36fefa2b00cb235a0596d237500c30198ef7a5965400c93de47cef5280b00bff096525647ac200c7174af5bdb1b5700bd5113fecb5864400c32be25ef88dfe600b749db951679c4700b92bff820f3411600abd44366485b65c⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨997,120742,0xbdf1d5529c7f92b00bf0369f9445c95300bf0a4eec702e26600b9b087dcf34573500bb02dcb0480f91e00bb1b221205aaf4438b125db5834d4dbd00b378c5651c5397800b500a43caffecbd00c93d1e90f1e3cbf00c36ed8db886054000c74688a628719cf00c1685360633872100c51b2c2b560618500bf0f015f438a14d00c187cba62cc0cf500bb2a88dc14729c500bd3dee4b29786e800b52a6a304f29d9f00b329908531a96ef00a915a50d5c02be5⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨293,117593,0xb9ebecc8b84ef6b00b9ff724e8e15ffa0000000000000000000b5caddb042bc39500b7132fb08df858d0000000000000000000ad7cb8cac9b212200afc0d3f3f5dfd1400c5233076f8ada9100bf4ce08fe0c82fe00c333b09186888dd00bd501967c3994fc00c113ee822ddc6fc00bb068c8c58f10c200bd92d6e476186e800b731c7e29da97ac00b9731af27a9b72e00b150f020d55e47900af30074d21b217600a52a25479d2ffbc⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨326,115686,0xb700cf732aa2379000000000000000000000000000000000000b30b826baf0ebf6000000000000000000000000000000000000ab182ae27df00ae00c11742efb7cd94400bb3f4933aaf985100bf2c77cbbc468ec00b9490f5ae39a69f00bd144a42d75a20d00b7089017efde23700b9a020230d7b23600b33807ad104cb6f00b59012eb8414fb000ad2fd65824aabc900ab41b92b43d4ee800a10ba5e0cdc33aa⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨360,114736,0xbd17dac8bfdf76100b73e9e300e4100500bb2f699f1965e3100b54ae906c6529a300b9188ed4cc068b600b30a95b8abe7f3500b5a243af72194c700af29699a5ac97c100b17aec5972ef50500a79bcbb336fadf600a7251d4526eea3b009b6c04fef4a2b1b⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨323,115355,0xade02370f7326c600adf30155daa463c00adff6578bee6dd100a9a3cf10653cd7000a9f7ebb976ac09e00ab13ec5ecc52fee389fcc5efeb52e90600a354dd9d3bba95200a3d4570761d738100b91d9906b194e5b00b341a2ebb23098200b732cbef2d236a200b149e87c8edf5e100b515f85a31c440500af03eb503d7728200b18c530d9405a0a00ab23211bf1835c700ad3c2c6dd8e254700a5112d799ff257e00a1e50b18194a9f60097dc6f84bf63696⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨268,116253,0xa9e22761d8caaaf00a9f47457dca08d50000000000000000000a5b75e8aee81b0e00a7089139e05217f00000000000000000009d4d0060a28e18f009f998774316a59900b51eba0e0d8378c00af3f5d272a9b2aa00b332057fef4b51600ad45c3b6be6c5fa00b114ee2dd0dd88300ab009e88293723800ad931fb34cb3ee700a72696e8f92111a00a9687542aa719eb00a134ce490b6e1c6009f1c52f76f6019000950eda719e64c9e⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨296,116415,0xa5f7346dc063a14000000000000000000000000000000000000a1fc9b3f8fd085800000000000000000000000000000000000099f8f62cfcf000300b1204152848a09700ab3ed38cf71dc6900af33cec0e22ff2c00a945f0aa7aaf4b000ad1842c65502d5a00a7030912605a13c00a99e9ceccb6acb900a329b3e5bfa9e7e00a582962a2e1d6a9009d170914a708246009b340797c01d6ce008feb92a3edd3254⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨329,116500,0xad2580775fc991300a7423ecdca1d11000ab391a13c22ea8d00a549184c329a47700a91c46dfc1157ec00a303e89bbb668a100a59e4c1edac23ad009f19ee70f51b94500a16d1b54cf01df3009777c6e94448925009719c7a0a8839da008b4d52449b4ca26⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨286,117556,0x9dd18a7063261a2009de3ef6024d6b57009df0041205ca01600998cd0ef16ac60c0099dc8cc35236285009b04fd9284f52db388fb140040039ac800933a36b8240290a0093ae89c6015e8de00a92bea640d69e0000a34575c098ee9e600a73bf9b4c0013e200a1473b8491d4a9000a51856b77d9e894009df83f1a49519c100a18673b9d7e7740009b1367af16509b2009d2f4236adb77d20093f5bacd6ce45070091d2e516712eaf30087bac06bac431e6⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨233,118567,0x99d1d08997f0e6b0099e398efc65cd670000000000000000000959ebe2afa9de3b0095f3be81341abcd00000000000000000008d3c2580d8b5d21008f7c606752dc2d500a52bc6f74d0d8dc009f41e8c9c305f8300a3399f7d19484d5009d41c0e62fb8f9c00a115ede452175000099f0055164fcfbf009d8bc99d4e4c8ee0097164d73089f923009959c27012bb46b00911d6d6ae82a91e008f12fc070aed10f0083faf8a5b6a0297⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨263,118684,0x95e51c244dde38200000000000000000000000000000000000091e0872262b5a6d00000000000000000000000000000000000089e08a102dfa77b00a12bba8b52c6544009b3feeed7e6a033009f39e95bb31ef98009940b8d7eb495f2009d182f45472617b0095f3834c145d227009996411e09ebeb800931953aee01b7370095738f1f7a84982008d04719aca93063008b2adbf10b59066007fd02256be0827a⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,118664,0x9d2fb894a2bb36e00974230245e4366a009b3e1c07baf970a009543076ed1abf8d00991b8d80b0b0f4b0091f4e84e31739e0009595f71ce9039ea008f0b321163d23a0009160a6014bf217600876627de5309177008709664d88ee953007b3b76cabeaa008⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,119333,0x8dc7315c938ebb6008dd829845cd5f83008de37c968541d6700898a4770189a8af0089d329ea24a510f0089fc5defe621971007fde6d407559468008345f62c30433ba0083ad5959fd7af3d009932b5631ba12bc0093449793589f6bf00973e6636e8bce6e00914195180fd1319009516f13c986a8da008deafc718bd973a009180954c25507f7008b0b216d9e6c663008d2c4d76a30d6d10083eeec09c15cc990081b9aaa685896e50077b467f13d3f7b6⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,119684,0x89cb91c1023ce7f0089dc51d9e41eeca000000000000000000085a37aae57ae71a0085f336f51df8c6200000000000000000007d50bcfc691f95e007f94f8eda46c8b700952e06bb5041e39008f3f3b510f0980a00933946a178b43c5008d3c85d8ba878ef0091143fabfa7fd710089e7dd6ffd4768c008d88f42b953f935008713d41c9064bc600895bdd7d73039f8008124141160c403f007f0d341b7a2976500750353d241b04f2⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,119093,0x85daa77a100795900000000000000000000000000000000000081dc11321a9a8d900000000000000000000000000000000000079a48c00dfcb888009127b3a101079d9008b38b988bee9091008f347f08a08effa00893879f1289f04f008d1336e9b616d760085e831cabeed1bb008990006f3ce3ffa0083152a00521fa7f008570ff472b63702007d01deb8169a3a1007976a98d1fea16a0069a761c4c9e88a5⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,118630,0x8d20cba072605910087318bd9aab09a7008b2e1a44a6f8f28008532088ae1f63f800890d4f1481904630081db0b7366ffa73008580fd6bc69e18a007df7078a2ca48dd0081480695b53f0d40075f5d3ae32e135f006f6965b71b5ef2500613d8e21fdd9caf⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,119494,0x7d861ed6feb5e94007d9c159cd907ca4007da8853eb32be5800791e5c4b73677d00079740e161ae5b7100799e3e78f4a2ed6006d39055ff1ef28d00717be071ff15b9f007303e20e9dacd390089180962d2c08ce008327584e419a3190087214ed721accb9008122c9fae8c49da0083f41ac3081193b007db0fe81e12392b00814dd7659de90d20079b8e5a2d991964007bccd32721a300b00732d3bdf20b7a83006557085fa2eb95a00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,121038,0x79644bfec4db765007976d0d666df846000000000000000000075029aa4317c6b100755418d829d710c000000000000000000067d78fb5dbe37a1006d87b78f02f05810085055c9d198e796007f121e87c2c9cf000830a53331ac8701007d09d25aabe817b007fc53f2ceaf57d700798315f5ee66618007d2e25d4f2c27910075864fdc2bf3fba0077cc8963fea0086006f36af27e8ae3460000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122003,0x754b8ba610aeb90000000000000000000000000000000000000710abd9d45f0d6000000000000000000000000000000000000063e64264d876b2d007fdb717253629390079f0ed009843aff007de0dbfa236725c0077de496d6a81e38007b969808b37d2340075593d87949357c00790fadbee73cfee0071536edef7402cf0073b29225c9a675b0069d449e9021f4ab0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,122685,0x7ba9fa933b0a4490075bc245086cb34d0079abf8553d797fc0073a81e3482ae9b7007765a1ad106874f00712c08074f0dd480073d081d154b595e006d075d98a057acb006f5666f0287883e006122a7ec0cd42420000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 837229556125285380590813384962474855609526299829181824352097

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N29
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
