import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N63

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,63,30⟩
def factors := Factors.ofNum 4272 5185 4438

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d345afa23d4f15e00d345afa23d4f15e0000000000000000000d545afa23d4f15e00d545afa23d4f15e0000000000000000000d745afa23d4f15e00d745afa23d4f15e00cf971b8acca2db600cf45afa23d4f15e00d1971b8acca2db600d145afa23d4f15e00d3971b8acca2db600d345afa23d4f15e00d5971b8acca2db600d545afa23d4f15e00d7971b8acca2db600d745afa23d4f15e00d9971b8acca2db600d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨51,65538,0xd5d26cd4df4f336000000000000000000000000000000000000d72fdffb32f9050000000000000000000000000000000000000d762a60ea054a0f00d90f4017c2092db00d507984954910cb00d96a0e4ffb77cdc00d55ffaf52eb179d00d9e2bee6886513500d5d2ee8abc8556800db40fa6815d11e600d73182d2c896d9200dba2ec87f1f245b00d76ec60fcc6e31100dbbf1367b0e54ca00d1ee5d997d14a5e000000000000000000000000000000000000d722acc446a7e26000000000000000000000000000000000000d77a826475b9e81000000000000000000000000000000000000d7b89872786b6ee00d5769da9ad23d9400d548bccc7ba385000d5f3fb1cf7b960100d5b6dcaa63c9e5900d74d2e4755e887000d722fedd6a530e600d7ba78a449e29c900d77c94977c8f02600d91ed61e4e1f15c00d7c7f1b5f44e8ae00d91e7cf81566b1e00d30baf906d007ea⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨147,65538,0xd79fa3fde70659900d7570566e2db5ad00d7c45224d07793c00d7725b727fb3ed100d7d956a023ded8a00d778891b97494bc00d7cc056aff2f5bb00d754d235816756100d7693d83863eddd00d5786e88251029600d372dc0ae5e7d6c00cf86a12bff04577⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,68980,0xd5efe1f771115d300d5f68b73de9a37f00d5faeb912b7a81f00d52da73e2da7c5b00d545c01a908100a00d5537b095a94aad00cf720b06b06780900d18fb7fb7f95f6800d3021f765d5733200db87550f8293fc600d75689454b76c8400db69ee2bd2f5f1d00d738073629a63eb00db376d4b142c9a400d5fde6b18c320ed00d9dc1380fc2c7a800d55c317ca137ff600d914c499d8ac63a00d325c7dad70617e00d3781f477c2190700c987f366c6d9c7900d5ecb9453521d2000d5f362c1a2aaacd00d5f7c2deef8af6c00d52b41cd10da9cb00d5435aa973b3d7a00d55115983dc781d00cf66defe10bcade00d18a21f72fc08d300d1fea8e86ad8fcf00d91425d1da24fcd00d7548d56c25cb1400d90027aea85094e00d73631584ed806e00d7ba083b2d4ba2300d5fabdff504283a00d75326db1aabc3200d559cc0b846ad6600d58ab89f3c2469f00d322fcd8af1b63200cfefb5e388c421a00c96ff2d4bf42f82⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨620,76157,0xd3ed5924b40691000d3f45a4369a4ace0000000000000000000d304fa762a557e100d3191b854c155e20000000000000000000cd0d1da24fa14d200cf07ef7c361cfc800db009aa99d2327c00d5b1c4b46e4cc0d00d9ab9f6f3c7353600d5622137377bddf00d9464a65bc67cc000d3f92e2f65d82bd00d7b38371cf604dd00d3265281d904c4400d5a786da86ad04200cf6f59225f28cf200cf06c2bba3a4b8f00c5d365328d5ae790000000000000000000d3e624ea657a1d500d3ed1caf5f669330000000000000000000d1ffc7525f45e7f00d313ec21498ace50000000000000000000cbf0631ef290f1500cdf93a6d65385b200d76c9860c2bd89a00d5ac6f897c1bc2900d730f2f4fa5659800d55d8fb51e428c000d5d2b7391743bf200d3f1ea3c85ffee600d538d1e5ef3391300d32113833cb1c8600d3310dcd4b822c500cf638013c548acb00cb6d2db7da2469700c579159a2f19ec6⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨490,81353,0xd19bfe0fd18a1cf000000000000000000000000000000000000cf8ca6262c0d9d1000000000000000000000000000000000000c9c3908d788666000d9020ca9554d90700d3a9b932e61429100d791295a69dbd5600d342d2d6444370d00d719470274838e100d1a1451c7d7188000d551e38bd02881300cfa860a63f1fb0000d3193aeada7752700cb8d1f164e5f57c00cb3ea500f6f886300c1d483b7c4e3153000000000000000000000000000000000000d190e736c15c60a000000000000000000000000000000000000cf7de706bd072ec000000000000000000000000000000000000c98efd736e84b4800d5704ee9001453100d3a0c9d5400eb2400d51f90aa1f4f50600d33b7431047c1ac00d3949c04f31d33700d1961de0de8f9d000d1e8b35369d34bf00cf994d98313057600cf98e0835f00aa900cb6fe437738c73e00c7bf4756bf12d6800c17645a54f6ba4f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨429,85575,0xd3375937a12a10700d154206e64bea3800d1cd0456b5f2c2c00cfe49960def1e8900d12eba0c2bfa5e300cf1da88c67846d000cf4da10a2386d1a00cbf62dafc241ace00cbe2310cbad27dd00c73dacaaa142d2100c3fcd472ba10def00bd3b29b8b2d8ca9⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨295,89388,0xcb516ca65ab7cfd00cb5b886180c87c000cb622bedb958ad200c7b893304be889400c7ff960b615f7d900c914060de2955c97cbffc96136288b6d00c32b7957d83232500c38dcff83380b0a00d332a89bc8c3ec400cde762e7a3899ec00d1acc68376a344a00cd48e5fe0d0fa6100d1050889d63d1e900cb66b1d1b095aa900cf024b639fbb3ad00c920dc7b742a2fc00cb37e36bf9ebca000c3c9ff0ce776df700c3156234be71ee300b9ce16c73c1ce0300cb52418396b5de100cb5c5d3ebcc68a300cb6300caf556bb600c7ba20ab880dc0000c90091c34ec25a200c914cccb80a7f7e7cc10306b0585a8e900c32d0834ed2878800c38f5ed54876f6d00d18a58bef3f35f100cde86755fe776c600d1155e1cb9af7c500cd499835e73e19000cf5374e02b0a00800cb6786aeec93b8c00cd535040db3a62400c921a339123ccb000c9a32e87b84dace00c3cb8de9fc6d25b00c170f1d146c603e00b9d2b25a5b11dbc⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨406,92199,0xc79c5cef57d762500c7a805abe6ac90c0000000000000000000c5170a91beabd9000c5406300973e7b30000000000000000000bdb121bd750fc4300bf9f1fb4c102e9d00cf8f165b740e25100cb392ec38acba8a00cf0e9887661b15000c9997fcac395b2300cd3faa94b1c148700c7b0227d7d0374a00cb3917e26a506d600c55bec9e5a81c6000c798c2d5f97270400c12343e0846944200bf856400934410200b73634f9ba020b00000000000000000000c79e1de4f7963c300c7a9cb8dad55e950000000000000000000c5183b19cf0bdab00c541a37789a9cae0000000000000000000bdae08f0fc5020e00bfa01902c0927ea00cf012a0792c4e8500cb3a7ed9bbf6fc600cd5ee31c2cbf5ff00c99b33b453b166300cba05cb25fb39db00c7b1ebb9cc27e8000c99b003b66e25f200c55d37319d05fe800c70fb3467b29d2a00c123e61fc14b20100bf04dbb866272b800b72436ad1d3e4c9⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨464,93392,0xc3ff90e6b86dd2c000000000000000000000000000000000000c176d235f4c11c8000000000000000000000000000000000000bb73b2b14dad13c00cbecddddcf6504e00c780bc0b6dbbe1500cb4a87ccf43247c00c5f2047d70f21b900c983b02508debdd00c50558dd5cea02500c77ca128aca686e00c1a2b366b946a6700c3f93a820635b4600bd3e4685156379700bbe3e0aa2e2796f00b3646ac799834f0000000000000000000000000000000000000c5064ae7e8b30bb000000000000000000000000000000000000c1820f3da4639a7000000000000000000000000000000000000bb86f790b18221600cf17315e19ef75400c789d7c823d4cd800cd76782a6b0896e00c5fdca5993a4c4f00cbb739a7753499f00c50bdfd5963aa9400c9af3a751cda0a000c1ae0b5cec9812700c71e32088f8c84000bd492fdc32bfc9c00bf1219cfe6cd25100b35b7da37afdb52⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨967,93829,0xcb52db09b584ca500c3e6ecb20262b9400c9c43e43af3197700c339fbd653b6a9b00c9074c561fd399d00c147c7f60f19c7100c5fca18cdb78fc100bdfe12fe5f2476000c341facc6c46a7400b956ac07b5f6bf800bb33e332853cfca00afa39ea333c4b15⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨593,99502,0xbda1215bdc1e80d00bdae4a1e2a37b2e00bdb6ee9f5505f5500bb00d6e654c89d500bb2811b0bd10d2800bb3e6bef7c228f900b361ede54dda5e100b566e6b90e60e6100b5d58928d7f61dc00c711c666a4b2adb00c177806dcaaac8700c55824f8b16bf7100bfc6e97ee85ec8b00c3783e0a391bf5400bdbcd1fca7658c600c153402ff74f6ef00bb4c9b11298428700bd8c8e10a60e0df00b70c9f5cfe10a2d00b59a61a902a05c700ad38ef1be5321b4⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨319,100626,0xbb0302490eefb2500bb0a578f1ecc2730000000000000000000b752c89617ece4c00b7818b29df14aa00000000000000000000b1152443bbc921f00b1f6086b8fc716c00c356a4931bd204400bdcd1df75af6bf200c1aabb57acfae3c00bd1535beafcd8b200bfd194e82c516f400bb0f72bdf184c5e00bdabd980165d84f00b7a0a751107ff2c00bb0f396ed74111500b35b41f6b7a47c800b31214e884fd85700a97c724a0834202⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨377,100785,0xb74bde038e057ba000000000000000000000000000000000000b3d465af5dbfced000000000000000000000000000000000000add3d81a4aeced200bfab4c3fe4d0a4700bb1d2053c29442c00bf0a2b002cabb1d00b9577c8dcb3482000bd23dca6a8338ed00b752dc651f594d900bb0ec86073c543c00b5039a0e756b38400b759eeafa7e5d7200af82e9e7332ad2e00af4dc247cc2ff0b00a5a9a11e0ae57c1⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨456,101022,0xbd0e70ae9f7754c00b7654e6f8dcb64a00bb4fdb1aa95d22700b5acdc82ad198c100b96de96cb1668c300b3a2e1049810f6200b74d0b491f448c500b132ac530baa4a300b392534079153d700ab8043ac12d0ba500ab7a724da944fe100a1a7aa653099ed1⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨317,102161,0xafd7f56d1a17aec00afe6c7fadeb847700aff0842264d9f9800ad1a3beff0e059d00ad45998091e249d00ad5e4f05c165d987ca567c58da3f9f1a00a7780a2d25118cb00a7eefdd2f4cbd9300b957844d2299a3d00b3bed5af7af782e00b7a4a679c0f33ad00b307c61b92a747500b5c04f02cbed82900aff72605bf0d4f500b389d4ca1b4dda800ad6dfcf8874258f00afbdebfd8ddfec000a91be53e313d0a200a7ba550dd510843009f359d9895e57d6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨290,103096,0xad23ee1fa93a1c600ad2c36e82652bc20000000000000000000a9729c06ab9995600a9a62a139e9db190000000000000000000a329995d80459eb00a5090f1b9096cbc00b5a8f55b1cc3f8100b1113fb4fde0d7d00b5024526417b53300af409847e6ed42b00b312d38f884c04500ad31fb8e7c5e02b00afebd0750a8e56d00a9c877f15fd742700ad2e3bd92372ce400a56f9b916bacc6500a52c31efbefaa59009b901789cb77810⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨353,103220,0xa974ae0779caa5c000000000000000000000000000000000000a5ffbf76edcfc7a0000000000000000000000000000000000009ff9b472d41387200b307b0768724ea100ad50920933f103900b140b47022ac25000ab8bb933bdf517700af57096ff6d1a6600a97c91ec1c9891300ad361fca88fe19f00a71bced237d340a00a981898149f75b400a19c13493d7d90700a171f497fa1e3ad0097c66b0f0e6a1fc⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨426,103413,0xaf4c444bc9b2f8e00a9a4306230579cb00ad9314e237e924400a7ec93b44b8a28900abacd2a59c1da2c00a5d5a8294cf1bb500a97d15afd9a377100a34fbd2dd89fc1b00a5c23be6a959e26009da19f014321a9b009da8c701be732b50093cf768304e5885⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨290,104468,0xa30946ca7906a6600a311960fe08e54000a3170b315e050f3009f38577685ab45d009f67d13605ee001009f82de40382266d7c979113718d534b500999d29238c23749009b0f3819472d8d300aba4c65a227ed0400a706402e14ba5db00a9f7fbcc094d14300a52edc3e309557c00a906ca071c0824900a31ac30c786000300a5c4814e0b634c4009f9408a1ffe5e8500a1f94d7554bb255009b36c7530bef09b0099fc17fac28de240091574a4e3946dba⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨268,105262,0x9f4a3078ad6c71c009f537e6efb1e99300000000000000000009b9dda884a75aff009bd690625ace0c30000000000000000000954f6a68216657a0097262938b6a76ab00a904424c9b4790700a3412518d8b417c00a735f6a6fc5031200a1714707b4a02ec00a5437d11027c7a3009f59f8dfe23d90600a31c6c32e6e3b5e009bfc4a4f5ab3686009f590e23372c4a000979608a0ced418700975bae6178edfed008dc0266b0097696⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨330,105247,0x9ba89a7001907f9000000000000000000000000000000000000991ff9e45e43ac0000000000000000000000000000000000000931e86ce825951a00a544033c1e915cb009f8d414944bdf4c00a382a8c64b82c32009dca6f4b1fc5b6800a196410ecf7d64b009bb18064101370e009f69665fc2056b700993edc5a2c143b4009bbbd0dbfedecec0093ccd0b16bf90a10093aff66837a121e008b016dbb34d0bb7⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105342,0xa19a53dedfce5ea009bf2e8721d1b4c3009fe8e279a5ff504009b1f4d9a2ad8820009dff6a478f089c100990da78acaa9d55009bbfbaf77ed894700957cf4d9ced5cd9009905c89a4e66ded008fdb6b489c68da0008ff4975850ca1d30085eb7eefe832041⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106013,0x953651c81b53c9000953f746110708da0095458d0aa33a7bd009171ac58f9547eb0091a5a19761a4d940091c3010f2f293ab0089cee8b0a22b5d9008bf95f2ef982cec008d414df99173c1f009f01a178010236700993872fe2937517009d3040002a68255009763e22eade1322009b39a46af0282e1009549968fa2704a600990bac1a8a7eecd0091d576ade9a260d00952b787681b38fa008d6cd35f6556605008d1511e05438a9600836ea5ae198eb0d⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106254,0x9186838753772b2009190fd9fac9f27900000000000000000008df115cb8a8508b008f185789d5242f70000000000000000000878aa6f46df2d6300896cbcde8dc0c87009b3b8d2aad6253700957e542fb3319ba009974a00661755990093b4293681c6ee5009782dcd3302f1d10091982c2b78f717b00955369f93716642008f2d286171962fd00919e80f005ceda10089ea3eae95941e6008983032043fadd2007fea44e1cae1848⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105668,0x8de7bebd8e0404f0000000000000000000000000000000000008b49d0461b6dd760000000000000000000000000000000000008517355d4b7bd8c00977ad35adbee9e40091cb4e31659f4830095c1ba39987794e009107bd9ed51be910093d6d754061e7c5008df1bd8e778836e0091a1804f16ffcde008b6ceb47cf16e1d008dfd256a169c7a20085fd8175eec72910085512154127bdf90077ee34e0f9bc074⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105563,0x93bae40553f4dad008f0c492c287120b00930685e5095068b008d3341ef16e540300911072bde10b7d1008b1cfe6e51a9df5008dd5451194ddde3008784c31c16bf17c008b0284557c11b2b00815ca9ab014e49f007d6bfe862d6f4310071512231039f52b⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106890,0x8712e85203be4350087201598088a2030087278b8d6289a0f0083066f23aee91fb008348a9947b94c930083694491ab029300077c6cd63d27161a007d0a69b7ff66492007d6b9b32efcda7d008ffa94031d5fc57008b313fefaf7dfca008f26ac9acc49ca900895555a95bb652d008d26454f60889fe00872ca0f58dd372e0089d68ea775d751600837dddcb67b64640085b386530939d91007da510f87482f7700754681ff6e2ba2b00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108913,0x831d1017d99236d0083293d4ca86077a00000000000000000007f11bbf468c29c9007f54276dc7b597200000000000000000007356938d76b38b7007912b77b4e6d038008d1197191c6c18d00874720979c9366c008b37e02abb731df008565aec2b3a20e00089300d4426e47c800833153cad9cd6f50085e013c62241c3f007f7d2272b7134950081da95e830695410079b2aed3d197bc30000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110237,0x7f289a5cfdf0ec00000000000000000000000000000000000007b332137ebda8010000000000000000000000000000000000006f614109eeb2e8700891bc7a7f9fc98a0083519367ff7502a00873fa5746cdb1f500816c91ca809cc0a008533cdaadb3e006007f3282ca9453bdf0081e1b6ac8bcc90d007b71b3ee73bd8e6007ddc04937aeea1d0075486ae3c9542da0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111297,0x851eae160325764007f53a2a5869287700833f2cbc245aa4b007d69c7126f1471300812d344e24462f2007b26fb16a349d17007dc2e6e11e83fae00773ba31bfb396f0007985705e9883780006ba64e9f2c6054b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 151919899827168111429764815620975985840340218078380287266815620

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N63
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
