import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N57

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,57,31⟩
def factors := Factors.ofNum 4288 5284 4467

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34be791d5b5a9900d34be791d5b5a9900d34be791d5b5a9900d54be791d5b5a9900d54be791d5b5a9900d54be791d5b5a9900d74be791d5b5a9900d74be791d5b5a9900d74be791d5b5a9900cf9ee1764b2314000cf4be791d5b5a9900d19ee1764b2314000d14be791d5b5a9900d39ee1764b2314000d34be791d5b5a9900d59ee1764b2314000d54be791d5b5a9900d79ee1764b2314000d74be791d5b5a9900d99ee1764b2314000d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨60,65538,0xd5ce0efd874718b00d5cecd60fbb33240000000000000000000d72ac0a6d013a9800d72d54b2d50a62a0000000000000000000d74aeb6b828602a00d75ebb40ff4c45b00d90d31cdd82ec2c00d5059a7897e1adf00d9674d6b7034ba800d55d4f74c60143a00d9df030f2bf3fd700d5cf4f16d8e955700db3e5c55617dbfa00d72ef78a6aa836c00db9ee92316060d300d76adb422b65d5d00dbb798089ae38d800d1b37c73b6f04e40000000000000000000d725df073ad1dea00d72659d5214a18a0000000000000000000d77bbed7d12d27800d77f125452946fd0000000000000000000d7a3382e14925a700d7bcc70b3cc91e800d57adff93db8c6f00d54cf744591db2f00d5f9a6f95064dcf00d5bc7dc98a17c6600d750ea436554c0700d726ad7f8f99a4100d7bf3c69cb574e400d7812ea6ef574aa00d9217d39be22c3b00d7cc6b54bfed18a00d91eb18abc4d98500d1de69ed7e65835⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨78,65538,0xd72d37cac7a7427000000000000000000000000000000000000d70c55a7e2ee12f000000000000000000000000000000000000d3fec62fec0a99400db2c12f2057c6a400d713ccc36fef7f300db45ea357eec95500d7299583c0b932d00db540e26ec057dc00d72e2a31fd10d9e00db4896e69bb7ac600d71098d4ec6cbb000d9fff86dc92bb7a00d529c11e1b830ab00d5fd5a47560555400cf1cb8221f1436e000000000000000000000000000000000000d77f1b02281d85f000000000000000000000000000000000000d754deb25c87474000000000000000000000000000000000000d54127c35174d0d00d7ab6e4fd96fc0f00d75f0beaa4817b600d7d0e01f270f8f900d77aafba0f76f0200d7e5d01dec31f8800d78053b7ccc4fd800d7d6964a5deba3300d75a5e5b3606eb800d76e00ea1cf367900d577cf8ebf5247300d35a2823e534f0800cf5da84ad1d9442⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨194,69101,0xd7be8911750834200d75beb342c69ba800d79de4c0c5da5e700d73c9d05d37968200d764f795f46bd5900d7024fa55a0107400d7121ca02a1a70500d55f584b997de9800d53e27b0444d15400d30faf5df64811800cfa23e6d19b893500cb0fc338427e75c⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨330,76373,0xd3e184d295d889d00d3eaa8d1be029ff00d3f0a9a986ca72f00d1de4336ccc817200d307f8f2bc67bfe00d3162069fd2817200cb7a0080d8ded6700cdf2e93bb47922700cf4d8ebc1a9a3a200db02c3173a4fcd600d5b4ead1ff3432400d9ad3aea544706d00d562ba9fcd5359800d944bb7c4e5283200d3f4c0b3f75751500d7aab367b61baec00d31f1bbc4a026c600d5958781c5f257100cf810758a648db600cf301df1712dc4600c59b3cc59a7aa8600d3dec2d03be475b00d3e7e6cf640e8be00d3ede7a72cd65ed00d1dab0e379195c400d3062fc9129062700d31457405350b9a00cb6cb4312dbd56a00cdec4313dee862800cf4a3ba82fd1da300d776c3210adb74500d5b2b4eb208918300d7380eb906ae65600d560e7466cd1d7a00d5d9acf2c43829000d3f1feb19d633d300d538c30d506a1d000d31d5292a02b0ed00d32aa827ddd5e1e00cf7db444bb807b700cba38b546d5bc9400c58807981e0f0b1⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨465,81541,0xd18f17108a2af8100d19666b273e76ba0000000000000000000cf6fd3f94c7b94900cf9391fa29a31f20000000000000000000c92c7f01b75d33d00cb44fa416c7cfe800d7fe948ae7223d400d3a4a8bf7d71e6a00d78bc7b1a23864800d33e2edd69a9d6a00d7153d6e82ddce300d19b756c1149c4900d54f46f165f877200cfab294d53a316e00d3207d82c77e1fd00cbd2e47bf4f1c4f00cb23b68c769028500c1f339ae14645240000000000000000000d189e33163a8d5e00d1912aa98595fbd0000000000000000000cf693d216860e9600cf8cd67ba06fc6f0000000000000000000c91546f0458961e00cb3858133747aaf00d57369217b93f0600d3a020e15b3c11600d5212cdcd5d358100d33a92f1517392800d39662f74cd550100d19633d362155e600d1ede84e3e583cc00cfa4568ce697ecf00cfab07e26455b8d00cbc5a1de2f6ff3b00c7a216480b431ee00c1a5b6c96b88e90⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨472,85119,0xcf2b38344b9dcfb000000000000000000000000000000000000cd07fda8304ef5f000000000000000000000000000000000000c5ffef939eb590100d5ad56d2f153bfa00d15bfe12894a5f300d53e2910a647ac700cff5bd398c63e3900d3a5b12c5ab1f2100cf2fd0c3ddc613000d1db44a8446e0d700cd1e2d7d2f5b78000cf6dc42cda74dab00c7e16f2ada3d76400c760b85ebb003d700bdf528a18e8f362000000000000000000000000000000000000cf242c5f5eed4c4000000000000000000000000000000000000cbfea9520bffcbc000000000000000000000000000000000000c5c8c357a3b8eec00d3393cf1b64ca4b00d155a0650891d3800d1d28279847f59000cfebc138da88cf500d1363798763342200cf28b8d1fbfd84a00cf5fa7733e0970700cd154c6d886753800cd106d8744f3e1700c7c281057fa882c00c5004c5405f32f400bd9a0da5a9c655e⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨459,88159,0xcfd79e343073fec00cdf4d975f896a8200cf524d15fff640800cd590fb4e6e32ac00cdab80e7b8858b900cb851bcbb9572b900cbc23c88b3030de00c9429a9d19e75ed00c931e6d7cd30ed500c36b3b3e0884cc300c11a0c06cad3d8700b9430f3cbd2bb85⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨315,91265,0xc7b21217359d44e00c7bfd6f59d8b5e000c7c8e1fe0f9f3a800c50bee386fe7dc000c5398c7b19d41cc00c5538a982538f0670bd1443081d8c21600bf504756f747a2000bfc0b832f3530eb00cfa77cbc7660f1600cb4db2bb4dd2f9400cf217da41903d0b00c9b780881307f0400cd5682a5745a87f00c7cf0b357a4ff0000cb46af9966df8fc00c564090e5d4658000c77290344051c2f00c102c462e0fa35300bf23f47dab0f01300b5ced1b4b14f88b00c7b3238a6bf137b00c7c0e868d3df50c00c7c9f37145f32d400c50ce37df5eb63600c53a81c09fd7a4300c5547fddab3c77d70bd19a639db3d5d200bf5209003c5f45b00bfc279dc386ab2500cf139a288a7aa7900cb4e62b86c979bf00cd7b30a6f55ba2600c9b86c0f16fe9e200cbc30af63f3fc6100c7d01ca8b0a3e2c00c9b2dd81a84a59800c564fe53e349df600c5fa2776794be3600c103a537838607000bd89ed9a3d6b05c00b5d38adaaed2a6c⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨380,93697,0xc3fb3d860d6989a00c50543f4b3a90480000000000000000000c1455a138d9a4cc00c1794343bb242650000000000000000000b9db70efce8848a00bbc77e8540b3c0300cd0463b8d3abad500c795f57c9e5f7b000cb5adaab63b202f00c704360e7a2a25e00c990131e583952c00c50a96e52b5b6d100c77ba313f07b69900c19be019397e06100c3d73f0decd6d8c00bd42e0053b218f400bb9d36861c1f71500b3396878d667ca50000000000000000000c5039b52a77055c00c50b43adbd3d1750000000000000000000c14fb834752be2b00c183b50e80751ee0000000000000000000b9fb678e4a409c900bbdcc768daff27d00cf2a26af015df2c00c79e3ff75b4a6b600cd8d27a17e8733800c70997b290bb91e00cbca17e41ec4a3200c51098c5a6ef33100c9b2b11a34bb4f500c1a65e5e4e6bb7a00c70dcb0968e7c0700bd4daed8f959ee600bdd9230e4ef380b00b338e78fe08ed49⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨817,94685,0xc12e86c5f272e9a000000000000000000000000000000000000bda81056347918a000000000000000000000000000000000000b78b05faee16eb500c932a75b624f85300c3dbff337f7768500c794f7b49cba83e00c32ecc748dd9cbd00c5d11be6c74953600c1358f2b031a58200c3bc443689d49f600bddde287ee7732200c11b30530d151df00b956c5b9f88683800b7e868d09f8532700af3f083538e5e4c000000000000000000000000000000000000c13d4cf2ae25594000000000000000000000000000000000000bdc41305ddf872a000000000000000000000000000000000000b7c88cda1d57a5700cb5f1fe082f14d600c3ef5ad92b3760500c9cfb220adf510200c33bb1dd3cdf8d200c90a47894f77eb000c1446ebe784dbed00c5fcb19af29194e00bdfa7a5bdf7298400c34441b5185acdf00b97a08a636cd37100bb179e81f053b1a00af9e274c72e0cac⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨923,94980,0xc7988186da359da00c126b382fe9be6700c70ce24996f49cd00bf776bbc6fe856100c5334e801fda0a400bd80fe8a6368c8b00c3219b4fd23914700bb24a9c8f1bdb1300bf6139d0c7999a300b58149b80ac40a500b722d6bdf738fce00aba6313a9e7942d⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨523,100656,0xb9e28d3a827417600b9f22e9e788ec2a00b9fc729e2ad54e400b7221f20d67c59e00b74f7a09de3d37400b76951c6dd771bb70af7ccdd794743c800b184dc3a644268600b300dc1bdb6825c00c34a5b4f483a1ef00bdc0ba811bc406400c19a251f18b6d4500bd0c3bfa76e510800bfb9ac45773699a00bb01b887258217c00bd874c0893a844f00b779b7e3188411100b9bebbe395032ae00b3271138fe246b700b1b14ca0af19d8a00a930830f72bf0dd⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨308,101557,0xb724eea5013a9a600b72d7e3c5b0d5770000000000000000000b3758eda1e0289900b3ab128dc0931fd0000000000000000000ad201785d4ebb8b00af08668df61561c00bf91102b8602b0f00bb0bf8163e36b4100bdee81ddc5e649200b93ebadfa20f66800bd0a63f4034916800b73374dbca2a2ba00b9e20a7b258e8b500b3ceb16aa27c39d00b72a3f75e6d39ef00af737d8872d401e00af123a15b9d682100a56d3e76b5a500f⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨364,101612,0xb36edf134ac0cc5000000000000000000000000000000000000aff8aeaf7c50afd000000000000000000000000000000000000a9d7d1e32bbae8700bbe79581cccfb5600b7434ad5fca245700bb2cf7e7567303000b5819dcd0c3bc4f00b9461b33fcb579a00b376e32351f4b6100b729d4f01959a8300b1190db631e456300b372c44348569e500ab8edb7446a2b9600ab4209907a7a93300a18953f2e793d03⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨447,101833,0xb92cfa44af6888100b38b49efaac4b0a00b77265920be614800b1d5b4467b4e02200b58e8e9af90c76b00afc3a03eb4cea9e00b3647196211633400ad420407b0b6b6c00afa169386967dc100a77b1fa584e7cbb00a75f322773a73ab009d768102890a641⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨309,103026,0xabed947bfeb131000abfd8fafff8420400ad0407561ae072100a91d77de4d0e42a00a94b00d5d6a79cd00a964f2d0e7d70a570a14cce6fdca9edd00a368560d249e27500a3ddb2506214a4300b5747932e12061300afe1a26cdbfaa3100b3c3ae52f43cdc200af19398c3f695b000b1dacd1da2eadd900ad079aa61b9da4d00af98ddc333cfca300a97569942ec62a600abbe076e0e29f9600a512c2d38e9564600a38ffc715fe9d94009b099901f2c7d2a⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨272,104024,0xa9288a3200e6d2f00a9314b8fc4a14960000000000000000000a56b80b28785e9100a5a0c39e53755db00000000000000000009f10a2ca3c41d4c009feeaf5e1d1868a00b1c02f103eed17b00ad1e7868e39e32300b10d963974788c000ab4c3e2af82c6a500af1ac242ae62ac000a93764d90d20d9a00abefef85db35fe800a5c43b0fcdfd04400a926c0fa888aafa00a15b83686a0e0ae00a10a416f14b78c1009752585e8242fa6⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨333,104173,0xa5700d1b18af08d000000000000000000000000000000000000a1e99a0084dc5950000000000000000000000000000000000009bc3eb05774241c00af0e0ae0e0cb88d00a956c14da75cb8200ad4500b59b00d6c00a78e4ee6522aa7c00ab56a85eac6adbc00a578337ddf6967f00a92fd0d316447b200a3112aa333c85d200a56e4f3c36005fb009d78ec300cdc62d009d3fb9eac75c7a200937776df52b43ff⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨406,104349,0xab4a5a094b3019900a59fae805e3179b00a98caddca36aa8700a3e1c575e122e8e00a7a01ed145a824900a1c3486063f79ce00a56ab8813d1f5a0009f398cbdcfe01f000a19f2632540179100996f56249f568ed009962cfacadd1978008f73ece2588f163⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨271,105387,0x9def2d8eca7eb01009dff25a6cf1e230009f04d14c1ecd06a009b1aa54c270bffd009b46fbcbdce65e6009b603f27debd3747093518a2970ced33009565653e9068b4b0095d71b6adf5fe2000a796a6c9088cedf00a1f8b0a62909e4200a5e23baacb78c2f00a1202c3add2941300a3efeab4d15cd5b009f0863ea0a338ac00a1a2a60aa59ce4b009b70471c3034662009dc3a811279579600970e598af72c9510095a36ace3794ee5008d10fbf4e09eb6a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨238,106145,0x9b2c630646ccbfb009b352887109b7e90000000000000000000976d8c7cb042d3a0097a1c90ac3f627b0000000000000000000911a827df11702c0091f52fcce362fe400a3e92968f15f45d009f2cac0b0cdd76b00a3208b67a313b14009d561509989717600a12932e04f85bc0009b3b449b3043633009f00af3fe09f7f20097c48ec3fe0185f009b2ebd2fadef82300935c6db68b1813e00931d41eaef447a5008963c6e632c427f⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨298,106053,0x977962f4552832d00000000000000000000000000000000000093f37fe305b1aa90000000000000000000000000000000000008ddb6732062d0bd00a1282174b6de500009b6a1636441a770009f5e5add206214b00999dd8c2c8dbdb6009d6bc8b0fdd3bad0097819a7fdaf4008009b3ea249721af02009515ccb87f1a78700977e5426cae2ca4008f83b184c86c7e3008f5cb57f4511d0a00859332055c04fb5⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106038,0x9d6d23818aa7b6e0097bb4c26cd60364009bafd210d108b9b0095fa52f9b2a7d7b0099bf17fc845e3010093d50faf7e16b9d0097820d2e4730229009144c01803430ef0093b9bef5614763a008b85c32917b770e008b8a6fae82e105d00817b0967af5c908⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106631,0x8ff9463b8627d3a0091049519913232e009109e27a709b64b008d1e1a3f5a5935b008d4a6508aacd99e008d636f1588a0bac0083d7ee112b2cf760087568c40d6396560087c70f1d260fb0d0099b33063727d8060095072383606d45a0097fd576e0f2dfb8009328a333da7b834009702de8845bd67f00910d656074712bc0093b05fea7833aca008d732b7d3275789008fccb9beaccc98f0089073599107e81500870a2d068e8470d007993124eaebec65⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107222,0x8d1a9e433592a51008d23582f319a04c00000000000000000008945b4a1b2d195f008979b5065a570f700000000000000000007f96fd5e0fb410d008363c0c5c276a220095e62759c822805009124ea04659e69900951b10c68e12d24008f48c1fde6df1e700931f0fa7e4a5831008d2955cf97caf85008fe4af3e9e0e7c900899bce19deae088008d0e419fa9e5f3900851245b39d9a75a007f2579b8e2139a30071e073c7fb354d4⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107437,0x893d9ea11b6785e0000000000000000000000000000000000008579970bd2091110000000000000000000000000000000000007b97ce15c0813e000930d05f7b0d4814008d43e26aec71b950091387c5a0ba226c008b6a86314d42f88008f3b87eff350ce2008945503745dbdf1008d07303869e5d2e0085af20e595d7fd7008917cf5ccefb94a007f9f93e719f2b330075cf41bd3a577fa00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,108256,0x8f256263f3b4b480089601619d0f2606008d50f9e79d072fc008784736b4816228008b4c454f5fe4c3d0085500f317005280008905f86f61ef193008189337787e37d50083d69f4ee2d5bd40077d9f194194f1ae0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110668,0x811673b3c88f7c6008125fd66f67710d00812ec996bb55bf9007b8d23b8274484b007d098de2f17ca7d007d2a882e7e844ac006f24cff247dfefb00736610c10e612970073ea2e9acd7a444008b31ba221fdefc300856b7c5d03a9c5a008954c5b0407a0dc008382455e9d38e8500873d1c789caed25008134c82edcadf2a0083bdc6f7b2d9d2e007d3f5d9df17e2f7007f18a5321f337e700751c24eed4c6dc00000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113981,0x7be58d21aeebfc8007bffe1bd9b2e1a90000000000000000000773a089b7725c240077b53556b7333be000000000000000000069b91e04eb8ba7c006f7139d4ab82fe0008724ed4b566ad4b008157dfcc6d6cf7200853bd64356df0bd007f5fd86a8772c2600831916d740b3d69007d08aa3b4c7f9a1007f7ad098eb6816d007900854719e1f00007b00c7f9f727188007125002d72b23510000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116664,0x77a41855e32ebee0000000000000000000000000000000000007325f16cc08491200000000000000000000000000000000000065c6ddc877efb01008305eeda1f967fc007d30611ff9588df00811395164dc4da3007b2f2dfe4388e34007ddc59b8cd0473c0077b73146c44c7e2007b39a250e43672d00738fc1b96290a860075c2a744a3c0798006bb966adbd641890000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118668,0x7dbe45252f8b21f0079015999d37425e007bccd891b3f68e50075f5f879f6e439200798413641d347f400735e32546ba93b60075eb7d7fabf5a2f006f137c1e8b9d89b0071523f7bee728b600630fe42153e715b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 323818467745341058470402268566670874460378018393986039991281189

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N57
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
