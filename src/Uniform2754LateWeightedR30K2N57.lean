import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N57

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,57,30⟩
def factors := Factors.ofNum 4288 5284 4467

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34be791d5b5a9900d34be791d5b5a990000000000000000000d54be791d5b5a9900d54be791d5b5a990000000000000000000d74be791d5b5a9900d74be791d5b5a9900cf9ee1764b2314000cf4be791d5b5a9900d19ee1764b2314000d14be791d5b5a9900d39ee1764b2314000d34be791d5b5a9900d59ee1764b2314000d54be791d5b5a9900d79ee1764b2314000d74be791d5b5a9900d99ee1764b2314000d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨60,65538,0xd5cecd60fa23b60000000000000000000000000000000000000d72d54b2d3fb213000000000000000000000000000000000000d75ebb40fddc05b00d90d31cdd757b9700d5059a78970918700d9674d6b6f10d8500d55d4f74c4db32e00d9df030f2a6747500d5cf4f16d759d9200db3e5c55607030400d72ef78a6998f5400db9ee9231497db400d76adb4229f595d00dbb7980898f240500d1b37c73a75229c000000000000000000000000000000000000d72659d520486ba000000000000000000000000000000000000d77f1254513681b000000000000000000000000000000000000d7bcc70b3aee0fe00d57adff93c8a11600d54cf74458064c300d5f9a6f94eca11700d5bc7dc9889c6b500d750ea43643d9a600d726ad7f8e97f7100d7bf3c69c9dbf3100d7812ea6edf95c900d9217d39bd2116a00d7cc6b54be120a200d91eb18abaefaa400d1de69ed6a3fc0c⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨165,65538,0xd7a18add6a3cea800d758c5a7a64751600d7c5ed464a669bf00d773cce9d1e244800d7da19b7f06a00000d77915ee71276ca00d7cadf181349bd100d7535f406a05efa00d763edb72812a3f00d56cd52253a739000d345be8dded907400cf4655a0de0c939⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69151,0xd5e6518e5fe08f000d5ecfd88a6b12ba00d5f15f48df4c0ad00d522ca3ecbfde4100d53ac8e0db1e84e00d54874dde9d194200cf40443b249df5000d17036fe9657dd200d1e126bd1b37aeb00db845fd54ecd48e00d753a88ff84d62d00db6604ef6b9542100d734409929d556100db326f340ec1d9d00d5f45b86a872bf500d9d01606668e79500d55121d58458a4700d9083ea117e9eae00d313227bbf5964c00d33b6394e19532e00c944aa538006d8a00d5e3980423c4a0d00d5ea43fe6a953d800d5eea5bea3301cb00d520bdb407e7dec00d538bc5617087f900d546685325bb8ee00cf36ec73c1fa4bc00d16b8b1ae50608700d1dc7ad969e5da000d917573557862b000d751efee92a9f5b00d9024a7bd3df2a100d732a9b227d685e00d7bb6af7220251700d5f1a1fc6c56d1300d75121530808bbd00d54f154ac0429f400d5808984df7745e00d310cc89e6b07a700cfa83b34fa8977300c931dc929799785⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨596,76474,0xd3d80a7ba45d33b00d3deefc4bef33390000000000000000000d1e9bd8abf6223300d308879aecc20c10000000000000000000cbca8ab3e7c0f6b00cdda249b83d0fd400d9f3a7f409e675d00d5a5aa6ddc5923d00d99e34cfd9bd16000d55647a0b12904a00d939b149c4ba92300d3e3b0bf71e0bb000d79dfab6880d7de00d31571d2174895f00d58a9a14f6a7e3900cf4f7d3c95c798400cdb432da86f20db00c57bbccf4c235510000000000000000000d3d1fade97b134c00d3d8d816fc12ab30000000000000000000d1e14e586dae66700d3043afb02266400000000000000000000cba8f8400bac05200cdc7eb06e4739cc00d769d9bfb9af7bb00d5a11e6b6770a1500d72d242c9f5851f00d552673875da30f00d5c97f0f99d03de00d3dd939302629cf00d52f3e19c2ad11c00d31117da785394100d321f8c860e9fed00cf45efba7b40a2600cb355c9bbf4182a00c53767e9ea08f14⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨482,81741,0xd1811545cb20aa9000000000000000000000000000000000000cf6bc4719bc5c26000000000000000000000000000000000000c97aecd94e2a0b600d7eb9356ce18da900d394bb72ca591b300d77be75d652504c00d330f287311375700d708395be8d481400d1862bd32d6f41100d539b7f6c258b7f00cf8656d7cd69c9100d1ff5403a6a206f00cb5d36d1e980f5100cb031a2d2aedcac00c170d81d8e79d4c000000000000000000000000000000000000d177ffff047ac09000000000000000000000000000000000000cf5fe2e2f462370000000000000000000000000000000000000c951ea3e50887d600d565a12825c1b6f00d38d496a851089b00d515a6c134467c000d32ad8d1051a09200d3838b56692721f00d17d08b94988a2800d1cebc43279012b00cf7a2f44629bfe600cf7b3f4caa133a900cb4650ae80a109d00c77328575f1c2e500c12c75743d1255b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨453,85991,0xd327ae00ac7b0ae00d13d8f59ad9fd3400d1b32feb275d84b00cfc192bbd389ce100d11b4310db2dc8d00cf063dd2d68095c00cf3403f54a4566200cbc4541143e7c5100cbb1339ea3d43e600c709c2583efd63600c397860ce2e160d00bbdcb8fdd817eb1⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨314,89868,0xcb2d7ddd91a035400cb36c57784e5ca800cb3cddb1a39703600c77d421c2ef9da600c7bd3864c57eb6e00c7e1aa3cacdfc4370bf8ebd1bd01ae1900c1e9963afd8e3be00c3470fa0dd9bce600d318b920c2a18d700cdbd3126fb4f18d00d185fd31b9f181100cd2a3647ea9559200cfd62dfd1e37b3d00cb4104aa876dc2200cdc9c171a55922f00c7f8ca9efe1d8c100cb09fade51e58b700c37968d674a176200c1a80943d44a37700b952829407a9cf500cb2e3b1df8bb81e00cb3782b7ec0117200cb3d9af20ab250100c77e9d58b5c39c400c7be93a14c4878b00c7e3057933a986070bf96a16c580343300c1ec285d247314100c34858b1f10e3a800d16cfc7c0df258400cdbe1c0306cd8a400cffe34b1c7451ec00cd2ad626d74189e00cf35327f953327c00cb41c1eaee890ec00cd303d586eecb9b00c7fa25db84e74de00c96a8fc875ee93e00c37ab1e78813e2400c11d8cb3addd94400b955ff7831f03ca⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨428,92790,0xc76607707ed2ea900c7708a87996afb50000000000000000000c3d36e8bbcf33ef00c50e551da1c5d670000000000000000000bd4a05f3f7a7f1a00bf4ac577a02150a00cf64baef950ecc800cb17332b0dd942b00cde003d580b544400c969d024b8999cf00cd182ef92c2eb3900c777dbbc8bfb7f700cb0d6a4e9e873f800c526bd77a72643e00c753d896165151800bfd5bcdda877a8500bf204c9531838bd00b5b6d5da6c79dd20000000000000000000c76798d8f3ad92a00c77220506be641c0000000000000000000c3d5a204ccdda5600c50f7cc570f566e0000000000000000000bd49e5913ba349300bf4bfba7ce4bb6b00cdd0dbb3a67cc9d00cb185dba91cb7b000cd3abe36194aadd00c96b538c779053300cb71230a82cd21600c7797480aaaada500c965e50ad9e7e9e00c527edf497415eb00c5c9d5b0ea225d800bfd731160955aa900bd86e6994c6ca1c00b5aa0ecb441e361⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨455,94084,0xc3af88cbdcb3967000000000000000000000000000000000000c131e8ace3067c2000000000000000000000000000000000000bb1612f7f35124400cbaceee013ffeae00c74dc9641f7f08000cb1d1edf76ecfa500c5abb796689d46500c94a17604796fe800c3b959d54edb70b00c73e0a621931ae100c158166d26ec25a00c399205ff69273100bbf033fe7875f1500bb5ec79b4c83ec300b1f1bed3859ff72000000000000000000000000000000000000c3ba0cc6fe00008000000000000000000000000000000000000c13aefe8043ea85000000000000000000000000000000000000bb26ad5fa19b19100cdeb230452e667d00c755399c7781b1b00cd4677f99f0c18100c5b54a13fc827a800cb79f6041df8c4200c3c3e5e078fd1c000c96c29a3931902800c16135fbbee459c00c5d47531e13470000bd011dcc1d7be2300bd91a64db1fc8dc00b1ecd58068ff72f⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨994,94580,0xcb21a269344128c00c39960acf63064600c97ef385b6778c800c30536eeff034d700c7b7eb46493152e00c10bf8df029d16c00c5a0c0aa7c1e0ca00bd94e8da6463da100c1fe5102794c31d00b7fa5612268259300b9b3b74668507a500af16cbc5bb91768⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨585,100584,0xbd4c6fc43313e3700bd5750e6d747eb000bd5e761953fcfa500b9894747e502a2a00b9c8075f5c1236d00b9ebc879075396870b1f6c38e9a303c000b50224dbde3ba4c00b55430037a28f8200c5c80f1f860d88c00c136c32cb1a84ae00c51b1c8149574c100bf734f3f63bcafe00c3303a07d81539000bd63545199941eb00c10babeaa8c31e500bb013c59da98ad300bd2b342867d7bdd00b586661e7ba3d7e00b51c73a81dc578300ab96fba51341f05⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨309,101717,0xb98ee30e67a37e000b99ab9928fc52720000000000000000000b5f4f60c037613700b71f2cc138446440000000000000000000af7f6443bd47c4900b15fd371961900600c313aecd079525700bd70b679fcb3cd900c1531e4a7e5009500bbb538057f52c8200bf6bac55fdd6fb800b9a2f8e2f82982400bd465c8f2fce90300b7379c0afa08e7100b98e2893e67fb8700b1ed0e66c14181300b16d5012bfb551800a7e33d10ab60d66⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨366,101868,0xb5eec300725d425000000000000000000000000000000000000b350eb7d7066260000000000000000000000000000000000000ad39ec5163cdfd000bf4bf6df9d7466b00b9b86a72784f18900bd98909c0301ac800b905b54f08d00ce00bbb89d466986e2600b5f9bfa9c9b6ef700b98fdbf7ce0ecdf00b37801db01c5e2a00b5edde58046220d00af095d83a399df000adaaf32ba3011c700a505354f96ce0dd⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨448,102058,0xbb95e932940eccd00b70ab12d2e6dc7500b9f24a9f414bd3100b53c01997d83cac00b90b2f8b756234100b32e91713220da700b5dc12a3b86241400afad51822e4f78700b315d03a1b7984300a9f8693d396f1bd00a9d21a3583f48e0009ff136ab186d7fa⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨311,103167,0xaf49361fce6620200af53eb09abb70c400af5af330fed490900ab7c048ebbcfa2800abb8b9e124652d700abdb511cd72bd2b70a3ba12eda850aed00a5defa25a19e22800a73d8f8238dc2a400b7f2946ba4a341f00b3429f75aed047f00b72dda85962561a00b1782118347923100b53cb07eb1042dd00af5fbd9fbdaa01300b3102948eedb57800abf144537bf8cf800af286be31279b0f00a76d575f93e1f9700a7091c7835083da009d602344140820c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨275,104082,0xab8a9933c89ec7100ab964bc167a58b50000000000000000000a7e31927b57d90800a91507de0122d350000000000000000000a1691d57b5b99f400a348398b6ac829f00b52a70b0f4a5f2700af7df170a9c88fc00b366cf2279db52300adbaa904b7c526100b1780691afbc99500ab9e71d3de52b4c00af497ba678eeb1d00a92ca894aecfcc700ab8746e9b7ff5e600a3cd75153f76b4900a35feeb184216ac0099bef5047cdd85c⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨339,104178,0xa7e8a9fb4faba50000000000000000000000000000000000000a544abd21c4ea4d0000000000000000000000000000000000009f2a30579a71b8400b1665d37cd0c05000abc76d561d8709a00afaf40a5de89be400ab089379be7518700adc68b13a48211200a7f3870f808ca9900ab92d907260b34b00a56a6efc6e8867900a7e542bd7ad7c8e009ff2d5d4732144a009fa41078e98680d0095ec06204638ea3⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨420,104334,0xadb50844aced47600a91346a955c5f8e00ad066516f15eb3500a73f069d901be8e00ab132f209d210e700a52aa9fed417be000a7df6dd22e065eb00a19e613cbeda7d000a511d0c28e48d3c009be210277c5d283009bccb931ceab3af0091dec42c7312916⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨289,105389,0xa145c32bfd46c3100a15054b808edb6c00a15745a511f7d90009d721083d43d99e009daca90fa75edff009dce0c2aef8e8a57095af4b11472530d0097ce9431b382e2e009931e707f4e177d00ab0beed1bfc030100a54cc13f9ab7b9700a93da40a662cdd600a37bd69c4333aee00a7466177610ec0800a15c0040a60541600a513085b5d5d239009de33bdae5547f800a127329395f5ae000995f90f62f8286000990a422b8ab225b008f5598570f5effe⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨255,106204,0x9d887c119d91fdf009d940cb63e9e568000000000000000000099da221a64aade6009b0f71d551a690f000000000000000000093640d15b39d4e300953fda8185c742900a740e268eed123300a18a7c3dcf060ac00a57a36e74ef3c49009fc04d822532ddf00a384e0a907ec9d1009d9c1b16c75f1ce00a14ed4dbff3585a009b26555e3e44957009d883f018b468530095bfa34735d5f22009564183619d448d008bb5768d72f89d6⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨314,106186,0x99e9122760d1bef0000000000000000000000000000000000009740d782649f4800000000000000000000000000000000000009127d3197dd6f8300a3825c3f03ebb43009dd818c4b9bcca200a1c854915c1351e009d0d40b1cdd61d6009fd882d9ff24b0f0099f3d93c93b9f29009d9c070f9a94dbb009765957857cb3310099ea047860391350091e967bcc5425620091adf365f56105e0087e82b3dbbe092f⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106251,0x9fd90d3cf05100c009b1ec30f622c36a009f1701c136df4ad00994691e73bfae9a009d1fbd538ec338a00972cf08c8cf10300099edcdf4cf7fd8400939c758530505d1009716ff58d334825008de07f742d4edd6008ddb2711a3f6bc10083bbeb1218cec2e⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106926,0x934e1cec8a686fc0093584ed82dfda4e00935f1c92fc34fa4008f801344976fa87008fb85470186bef0008fd821b782c8b020087b705a5f7144ce0089f05ac4b514f8f008b3d876cc2bc428009d1f6205bcae85a00975b8796700bfd6009b4ff83fc50c7900095874d5182c43aa00995543ba611e29f0093639e008b5205a00971d03954fe39c7008fec1e1d6682d3600933264af7613a15008b6983d7f1c6b470089f898554fbf2a30081457c6f12523ba⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107186,0x8f96ac7ba86fbb6008fa217db92e649e00000000000000000008bf34c2e8d39bf6008d1b7615d170f1b0000000000000000000856b7587709be5b00875cdf2057e715d0099547c51c772af600939b536afd2d90800978df71884d35bd0091cfcd32d641a2300959719cde870adf008fa9ed6c7fe664a00935dcbbccad4c40008d319c6727d8eaa008f9cbe216a060d30087da6a031a1858600875875f7484ffa6007da9b4c6333f121⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106594,0x8bedda6bef629290000000000000000000000000000000000008943a5f9e5b912900000000000000000000000000000000000081f801b6465d8e800958c768a4603d6b008fdf4a2aac505af0093d1f47a2960f41008f101c6f0dc4c870091e0fd90c6430e3008bf87782660b09e008fa268d548f389e008968466f6206d16008bef50ff24a17ae0083df29ac803444900832197158abc7840075791d16c49b873⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106432,0x91c3a5ee75e7e5c008d10da926f54495009109376b5b5803e008b353741e6e9c9b008f0fb1eb3d3382300891a2743f53e880008bcbba991f5da05008576e1c8348271f0087ec20421f6def1007f37c9688ca0a48007b16d06e2cd2287006dda1e4ca1dc074⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107696,0x8509c6dab9b3efa008516d281cb459c400851e356ddccdc64007fec094964abbd0008135e1c017b92e000815552b8e780a530075921c611ed7e8a0079db531b742fcd1007b4493773b002f3008df8826fee0418600892f442ed80a518008d22f8018a48bb700874fd603b8ee2da008b1f0cdf43891800085233ddd79b2f900087c2fa59416ac310081692faccb8fc19008392e774b16e329007b77f5789ab0b900071cac18d911b1cb00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109666,0x810e391e21e604900811a1c8dd5c336c00000000000000000007bf67a34bdd3b11007d3ab2a8c2cc26a0000000000000000000712ee30ed70ca040075ea23d1942f2fa008b0ab6eb7442ca700853e345cdbb46b500892da491e76e105008358cb42207921b008722bb79e32ee790081220150a09582c0083c390e89d979ac007d61d7d290f66bc007fb1b757abbbf5000778405f092058070000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110950,0x7d1473b45e5069e0000000000000000000000000000000000007916bcab1fde2b00000000000000000000000000000000000006d3853daaac432500870f3efbcf1929300814202a074e02b200852f482649f237f007f58d6173a795dd008320faaf33d605b007d1dfb423204718007fbdd0a9ca54434007951fa2599b797f007baf86a5814d336007324f9baf54c8fc0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111941,0x830d26604c0ef82007d3e4ebc32552f4008129b88d482d0da007b50927aba7b0d1007f16721057285f200790f4108a4a4765007b9c14cd6015efb00751cfa84519d4f000775f4cf70f21545006975616358dfd830000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 56005312986820139842231042978055392890986749602411685047005182

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N57
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
