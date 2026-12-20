import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N57

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,57,27⟩
def factors := Factors.ofNum 4288 5284 4467

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34be791d5b5a9900d34be791d5b5a9900d34be791d5b5a9900d54be791d5b5a9900d54be791d5b5a9900d54be791d5b5a9900d74be791d5b5a9900d74be791d5b5a9900d74be791d5b5a9900cf9ee1764b2314000cf4be791d5b5a9900d19ee1764b2314000d14be791d5b5a9900d39ee1764b2314000d34be791d5b5a9900d59ee1764b2314000d54be791d5b5a9900d79ee1764b2314000d74be791d5b5a9900d99ee1764b2314000d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨60,65538,0xd5ce0efe6cb9dd200d5cecd61e125f6b0000000000000000000d72ac0a76be002a00d72d54b370d6bbc0000000000000000000d74aeb6c560808e00d75ebb41d2ce4be00d90d31ce53b0d6300d5059a79144751c00d9674d6c17da28400d55d4f756ee786000d9df03100fced9700d5cf4f17be5c19d00db3e5c55fc50d1c00d72ef78b06748fd00db9ee923e859ebe00d76adb42fee7dc000dbb79809b884dba00d1b37c7caf4f6d10000000000000000000d725df07ced185900d72659d5b549bf90000000000000000000d77bbed89a2985700d77f12551b90cdd0000000000000000000d7a3382f256cd6f00d7bcc70c4da39af00d57adff9eb9601800d54cf744f997d1800d5f9a6fa3c5688800d5bc7dca63fad1900d750ea4405a9b5500d726ad8023994b000d7bf3c6aa53a59600d7812ea7b853a8a00d9217d3a52226aa00d7cc6b55d0c795200d91eb18b8549f6600d1de69f910ce38d⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨78,65538,0xd72d37cd0f83e6c000000000000000000000000000000000000d70c55aa4a6393a000000000000000000000000000000000000d3fec638e94d99200db2c12f3f72124300d713ccc54751d4e00db45ea37b0f5b1e00d7299585d38578a00db540e295ce90da00d72e2a3445612ba00db4896e93dce2bb00d71098d755dd7ed00d9fff8731c3027200d529c122ae140be00d5fd5a587e095d100cf1cb832b2da2a5000000000000000000000000000000000000d77f1b0515b6929000000000000000000000000000000000000d754deb572438f4000000000000000000000000000000000000d54127c913e4dc100d7ab6e529d7925000d75f0bed01fdce300d7d0e02247142a400d77aafbcb92419900d7e5d021666995700d78053babaf344b00d7d6964e1f8dec800d75a5e5e4e5196e00d76e00ede9fc0b000d577cf949b7a0b000d35a282fea4ce1800cf5da85fd774a8e⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨194,69101,0xd7be891f631635700d75beb3e3ff0ab600d79de4ce450638200d73c9d0f7ca085d00d764f7a2708e2a000d7024fae15c718c00d7121caae0d157d00d55f5859ef5200900d53e27c01cd8fb500d30faf708ae7e8300cfa23ea9660cc4500cb0fc3882183155⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨330,76373,0xd3e185056001a2e00d3eaa904d74938000d3f0a9dcd406f5a00d1de437b943772400d307f91623974e700d316208df82f11100cb7a0164e6493d700cdf2e9c2ed0b60900cf4d8f057755b7d00db02c32ca19bfa700d5b4eaf765152be00d9ad3b0fe0784df00d562bac014d6dc800d944bb9b53fd6cd00d3f4c0e767fa55c00d7aab3968b6f23500d31f1be0a2da03e00d59587bccbeaf3000cf8107a5882aa9b00cf301e99e5f155a00c59b3d035e195e600d3dec300236ad1700d3e7e6ff9ab266900d3ede7d7977024300d1dab1247a7e0f300d3062fea96ba9cd00d31457626b525f800cb6cb506d73007b00cdec4393e57ec5b00cf4a3bedf38f6a600d776c33ff6fcdcf00d5b2b50e3b8b4db00d7380ed43a3468d00d560e764ce0561e00d5d9ad1fdce678f00d3f1fee22b6384500d538c32f867253300d31d52b515fd52400d32aa853406f74200cf7db48e04645c600cba38c4ada8a49900c58807d03c8482d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨464,81541,0xd18f1777805971600d196671a0f836840000000000000000000cf6fd47886b8aa200cf93927cd2c24710000000000000000000c92c806bb1ee1e900cb44fb11eee9f9d00d7fe94f17cb389400d3a4a916e63673c00d78bc8062b7151800d33e2f242032bc300d7153daf96a171000d19b75d41e43ca600d54f474bc1ddbfe00cfab29d233f9c1900d3207de64a5ca6500cbd2e55fb376e6000cb23b7d175636c900c1f3a2fb4738a8c0000000000000000000d189e38fde01cd500d1912b089cd21bb0000000000000000000cf693d958a9cddc00cf8cd6f30ad474f0000000000000000000c91548302bff6e500cb3858cd93f8d6900d573696be3d7deb00d3a021318995afa00d5212d1a5a483ad00d33a933240b73bc00d3966356580a6a900d1963432e4ddfb100d1ede8d2f566b0c00cfa457066fa176300cfab0875e86f03c00cbc5a2ab1a9bc5500c7a26b710426b7000c1a5ba6e75af66b⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨472,85119,0xcf2b3921ba3cbe9000000000000000000000000000000000000cd07ff09e6d7ee5000000000000000000000000000000000000c7000167c1031a200d5ad57c2a371aae00d15bfedc861d9e700d53e29d0d20c45200cff5be787b764e300d3a5b2541fa72f600cf2fd1b23ce306d00d1db466c270454d00cd1e2ee35dddde100cf6dc72649d13bf00c7e17909f701c3a00c760e62b3a5737500bdf53f8b4ccf269000000000000000000000000000000000000cf242d1ccd1a3be000000000000000000000000000000000000cbfeab0da46e7f9000000000000000000000000000000000000c5c8c8bc5c5144300d3393d9ffda8ee500d155a117da9efb500d1d28391af91d1800cfebc24bdfef7a300d13638703eb21dc00cf28b99047da72b00cf5fa8bbddba42800cd154d4f7673f9a00cd106fa8497855600c7c283f3cfacd0c00c5005fa2d7f3cf200bd9a1f58d41b246⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨459,88159,0xcfd7a10b4b0a65700cdf4dc11b898e9000cf524f63449aac200cd5911a6801466600cdab847a35cc23c00cb851e62842325800cbc241c102e8e7f00c9429d8fc42840d00c931ed2a8bb844e00c36b4476fb0945f00c11a14c5b01616000b943283867258b7⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨315,91265,0xc7b219edc79c2e800c7bfdee3a3a98ef00c7c8e9fb7d135cf00c50bf6025f5c39400c53994afc026b1b00c553930999769b270bd144a81ab7d19900bf505a91207ae8b00bfc0ce47f59a98300cfa7820db3c8daa00cb4db717eb4f7c300cf218194702c9ef00c9b786d48baed2f00cd5687fc03aeb7b00c7cf133d665588f00cb46b5f48f39e8300c56411a66716d9400c7729bcbe2c044100c102d04d069a14d00bf240056f11091200b5cee1ecfe125e300c7b32b849a4491200c7c0f07a7651f1900c7c9fb924fbbbfa00c50ceb68b6aadf900c53a8a16177557f00c554886ff0c541870bd19add85dac1d000bf521c7ccf89d9f00bfc29033a4a989600cf139d9af45d0a900cb4e672b81e367500cd7b35c7e7b9eeb00c9b87279d8fd26300cbc311f1d3e77ea00c7d024d438fdebb00c9b2e5e1d5b211a00c565070cbe657f800c5fa36e89dc5d9100c103b142de218d700bd89fc5cea73d7200b5d39b707d4c9ea⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨379,93696,0xc3fb52b554dfe5c00c5054ea80412bb30000000000000000000c1456eda0f9255d00c17958f147aa5170000000000000000000b9dbf1d191bedb900bbc7b11fa3a063800cd046b5027cd69a00c79601d0b1bd41100cb5ae5acdfdc1b300c7043ec27f0f4a100c99021abe3ef32b00c50aa1ab88cafda00c77bb3f19862b5f00c19bf65d4b7f43b00c3d75c8e110af4f00bd42fcbea8c65e900bb9da931d94b59500b339d144a5d06520000000000000000000c503a7783c5ebc600c50b4fef684246b0000000000000000000c14fcfc2d23bf4300c183cd86899c7790000000000000000000b9fbf11ce01d00000bbdd00174ae4b5b00cf2a2f60279313b00c79e4e6549fbcc600cd8d343b91d2e6f00c709a1c6283cbe800cbca288df15d42e00c510a51aa6ca6c700c9b2c46a019c06700c1a6776e8874f3700c70ddbed15a1d5d00bd4dcea2affe25500bdd9a65b33ee66900b3395010b6c6148⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨816,94684,0xc12e9ea6a1dff71000000000000000000000000000000000000bda84005e9a335d000000000000000000000000000000000000b78b8c1499240c000c932b8b6392458100c3dc1b3c989cdfb00c79510b7fc9a00200c32ee0207151a9300c5d13cbaf85324900c135a74169938cc00c3bc6a1d9334b9e00bdde13ec15c0f3600c11b51d28708cad00b957070b40b4d8600b7e9300c180a98e00af3fb43c3707404000000000000000000000000000000000000c13d6a156e6630e000000000000000000000000000000000000bdc44d63f969b26000000000000000000000000000000000000b7c92eae82c2c4f00cb5f33bfa62dbd700c3ef7d64557daa300c9cfcec4ab1bd5600c33bc9f1f404d2c00c90a5a54cacb19a00c1448c1d5e797b200c5fcdd011d2dbf700bdfab694877af1000c34468102eddf1300b97a5938ec6805500bb181091ec8391200af9efef96bb23a5⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨920,94977,0xc798abf8eb2964300c126d9d140b26b900c70d00ca3b0d63400bf77a14b1c8545500c533766c0559c6a00bd813ffe35b9e9a00c321c940af6b5dc00bb24ecf816a1fc500bf618aad7dbdd5200b582035d7596b6400b7239e58fc2c9e700aba812b36a63a73⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨521,100646,0xb9e31bc5c9d0e9b00b9f2bfd20578e7e00b9fd059080314b000b722a31b59872cd00b750086dcbc265700b769e61982b315470af7e568d4dc6ebf00b1860c90b63d38300b301925bbd8b13900c34a8906dc4c3f600bdc10f1446f8e8500c19a6b67b94264b00bd0c785cee1dad900bfba0d1c6e6b2ea00bb020298822405500bd87c04d12b7e3000b77a4ff97707cb500b9bf8f347bb056e00b327d9e1c8653cd00b1b350989b0893d00a9326020644cac6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨306,101539,0xb725861b4208e7700b72e17da4bbfe7a0000000000000000000b376ab678bed24400b3ac40a1e52bbda0000000000000000000ad21ec8dec08ec500af09b242ad76aff00bf9179278d70a5600bb0c51de399244e00bdef1ff55c51ed800b93f3a11f45acf500bd0aced0d0508a100b7340ff7497a27900b9e3058fec894d800b3cfeaff91a566500b72b1d78c8f79de00af7507dd1bacf7c00af14384675f771300a570e8e57487863⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨357,101584,0xb3702ef5a9f908f000000000000000000000000000000000000affb30bdf86e825000000000000000000000000000000000000a9dcf062ccadeef00bbe89b9ee1845f400b7441924a1a83f300bb2db4bd27f6b1000b582ba26dc4889700b947113e0179e1100b3783643baa6cda00b72aec7f2be12aa00b11a5c44fef879200b374a2f175c349800ab920491b424bfb00ab46fa7863d002500a191708baf0cfc7⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨431,101787,0xb92e318d9501ca200b38d2704a0203b100b7741d3f3c435ac00b1d83ae9166184c00b590c0cdc4477d100afc696e1dcd22f000b366e400a5ec08700ad44e1847e207f800afa5815f53c2dcf00a781d2b967b45c900a76998f7a9a5b90009d86642dcb35af2⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨288,102938,0xabf419dab1bb23700ad0217f3884825000ad0760426ce6ba600a923207ae3098e400a951112aaa5ff4200a96b3e3ed66198b70a15dc3eaaa3a01200a374d4ff9c02a7000a3ec442cf23ca9700b5775bd7182b4bf00afe5ff4d1942e8b00b3c7b4ef3868a8300af1c2442d949b5500b1dfe05e1b5a47a00ad0af993f6548b200af9e6c69fcb131200a97bda82807c2bb00abc72809d124dab00a51aae381e21b9c00a3a70b605d5fe50009b1ea1a40ba4622⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨255,103860,0xa92ec4f87db779e00a9379ec270bc3a50000000000000000000a576a38dfd6a5c100a5ac9fccea4305100000000000000000009f2251566e9399b00a10400ef689586700b1c5a61d0a19c4b00ad2292ce2a9a53f00b1116bdb6ec82ba00ab51c2b972b47b500af1f9f70d2da67100a93dc8e8d79873100abfabbb0849621f00a5d090a5342c23600a92fd2ec750592500a16a85aefc32a4a00a11e750f17482bc00977333ebd3bc1c9⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨320,103921,0xa57b07b64753996000000000000000000000000000000000000a1fdad9546143f20000000000000000000000000000000000009be7193d6cc7a9700af12e291a4c2c5a00a95de49d20596d500ad4bcc05b4dcc8300a797ed8809ba36e00ab5f430bff0f3da00a58350ecd01672400a93953a34c8cace00a31bbf789b4d38100a57df39f8d98e47009d907d5fa755a9b009d5ae69faf1faff00939ff80551d031d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104011,0xab52849a2fa2e0200a5ab6d730c8ca6700a99805fa277aa9900a3f17870114267200a7ae44ae0831fc000a1d515a971d550100a579f360f983948009f49c521e82336600a1b6b149db6a45800998dfbec6260e74009986f64e620aeda008f82141eabf6448⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104654,0x9df6a756a146dee009f0345c10910e6b009f08933333e1a5d009b2065820d5dd36009b4d5f8efeaacac009b66ccb07571f870091dbacc3766123200955c389b667eb7e0095cf1b0a92a7b3e00a79229464cd858000a1f9b0d9a83f7e600a5df704095848fa00a122431b278af0200a3effd1e95ad479009f0c1624abaeb3e00a1a4f0bd4eb459f009b76c75c89d9531009dc5f23495e2fce00970bfc3cae26d730095044f3cad6d4530087913091f335b21⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105272,0x9b17d8ae729199f009b208b242525a3800000000000000000009746bc29f46bc4200977b60c6633408300000000000000000008d982ad2b61e53b009168f650e55d5c600a3bf8f627e45ebe009f185b2139932f700a3095878e8bcaf8009d4050a64429dc100a111c431ac6049c009b2683d42f07fba009dd5af28186a8a000979de6a9cbd8165009b096814922d0d3009316c508dc83d12008d1946af5c458fd007fd5dd0691dad25⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105496,0x97393cca3ed49400000000000000000000000000000000000009379be3f9e3e1f100000000000000000000000000000000000089989c29aa34dbc009fed3490bfe3185009b34a6a025ff99f009f23a5b1f745e9c00995fab1e30fcf32009d2ba1f28c686ed009740e0de4e336da0099fc28fa8b5985b0093afcc810e4591900971234559c8e688008da58b4dc47b9980083b38288daf9b1400000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106288,0x9d0bd48d0a6d30700974e2ac21f5eada009b39465b8944116009577622298c94fa00993a6890e433d8e00934a5ec2ac9353a0095f8501ac4dd094008f88ab1fc3f80bf0091cc4844e2234180085dae11412aa0100000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108631,0x8f10ef2716f866c008f2035837dffdf6008f28db929c1dd2500898b81a2df7ba66008b08a59e35664ff008b29947a62bbad4007d2563ea1926168008166c5b261f988c0081eb264f76bb9d1009916236a1884cf1009357d4bfa437c1d00973bcc1ce78798900917422163a6187900952b35642103765008f2ec03007bdf080091abfe65e1147a3008b3e62b076078fe008d118264e85d83100831cb4854e31b9e0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111859,0x89dae513695d29f0089f4bcd4992556e00000000000000000008537a7b1d0ffc2d0085b292453ba2bb8000000000000000000077b9fcee49fd7a9007d71f469c657317009509c3dd89ca7c4008f446b037e859f2009323f486a50b741008d5226552804a9d0091089ece8fe26b6008b02ee4edcef30e008d6af077315a9bb0085fe3e6180706170087f3493e6ac1a0d007f25943da36a35c0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114481,0x8599f8691592fac0000000000000000000000000000000000008122e2157a2047000000000000000000000000000000000000073c7c3a47e807d5008fda314a2b6c194008b1e813cafc2176008dfc598a4559131008922bb7de9a9031008bbf712f392f5f70085acaf398fd4baa00892bc66e3a4468700818c624b954bbbd0083b52c30b5f56c10079ba45bbd376d6d0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116450,0x8b930c94e6a93b20085e362337d0c4290089a8142616766470083e03f85473781f00876ba82482e971e008154f4aa8ac38b80083d494ab4eedc99007d102aa755fabe2007f479fc63f106f80071106d86ab2ab980000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 37872037914005792109153474706302863032911045285376434053334049876

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N57
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
