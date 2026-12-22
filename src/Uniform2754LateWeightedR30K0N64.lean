import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N64

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,64,30⟩
def factors := Factors.ofNum 4270 5170 4433

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d344be6e6c093d900d344be6e6c093d90000000000000000000d544be6e6c093d900d544be6e6c093d90000000000000000000d744be6e6c093d900d744be6e6c093d900cf95ee0a070b8cf00cf44be6e6c093d900d195ee0a070b8cf00d144be6e6c093d900d395ee0a070b8cf00d344be6e6c093d900d595ee0a070b8cf00d544be6e6c093d900d795ee0a070b8cf00d744be6e6c093d900d995ee0a070b8cf00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨50,65538,0xd5d307d752d761e000000000000000000000000000000000000d7304d26bd29506000000000000000000000000000000000000d7634f5882bf88600d90f97eba045ee500d507ed5eb3ba7d300d96a83fd5cb4fe700d5606d1286515b700d9e35ea4b6c1ee900d5d3898d300d85100db416ab856db2b500d731effe52c724800dba399f99db0b7c00d76f6f59aed918900dbc05b07dc2830200d1f86f0a09755be000000000000000000000000000000000000d72223ffa928816000000000000000000000000000000000000d779da1a1499117000000000000000000000000000000000000d7b80578622636200d576012e307379800d5481efe05d0aa300d5f32addd27943b00d5b60ab2dfa1b6b00d74ca581424d5bc00d72275dbff93fc000d7b9cb99510760900d77beac47151e7d00d91e7919a00059800d7c7535ddceffa400d91e8a5bf0a9a5000d3108cbf5474ae4⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨145,65538,0xd79f6ec74189dba00d756d1e45c6932e00d7c42c68f1313b300d7723741a454ec400d7d9571413981a100d7788c195cb342a00d7cc581a81ca00500d7552964c971b2b00d76a3e73931873b00d57a80c79ca7c5c00d37aac42ca3b87a00cf9206e21dc7443⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,68951,0xd5f1a63a1507bd400d5f84fc40f0f7a300d5fcafea41f200400d52f98ac0a8d40200d547b7b2784ad2c00d55576246807c4800cf7adb0b8aa07a000d1954e6af46240100d3053cc044ba85800db87f0a6689b0a200d7571e1e654535300db6ab1932302b0700d738c167533446800db385cde4b0323500d5ffab10b2a786d00d9de41d388c64ec00d55e2ed23fb256b00d9170005d970a3d00d329175f256dd3900d382ea901da81e500c9941b8aec597cb00d5ee6a5245715c900d5f513dc3f7919800d5f97402725b9fa00d52d23b7d7475e300d54542be4504f0d00d553013034c1e2800cf6f5bc05073ad600d18f8ec5574bd9d00d3025ced762f52500d913c4c03449c3000d75516aae87c1f600d7ffe2162ce362b00d736e0b80fcd43b00d7ba0cb9fd5c29400d5fc6f28e31126200d753af49e91c37a00d55bb9de0c6c74a00d58cabdee0c015e00d326378c56e2a0600cffc596fc07ef1300c97b3c900ba7471⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨624,76104,0xd3f1284fd224bd400d3f82eabcd099700000000000000000000d307d81ef03ed3400d31c0f2cef95b120000000000000000000cd143ed4320a88c00cf0cbbe92512a8e00db01d58baa2f2da00d5b3f5d58e3f51d00d9ae0ad55e890fa00d5644325c9ba68200d9488c93b84f88f00d3fd0629b2beebf00d7b75b63fba72d600d329543b8c5d7dd00d5acae6a94394b200cf7508fbc8491d300cf0edc929954e9200c5e34fe8795a5f50000000000000000000d3e9c072786e0bd00d3f0bd3bdba63130000000000000000000d3029991999a55600d316b769628142d0000000000000000000cbfd28570edd7d100cf0103ef66c9efc00d76d43dfa6bac5500d5ae7d96ed7265800d731c44efe77a8500d55f929aa7d568600d5d48bf5c227bd100d3f58e342edcfe300d53aa1898c24f1d00d323ec7862a31c900d333d116d7ea86200cf68c64c7405b6300cb7742acde73ce300c5851f3cadae60f⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨491,81288,0xd1a0cb8eb0d51e2000000000000000000000000000000000000cf92866c974a60d000000000000000000000000000000000000c9d0aecec70fd0a00d9043dbcd84d36900d3ad795c171add800d794f5370ae97b600d34603e1847eb0f00d71c524ec5efd7f00d1a61b54504f9db00d55634bc6bea89500cfae760a32adc7500d31dcf92d917cef00cb95be96c54104d00cb4988011bc50df00c1e73a2ce466d06000000000000000000000000000000000000d195589991cda32000000000000000000000000000000000000cf8342d89aac873000000000000000000000000000000000000c99a0098cc6793600d572572697f1e9e00d3a44646be110ca00d5216ccb73dfb7600d33e6b48cbc5eb000d397c4cdd45a3ad00d19a978935a1c1600d1ed746620092e600cf9edc0f99d2d9f00cf9e41853dcd30200cb775cf76d9c30a00c7cd218e27a32b800c183fbbe3a2b4f2⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨425,85506,0xd33a3a7383afb0f00d15828aa292b72600d1d1bee6f374a4300cfeadc8cfa4518000d13246c219ea10c00cf21d9e80996dbb00cf52491fe26f13400cbff2229a857b0b00cbeb173ba1f909900c7471d431a94daa00c507f8dcca6d2c200bd49c81868a593f⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨292,89310,0xcb57e7cb53f992e00cb622981d83fdea00cb68e600187dcac00c7c35a29edd762a00c905d098508d20500c91a67fb1d89be77ec108a7383752dd400c3358fe438c63c300c39ad29798224a000d3374fc32ab809200cdeef5ab596430c00d1b3be637001ed600cd4e6a448d3bea400d109b467357659500cb6d7ce2d22717900cf079c814adaaff00c92779036f15dfc00cb404176387218c00c3d8cb802f4d56100c321d924444e28600b9e63bf199807c500cb58c0e15f2ce2200cb630297e3732de00cb69bf1623b11a000c7c4f0b11cdedd900c9069bdbe810dde00c91b333eb50d7c07ec10d87984ca5c7c00c3372b7f01ef4f000c39c6e32614b5ce00d18fa8600bb91c900cdeffea17052c2600d11965340953de900cd4f1fbfff52e2500cf58eee89193ac100cb6e55f8dd5a66e00cd59abfe356012100c928444706999d500c9ad7f4563d0c3b00c3da671af87668f00c180c92bb97b8b700b9eb0e16ae419ad⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨402,92103,0xc7a641ce890b54e00c7b21f668d897e60000000000000000000c51f5f44bd24d8a00c549926b2ee365d0000000000000000000bdc51d532fb52ef00bfaef0e689981cc00cf96bda533b2bd200cb3f53c725801bd00cf142273911cc2d00c9a2248126c11a900cd46d6c8693f4d300c7ba60dddfad5f200cb41118b0c8d36100c565acc3e54491f00c7a5779ec3d294200c12dc5e88c2cb8c00bf994009916982300b7487e946c9f34d0000000000000000000c7a80b09ed98df100c7b3eda717609050000000000000000000c5209340ee9562d00c54ad6b318397cf0000000000000000000bdc1216c2f97cce00bfafdadc81b0fbf00cf05a712c10e06900cb40aa8c1e3756800cd65741d0008f3f00c9a3e1043d9743000cba8f586139455800c7bc3289f92a6ac00c9a4b3f5f10df4b00c566fb6307a8c4b00c717938ada706c000c12e61af3375b1300bf11a814280c7c800b733aef27bdb89a⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨466,93280,0xc5072727934493b000000000000000000000000000000000000c183a5fb3f957a1000000000000000000000000000000000000bb85f3c48f015d300cbf8873e3d106ec00c78a0948a474a7e00cb52d61aca2484600c5fee49b2d4da5500c98e44468ccf15c00c50cd60510ce52400c78832996a999ed00c1b090b2735142400c5059a78e2e5ff000bd4ba17f77af31000bbff0fc02e4669b00b379db6560d7f5d000000000000000000000000000000000000c50de548f313fb6000000000000000000000000000000000000c18f4b92f9c8713000000000000000000000000000000000000bb9981009066f1700cf1d563caaf8f3300c79374722fea08900cd7f424cad44edb00c70589a7d34585400cbc27b1a0ca4fc200c51398bfc30a7ed00c9bb9dbba7a362f00c1bc51a8525f83f00c727e6895c2546400bd56dbb81db0c4800bf210820682bc2800b36f6bb68054ffb⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨964,93708,0xcb5bf034cb6829300c3f54400f4f827100c9d11154da4cae800c343c77ed473d7700c90f5b252a4a49c00c152f4767e7f67200c706eb560f0d36100bf08f8f9d79571c00c34eae9cefdb7a000b9681cefd31105800bb45d75781b9f5f00afc0950691bf3be⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨594,99337,0xbdb14fbf61b63f900bdbee67473a486300bdc7d32b9bee6b700bb0c825c1607bc700bb353a9e8f5027b00bb4c6e3866889ac00b3765048d85884f00b57af1c6c6ffe7200b5ef27cfa85cbad00c71a7604362e31d00c183c6f32d8e63c00c563be5b6318c9600bfd6cab445d8b7900c385f8abeba47be00bdcde7bb4fea5f300c160fddf2ba0b3300bb5b274730b039d00bd9f8d8f80edd4700b71b238a3d1bfc700b5b3be0112346a100ad4fac4a11b6648⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨320,100457,0xbb0e9423040fe0800bb162e4758de9440000000000000000000b76435793675bdf00b794e6067cc32cf0000000000000000000b12689fb47c194800b30a360d9e44f0900c3637eecd36b85900bddedad613c176000c1bb997d275e49b00bd2080501ee54ab00bfe54dceb22514200bb1b794d3f2b72d00bdbfa80d2f72de400b7b5499e078500c00bb1d84c10a2447800b36f7ccb5f34df500b324febf7aaef5300a999e852e634883⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨378,100616,0xb75c8e4e42e3d1c000000000000000000000000000000000000b3eec2505c74012000000000000000000000000000000000000adf3d77b26874a200bfbddce084ebbc500bb29c807af5416600bf1644c283c18b500b96781113fe085000bd31f07118d35ac00b763d6b5359bb3800bb1cd8a8631a4f000b511eb2a45a5b5200b76de116d2f53c300af9be1ae8ca7e9900af679298b2a09b400a5cd7816625d886⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨457,100858,0xbd1bcc8ae94332000b7774647b7887f400bb6119c7f08c5fc00b5c35bd12a32c2c00b981ae1f3aee8d600b3ba453b3367e0d00b76041e8d220a5600b14574ee2053be300b3abf4564dbd2fe00ab9c2fb2cee07b500ab9a50f4d67465000a1cee49a6c5eb33⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨318,101999,0xaff556882939f3400b1027e7e11f87f400b107a227831dc0700ad2d9c8fc173e9300ad5ba217dec877300ad75db0c9d114c27ea586209cfb4ba9e00a795b682ce9488900a90aa770bee067500b96a895bd4b557500b3d7f57c30c73e000b7bcc19b6b9ea8900b3172df9383f95300b5db39b388fc37900b10b2281877b1fb00b3a300f98fcb5d700ad867ed9b73117500afdd8ac06cc102e00a931b2df9ebfe0b00a7e1ab5b42e6951009f54658a3e22e03⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨290,102933,0xad37ed22413709400ad40b54c4e5e99e0000000000000000000a98e86c0e25499000a9c56816ad315d30000000000000000000a3446a9626b3e5300a51fbf79deb50f900b5c31e9f3e64b8200b1224d2d654002c00b512ac8b9f13c2700af554e49fd25ab600b3250a6080f1d6c00ad46d2818f396f100b107263193626a000a9e9eb11bbbd2d400ad455e265e89b4f00a58df834d6fa32200a549435c00ab62d009bbb15ee3e36c11⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨349,103055,0xa990b6d51b7dd1f000000000000000000000000000000000000a714d5fc4fface8000000000000000000000000000000000000a11601172074f9600b319af95382857100ad67d60c7d3a9f900b1573cd19d557cf00aba7f87f5ccc37d00af701cbaf77928600a9991df9e640feb00ad4e020dcd5726e00a732ac73d967ba700a9a1bda4dad48e400a1c239bdf6fbaf600a19b3201b7aed4a0097fe66777289368⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨414,103238,0xaf657303d06921400a9c47b137f4e6f300adb2835db705f0a00a909d26590b348800abcf9d11f1ebf2400a5fcd7b1f79320900a99dbfec87a2fc900a36e2aea4b2260800a5eca3b38bcb152009dcf80420f91038009de096d238d667b00950af594bb9bcc6⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨275,104256,0xa322c5d8684291e00a32bc69acbb3bb000a331b04dff4fb47009f5a330b1aff839009f8dfa4efbb5958009fab7afa4f300267e97cdd52c3dbcd3e0099d3a0b4c307b51009b318dcba5eeb5a00abc89b44eb04cf300a71d012e40f6f4900ab122516b5233e000a54a15fd395610400a91ef9e0f4fbb4b00a335b7940ef646200a5f1070fee72528009fbe33a17f17aa900a318d3db913d833009b5d7599607b3c2009b2748036dc4cab00919869709b6c687⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨258,104982,0x9f6e7a1da11e7cc009f78a2b9ac0ebd800000000000000000009bd1b6cac55e86f009d0801294c822c300000000000000000009587590c74b2b1c00975373327ecaca200a91d2af95a1989700a3609fda4f2581000a754c029b4e653000a196fd40831198400a56557ccdaf59cc009f7fb51a0eeddf600a33c7041815fbb4009d1cb7eb90457f4009f84e9be2d90e160097d077f4e075f6400979b7134a46542c008f0f90c042e1ac7⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨315,104889,0x9bddcc13a2dc8610000000000000000000000000000000000009948da0ac804cc10000000000000000000000000000000000009354d7647a22df100a5671b9009dcd53009fb97333cf44be500a3ae4c4a9e55912009dffc8fa00446cb00a1c6c2eae1c4a94009be79b3e4d92dd5009f97f94ae1dee0400996b0f6c7c16560009bfc797e7d397dc00950df9323e5a61b00950756f54a60341008b3fc6baa12a5d6⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104904,0xa1ccaafeeff8f29009d18fd31a15cd5400a113cae3b37162d009b456bebf6a87a7009f2289cab22807b00993433df3534a92009d00fed807f70310095ba58d1275e07300993235b6d31c97f00911ee35fbbaa9f7009138529ce79c29800873e2761c041099⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105491,0x9558ccf111f79520095633dd9d1ad85900956a359db65653a0091969a7d833d08c0091d2ef350ad70ca0091f50a6cc1e967a00897898f78a5c8f2008d03715ba2f1076008d5641f84adf8d6009f1c5f2f779ba780099598dea9116a8e009d50fbea1ae277d00978b0c85fe9d9fb009b5ca3654e3fb4300956ed2e199c016800992a9de9289f88b0093053cc909cf36f00954cfbaba9f52af008d8ac85c4eb872e008bc33d653d54eb0007f85df0f910322d⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106090,0x918d07066439b7c009198c7f987b038700000000000000000008ddbca410f18830008f11f4977c962ee0000000000000000000854f75bc8418cef008910ea20299f033009b47849c07f076600958c8f8bbbe04c700998213efe3719c80093c33d9a3be0c2800978e3bff9c81a710091a0d7e437ffde400955820d410ce3da008f2995436b6d57000918e32fb185fdd40089a024d28b1499a00851997884dd5713007900b5384cbe751⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106370,0x8dc8efd7337fc990000000000000000000000000000000000008b18350e60c6d5d000000000000000000000000000000000000815235c0c6ff6bc00977524e03375c5b0091c34565a14d2f70095b64c04d1134ad008fff71639288e050093c1410900e2cf9008dd38ac3c9afed600917e0b24a9dd5af008b3de906da6c15c008da17bd714b72b400853f732b9cb9ca9007beed4477b812c700000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107334,0x93a15fc1383fab4008df6dc40f3b12790091e3ebdc64612a4008d184e315e5c3dc008fe316cbc1f4eb90089ec7db0fa0a788008d82e42fe9768de008726e7d8e52cde400896368bd1ca141b007d890fc1f6654a50000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109896,0x859f2f2f625d10f0085b5f475022d4f50085c2d9027fdf98800812f3144521aef8008193abbb647a1850081c5236244edc1b0073e5aeea8554a44007928f57667dea27007996875b03f52c4008fbbe884cdfb784008b08c36ac164bb1008df29e70190ec4a00891bcb1f38974c4008bd4d597722a9850085cba1f07d97c9000894e2fd15a501370081e463ab46051ee0083b1933d5db23e50079d74e45bc0b44a0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113322,0x816edc8e581bc72008182573f03ded9c00000000000000000007bea145f7547316007d51de48a91f99100000000000000000006f6dd6547ee604f00753236f5081fd8e008bb03ec1aaa03300085fcdea02fc70380089d512c2a4479920085063fbe887cdb90087a54adbbe1eab200818f409c050c57200851fbc5c008bbd5007d8b068e77d59e5007f92c10ef91a2830075e5feea9407baa0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116040,0x7d41cf6aae1547c00000000000000000000000000000000000077d2d7fcfff66580000000000000000000000000000000000006b793d6b569b5d5008787ed02e90870a0081c8aa0f46b45a200859ee6d64244d00007fca2307dc12c50008369ee020e15040007d5013150c04833007fe39a239fd35c00079399bdd9db40e9007b6626f915c8ecf00716e1296f17648b0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118010,0x8352826573cbb6b007d878262f2af18700815fd782557a60f007b80c12f4bc373d007f2b41f7f4e40c0007910361145a4ee4007b80ebc9d1028f60073b9ea33784c96300770f5458230ed8c0067c2fb4e41205400000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2858516928555847188425627279746847280610497540704580619442466042

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
