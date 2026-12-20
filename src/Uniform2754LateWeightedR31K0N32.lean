import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N32

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,32,31⟩
def factors := Factors.ofNum 5351 10066 6042

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d53c237305be85d00d53c237305be85d00d53c237305be85d00d73c237305be85d00d73c237305be85d00d73c237305be85d00d93c237305be85d00d93c237305be85d00d93c237305be85d00d18b2c4fc72e27500d13c237305be85d00d38b2c4fc72e27500d33c237305be85d00d58b2c4fc72e27500d53c237305be85d00d78b2c4fc72e27500d73c237305be85d00d98b2c4fc72e27500d93c237305be85d00db8b2c4fc72e27500d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨580,65538,0xd5bff5bb68580e800d5c0b41edcc42810000000000000000000d720fb35597ac1300d7238f415e717a50000000000000000000d73c4d9cf36463600d7501d72702aa6700d9051396f19293d00d3fb8d4ce27266600d95c77fc4f85d1600d552dad7f84cf7000d9d06a0af93875c00d5c135d4b9fa4b400db34439969002f000d7253218f40f4e600db8fe300f8f968f00d75c3d739c4436900db9d13a5a56e5f100cfc5d3463651ce30000000000000000000d91116344284fc500d9118b2ccce40660000000000000000000d96026473e56cf200d9635151433038f0000000000000000000d9809c7b92043a700d998f48c552598300d75dfe71895cdfe00d735990e0489c4800d7d31c4470207b400d79d4903d3d893f00d937208ad52f50000d911daddd0b471300d99c750f854471900d96553f949f7f7f00db09ab17dc0f97800d9a7da9fc5e5c1600d9fe9ad2db0d92e00d1d47826c362585⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨734,65538,0xd715b1c8f9f7445000000000000000000000000000000000000d5e3b3b83ff1bdb000000000000000000000000000000000000d38e91c74f3572c00db18735344b505c00d701a3f45b0557a00db2f80f093bac0f00d714d67c28cb91900db3a742140e0ea100d7169d148ed2a3a00db2b3fc66705d7500d5ebfa717764d2900d9bca2e49bde61800d3e08c7661d671e00d3e2ff673ef328a00cb9938c99134f68000000000000000000000000000000000000d9528c6181b74cf000000000000000000000000000000000000d92697ab9ca4dd7000000000000000000000000000000000000d5e1d7cc9b77d6500d97c8f7dbc1071f00d93a50e02f4954700d99c73b0131645c00d951a699cac817700d9ac145ba12d48100d953ad8090d01b400d9988830d493cb900d92bad5f17be09a00d92f367b3e41d9e00d72349b22d65e4f00d337af9aa4312ea00cde32c714ca2a5a⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨520,69741,0xd97c02ad23a01f400d927c94da078dfd00d95bd9a5c318eb800d90939118caaab500d925b32082c157f00d7a4f8745c0520400d7b17fd3c2b7bf600d70dcc489e9c3b700d5c90b8352e640c00d354f42aeabdadd00cf20c28d019b99200c9332ddeb10f3b3⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨388,77789,0xd55ef64a4f0090b00d566690a68485d500d56b4d56fb21fbe00d339de89d493ded00d3600539122647400d375c225835b4ca3ecb4c0a08144a7aa00cf122f484a7415f00cf7bbab6ecd744f00db9967ff0f613ef00d757746b3c825d400db4bea9f38b6f2600d70fb3a6940bc3f00d9e4dac4e7efb5f00d56ea285d43e3a600d92ca37d1dc35e200d3838d728fa6f2000d5fca668a55a0dc00cfbc52d4f7f4cc500cd8b1777c551bd800c527af7bd3bc06800d55fdabcc16b5d800d5674d7cdab32a300d56c31c96d8cc8b00d33af7abae0ff6100d3611e5aeba25e800d376db475cd763f3ecb580746d64ea2c00cf13fb6156ee4f200cf7d86cff9517e200db1abfb4c9d4a7200d75831652be4ce300d9cc8930252754900d7104e5f67e8b7f00d951ae4023f843100d56f86f846a907300d7a579814493e1200d384a694692309400d567cd90f04a1f200cfbe1eee046f05800cd0b76d59c6448c00c52aefd5a2a53ed⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨619,83489,0xd3055c06b7a547900d30ad6929674f360000000000000000000cfb486b1356ee7b00cfe7238bc53ef020000000000000000000c7eed1b4eddcf8500cb48e49cb91652300d96f9fe202d91bb00d52c3e8e61023c600d91518ad9f15c5600d3b827e882a8e5500d774fee608ba16600d30ea215a6e49e300d5aa0be51895d6900d10453b7cae41f500d34e1ba55b5bdf000cbf3a9b166fe56100c9b0908d98c1bdd00c147fd70fc515e40000000000000000000d306bd94964d18900d30c3ac4a89a16c0000000000000000000cfb767a726f6c7e00cfea1b0b9241a4d0000000000000000000c7fd27d25d875d500cb4c5011548c17300d7fe4b05f2ffd5e00d52d9e3d1656aca00d7828c0b80d95ec00d3ba40deeda6bbf00d7051af6176b7ec00d31008146a02e7c00d52c0317cc7dbd200d105d69e5d8069a00d1d9f1c20ff90a700cbf76be18c1767800c9338c060214fa800c1494b14ba7f6ee⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨659,87135,0xcf65a215f89b63b000000000000000000000000000000000000cd21ef4b75b7fdc000000000000000000000000000000000000c58eb1b326ae46900d71891fb31b147200d1c2aa64d05ba9d00d5947cf801cbcfc00d13b129641f7a9500d50216eaed3e1d100cf6bed5d688b0df00d314457835e11fb00cd3f350907c244900cf86cd6ad6ac59a00c7c62cf5486224a00c5e004c2eb092cc00bd27aa3fe0b947a000000000000000000000000000000000000cf6889076dfee31000000000000000000000000000000000000cd24b0a3f25bb7b000000000000000000000000000000000000c5990383172449d00d586a0303e7704500d1c5eb42d24abe000d51b14141f905b500d13d6f63d60df7100d36a9b3c75bc1c800cf6edaed741fc3900d186aa467b12bb500cd421137ad1b14500cf16bc55d81422f00c7cbd35b3ccc65000c559194b56c1a4a00bd2a6a0d9232508⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨722,90009,0xd30c964c35fc14c00cf34390bbcbc03b00d177965d5671d0500cd9e0e907cde07500cfc9b3048ea25ef00cbc0d9cbe1356a800cdc9675162d623c00c95c89aad19fba200cb19507fb7ec04e00c33b212198ecc0400c1459d0f5f0399000b7a0b85767d5427⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨601,93018,0xc7cccd9cb89bf8b00c7dcaface42611a00c7e71e263b6098000c502b29c8bedf3000c533fbace3c4fe400c55010b4c931c7a3ebb8951e9fc9722d00bf0f770827843f000bf7103f88bf574400cfe6d8d0cb5ee7100cb7cc971d62b97200cf4592c64b5c5fd00c9e93062242933600cd74fdbbd20341a00c7ee39867fac87f00cb528a59629924700c561e29b7d5fb7600c75709e9f19e91600bfacb79e0ecd16b00bd7bff5a3fc0f3400b50cbf1c8145f6900c7d0bdf36271ff500c7e0a0038dfc18400c7eb0e7ce5369ea00c50614cf2988cbe00c5375ddf815fd7400c55372e766cca0a3ebba9178e799103100bf14b7e596fa38c00bf7644d5fb6b6df00cfdf053394d9aa000cb7f63673296dbb00cf42830936345bc00c9eca522327242d00cd73a2bc748144700c7f229dd29828e900cb556ca5addf68c00c56544ce1afa90800c7657e35260ae9f00bfb1f87b7e4310800bd862d46de46dae00b513c5bc4fc3c10⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨565,95569,0xc3ef5f52801c05400c5000b3683711eb0000000000000000000c11c4752d408e2700c151e545c42a3260000000000000000000b92aa5c8dacb50f00bb52e8f0691a52300cd15acd4a04e47d00c7ad812fe6a999c00cb694bfb2fc84ae00c70bf8196dfdbde00c99227f2f843c2e00c505deec55b72fd00c76951a664f197a00c175b9aa3f34f1e00c3938f4313942dd00bbf425c28d78c5900b9d7269515e79c200b13c444220f010e0000000000000000000c5011336804874600c5097a6c6fd4c9a0000000000000000000c12c0a8f92838f100c161edf40af6084000000000000000003eb97ff2f64d40cf700bb70ffe85afca7400cfe00898546154200c7bab1a9eb29b8000cf384c3536e559200c7148ae0861f1ee00cd5b9d97fca852600c50f5613b21377600cb38511b9bf0f3e00c185ee6982125ea00c75cd42d32c46d300bd099d1fb1be7dd00bd9740d18dd71af00b16c7692a474b01⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1260,96789,0xc10f3d85168d2c3000000000000000000000000000000000000bd55d71fee855dc000000000000000000000000000000000000b5d399597c4ec1600c92df03c40a95d300c3d08adf8c7b30f00c7847fb05ae78bb00c31ecc1da201bba00c5ad1ed831ef2de00c116766c026387b00c38311739d025fa00bd8acbf86d0d8dd00bfbefb08c1ed9ba00b7dbda9e7c56a9300b5f8470535554b200ad2e9a6b9a5ada3000000000000000000000000000000000000c122fd87c011b02000000000000000000000000000000000000bd7908d27edb00b000000000000000000000000000000000000b74050e53157ada00cd04fd4f94c465100c3eb9ceb93a407e00cb4fcf7f281374b00c3309b566cd45a100c972ec514fe986000c12a60ee6c534ea00c74e92edb70f35600bdaefccf872a6a600c3825c6d29e0aa200b9161e7db8a7f2400b9b3e3237881a2000ada940d232a12e0⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1435,97276,0xc916d35115e489e00c10e9110f5e912000c764e731943030b00bf4eb1040361d3900c5874b6a6b2bde200bd46b6613aabc9500c35af2b233ba33800b9c8cb1eb5af95600bf7bdea56ffc3c700b3fd4771593f92700b59e7144e1778ab00a9864067cdfbd0c⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨840,118659,0xbb402a3aaeec67200bb4d0d9ce1116a800bb55848db6f2eb600b7284987f5b0aed00b75f68393ce50e500b77ed04dbc95e6a3eadc5b791a8970bc00b11dcae5b16d95200b184c517476766200c57efa7d5bf2f7800bfbd1750077a40700c391f0ea9dae77700bdbea134d0e31fe00c165e2ddf53f09600bb5b48e0349019d00bf01140746b86ba00b792be400b1472100b9c1a84692306be00b1c3caf90e6e0a200afdc613e0085d2a00a5d0f46465b88e7⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨287,115756,0xb74a5a4bbcc07ec00b756ac581efe5f70000000000000000000b3491683f5ced5300b3859c4d13c7b2a0000000000000000000ab2d36c3f50aa3300ad58cbbd33e8e3800c16e75823ed1f7b00bba609cd74af92d00bf8a3f71934856300b9b2f626d4a765b00bd6ad4a6025f73b00b75f486ea70b4aa00bb12c0aa37a7d9200b3ae093d1af5aeb00b70d8235800efcc00af016db97aec53d00abf51d9058b589100a1f9d1eb0a72a8a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨317,113920,0xb366eadade9feb6000000000000000000000000000000000000af8b330152f9a47000000000000000000000000000000000000a7c20b5e479671000bd6f4baed6b924600b7a70584602754500bb922ccf647847f00b5bcbd1621571cc00b97b0e0aaea990f00b371042c71bb61800b7270290b7f848d00afc764a4db371b300b329a7849c5516700a9d88302d04a13f00a90e3a1c2d3df16009dce065df814344⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨349,113095,0xb980044592a470400b3b84f56528b1ad00b7a71f64b699d5000b1d1aabd6d0bb2500b58ff41f237e7e800af81c51ee376aaa00b332abfbcb0190c00abc0cca0a0a6b5e00af20c244bb8c57900a54eb4b39faedab00a3f791afe79d4c000994f7274000fd14⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨314,113883,0xab67a85c13885a700ab754efc1ff22a400ab7e46279c886cd00a74698c7e82d93600a7860f4ff9b747400a7aa385d4a4f3313e9d8fd5eb5a494b100a11a3a0dfe0a4ea00a181d65c5d6357f00b59720c3f27c5e500afcd929abda409300b3bbac3a6a312ab00ade122e4a5e302a00b199ec0cebef61300ab8461d6ae037d400af2bd27b981bac700a7c12a8ec4012b200a9f295a3105aa2a00a1c13f74f81319a009fb3f2633e6cc4d0095b36eec937e23a⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨262,114955,0xa7733e917e8eadc00a780c4e52d0cd940000000000000000000a35fc13c4e2a1cb00a3a445d95e9955900000000000000000009b26cdfe9cb5982009d591735e2f493700b1a693d6f58863900abd99d14ac4fb4300afc8b30b6574ba700a9e9ebae58da6b800ada45d597f8103e00a78a3647f5f7da800ab38dedf61d3c2700a3d213e7e1092fc00a7223fb491932f5009f0198dfe4acd5b009d02534bf981e1e0091f6caeeb1259e3⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨284,115245,0xa38d6f3a8571f880000000000000000000000000000000000009fa05b214c1782f00000000000000000000000000000000000097c5740c9714c0600adb5aa46d2d30fd00a7e6f12f3a55c8f00abd8b1040143cd200a5f82d9ee3f43aa00a9b520c1451344400a398a7ef60c184300a74a102b392e77a009fe3717d4a0b92200a33dd15d56b0ecb0099dd8f79cf5c81800991e1075c7c547d008dd6d1f167e542f⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨307,115398,0xa9ca1f07f4cd7c500a3f9fc7d186592900a7ee0043bdad7ff00a305815c80dd86c00a5c7378d5fa3af0009fa50101db92a2300a3526f466c2d029009bd74da82639d8a009f340f95488c41c0095566c6ead5df9100950f4d26a04134100895d82eb9565150⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨257,116450,0x9b84c7e7e080184009b93adb58d5b062009b9d768195a722b00975898df96e15d400979b3e0cde7d4860097c13746ade532a3e8daf148bcd9a9b80091266540a4e65f00091906528fb0463300a5e0c9f38ef7cae00a10693b5b75c0cd00a5000ac1b6e759a009f0b488e129a53500a1cd6c97762244c009ba42101f2ce92f009f48a8d930e9f770097d9500474f158c009b0b2005668127a0091d1448fb4ae27e008fe2a83df615c480085dbabbd4092fd6⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨208,117392,0x97909aa55ccadb000979f47250b180d7000000000000000000093755b571fe3a080093bd70d107a874b000000000000000003e8b445069167da03008d6e02152ab848300a1ed60b28a27485009d0ae19cde090b200a10512a3d0e7c2d009b0e40db8b5b34a009dd65e7e26949080097a9864b15a95b0009b56eb95d1bfaeb0093ed9fffab443f0009738eed8bd662da008f0e8cf5b86e3ff008d2416f6bc4bc70008316f4e9db580de⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨234,117409,0x93adc9dc7745a630000000000000000000000000000000000008fbd18f0c648a7a00000000000000000000000000000000000087f6f67566a1dec009dfb07d59c4140d009910e2db658765e009d0cd6499cdc0dc0097156d5664877040099e8620f478c2d80093b9edd71e555d300976ad8a59560bc2009101ec02f039bde0093599d2d0d5dad7008b00066141eccd40089460dfdc992aa6007f0944d14037d92⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,117288,0x9b085e45b84cd5900951b1ab2b51fd5e0099189bdb1acb7360093201f0d603e0680095fd95f0a54248e008fc98934edd3c100093764e8ec25d1bf008bfc700f1402265008f535aca5c2307800857d26dc5d35d6700852d354fc6f01c4007987f4d924ee0c2⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117868,0x8ba39868b84459c008bb3186c17de3e5008bbd707989276460087742a569c8f5900087b982a41b350e00087e0b6627643132007d555794825c850008130f09a4daeb9100819ef72820b78e100970f0e03c52e48a009121319b78510ef00951ce488fb19b8e008f228028a7ef7a90091fb8092b227d67008bc44a191a65fb9008f65da10f04a01a0087f9595c8cc20d1008b215571a40c7120081e4bfaa0727285007f27c382aaff5d8006fbe49f02271118⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,118459,0x879c83cf31604600087abe676507db5c000000000000000000083739a6f2ce906e0083bf3d79541724f00000000000000000007909115edb52f19007d321573144f37d009308f997094441d008d19ba5f105bca900911549b0f106eeb008b1a0126147b5ff008dedc3515bcebe30087b6809a3893d68008b625a0156839760083f0fe5821fb1e7008737a4337071c04007de92d132e29ca500757d0e2d8dafdf8006750844962f4c06⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,118477,0x839f39d061cf1b50000000000000000000000000000000000007f8f66d6268f0960000000000000000000000000000000000007505a045faa684d008f01b1364b73eb9008911f4ad9b15251008d0dd2ee7cdf2e000871293df0f83b710089e1a5f4e6f85610083ab853f0c938f700875af3969ef95bb007fd860f2bcbd76c00833122f3b3b55220079641e28e75f089006b687399a254e4500000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,118764,0x89f3ea5647769e300850974c7bc12f670089048c3b5f059870083085e8d6eedd320085cb419443c3521007f927b448ce6dab00833e497bb033ee9007b8db45a3e673ad007de9852756fa85f0071300e9f17af7e00000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,120567,0x7b33f2b1adab961007b468e963848ac0007b5117eb16febe700757b196beeeeada0077014d23b9ed0b3007722a82084d6326006777b4a686f33f1006bcb6e7ccc57921006d3a798c875e35a0085d8b048966744d007ff2bb9fdfade200083e1fdd9d29ec57007de2a6828f9ad4b0081951f4b4985bbe007b5845d346e1196007dfaf5de60cd4a4007737baa5dfa757c00790ed9c398ac82b006d6c9572a4d519f0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,123315,0x75fd4cae195738800770dc02284474d700000000000000000007115586c75c72ca0071900ac3778a6e80000000000000000000631aff57f5bbf750067d9c062955237b0081a3ed2d62be8bd007bb6b6ffc48c44a007fa168d5959602300799c48ae8f7d40e007d52d260be2bc92007717bea46ac87ab00799a6d64664cfaa0071db8cd85052c220073d4a2b97963549006977f2891a2c8150000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,125688,0x71a302b1e0604bc0000000000000000000000000000000000006be4d22258691310000000000000000000000000000000000005f23d16ff7d156d007d61962a2cb8e2800776e4d4ab756d01007b58524abd6835f00755068207df68b70079103f19ddb814a0071b81183e8c1ff8007541e7741a361b8006d59f08db672e2e006f8617c8b48b8a600651b2df542555bd0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,127728,0x791d4136c2963de00732564709c5ab36007710c1427505484007107c943568be730073a3badb011fc6d006d4b00966975d12006fdb6d367b590bd0067b3cb9e0b8a08a006b19956341af078005b5cdca2a550bac0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 8357683174077375355168232443419108847822905656874945925100458

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N32
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
