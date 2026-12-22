import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N49

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,49,29⟩
def factors := Factors.ofNum 4932 8418 5500

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d508616595281ac000000000000000000000000000000000000d708616595281ac000000000000000000000000000000000000d908616595281ac00d14a79befa7221800d108616595281ac00d34a79befa7221800d308616595281ac00d54a79befa7221800d508616595281ac00d74a79befa7221800d708616595281ac00d94a79befa7221800d908616595281ac00db4a79befa7221800d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨282,65538,0xd72b481e84368ad00d707923bd6414df00d78f6e33144e35600d75fda92aa7bb6800d90a1c0f481228f00d7d2749fe685bc400d961148f215115e00d930adbcb51398f00d9c84c7c0cfdab800d96b47a066be01500d9bf708aafb3be600d3438f990fdf063⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨221,65538,0xd9277f94b70094000d9298fc60f7608400d92aeaacf2064af00d7ecf216c51c5e100d9013e62ba8b25300d907617b260926800d356c568cf0cc3800d57a94ddb2c05ae00d5eb098f17b9dda00dd2c24a2ea1828200d913c7c58631b8e00dd4547ca67a774900d928d280f4d338e00dd51f1b5a7300cd00d92bd7047b3c3c200dd43774cde8e8d300d90b46711cdf1a200dbea0392e1b876b00d717ee3d43f2c0500d75351161679e1d00cdeb80dd75fb36a00d927b2ca32b6ede00d929c2fb8b2c62200d92b1de26dbca4e00d7ed549172297f800d9016fa01111b6000d90792b87c8fb7400d357f48460523b800d57b2c6b7b6316d00d5eba11ce05c99a00db54947ad60675b00d913f41d5c6a4d900db71a1b4eeb513100d929033a965ad1d00db80ab8fa25628000d92c0a39f6f296000db71320aefa1d0100d90b77ae7365aae00db177ac759e0a4e00d7183a0428441e500d56e64626c48a5700cded70d4e091838⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨235,69399,0xd78526bc1e0b67a00d788f62831471510000000000000000000d5dff1508c069a800d5fae33050dfa7d0000000000000000000d13091c2c5f28f800d314099cdad57d100dd3672b2067a94900d90f7628d06092900dd1d2b91a20183c00d7eab4d9e210d7f00dbe594fc91c46ae00d78b9320e615efb00db6c44a1944607f00d70630b1455545400d992430cd76326c00d37729445922dfc00d352c5427b0bf5b00cb234924c9757310000000000000000000d78524cbafc193600d788f4cf56ef8620000000000000000000d5de76685fb798f00d5f96c3ab804bcd0000000000000000000d12351b11deda7a00d30d80eb370e1d500db63d0686d266c900d90fc2dce52555800db47dfb08adf8fc00d7eb1c0de491d8600db1801d2004218c00d78b922f509cc8c00d9a5fb080a2b09200d70576771c245f900d7d312fc7aa368200d370aedb92ce28900d17f53f0258c9ae00c9ed1fd3a4aa672⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨222,77050,0xd573a5ddbde80d4000000000000000000000000000000000000d38a8565866e623000000000000000000000000000000000000cf173a803d1b52200db8e72c2dc1ebb700d74fc8a982d2ed900db47bc22268b7cf00d70e0f0b3e7a65d00d9ea25c84eebef800d5777860968bdcb00d93c60c5ad820e000d3a066d69deee7900d720dc2e65883c300cfbf90219ee2a9e00cfa8f274c2658b700c73ee30bfb57255000000000000000000000000000000000000d5710fee453d5c9000000000000000000000000000000000000d383a29a86ff9d7000000000000000000000000000000000000cdfe8d2e5bdd09b00d9cbeaaab93fe1800d74f6f924b7a0e400d97bdfde44e300200d70d46258d6591400d91d0c4520f511500d574e28b5013c3600d771f24250645ba00d3997bd307a5d1000d5532e200aaa91000cfa676d67e8e81200cde800603b2577600c70a62dfa54c77f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨345,82705,0xd7b9594f0b853e900d53577411dea25400d75301ab38ec0a800d3ca7325012658500d5d1ee56760774d00d31cded7c77e87200d50ff039e4ca7c700d10e1ae4df2ccb600d1adc88eef09e1100cb9f5b6a219fa3d00cb0cfd67c858c1a00c30030051ec05f7⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨462,87118,0xcf671c51c89671000cf7130e9b733af000cf77cfc5df7b8f400cbfb7f4c3ce3a8600cd23f1730dc369100cd39b4b4ef0c3dc00c52b2375a054d9c00c77cd9f894a6fd800c7fd6d9d0453c4b00d72a19e9458e69a00d1ded09339fcb5500d5acc4cbf25478400d14d5165cf25aba00d50ef233baf821500cf7c52783e5340d00d31a4fd9019235d00cd478406e35a52b00cf76ddfd811353500c9260f2154aafcb00c7702bd84b213ed00bf240462175e47100cf6a3822285af2600cf744cba16f830800cf7aeb963f4010b00cd00dac4a78dad200cd270c9196df42000cd3ccfd3782816b60c5400793934c54000c784217855a13bc00c9025a8e62a701800d701f9469f07fd500d1e250ab05f1c8700d5752890e30a37f00d14fcd849858f1300d3d9d0cf7318b9400cf7f6e489e17c2400d1f211b1ea6669600cd4a9f256c762ba00cf507ea8668134400c929b2e135281bb00c73916d699e677a00bf3098fb0fb79fc⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨475,90220,0xcbcc7f90b35ca1200cbd8a5f5f9a24420000000000000000000c94c162762ba9a800c979e8871f3a44e0000000000000000000c1ed7abb1d962bd00c3fb443d6c9698000d39c473c3b4a6bd00cf467d915045f3400d31e5575118b7b500cdb670b56e0d5d600d15d424f9f978fc00cbe118454adfb4e00cf64ddb7a6da41f00c998628b85fc68900cbef30cc05b08e000c56a10b7618314000c3c3ea3a36a789400bb67d1b4d5350400000000000000000000cbd4b3b02632f1900cbe0ec7ca0970540000000000000000000c953c97542c566500c981db93bdbd8dd0000000000000000000c306504f0c4cde600c506ece5a12783c00d365a9b0dd878a000cf4b7b79a48263600d1f3aef06d8ed4900cdbd622dcd362ff00d131fa4196fc7b500cbe96b55a7f634e00cf3ad12951e23f100c9a07e0b6eafb2200cbb942a45ebdfee00c5740b22f10a5dd00c393d40b4e14d2e00bb69a4b479ccebb⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨538,91716,0xc92673855142046000000000000000000000000000000000000c5bf7d4b972f73a000000000000000000000000000000000000bf9f68fdfed9cff00d10b5a70840ba6400cba49c6295ce7ea00cf6da9355bcc1fb00cb161f5a4272b7500cdb78da66c8e12600c92c7df6d0401ce00cbbbea6d239ac0800c5f1480cff6a4b200c92ee9a8235a89d00c179ef4009b01dc00c10c9e6066c69f500b77d41fb510e4bd000000000000000000000000000000000000c92eab5e210ef37000000000000000000000000000000000000c5cee0b5879475a000000000000000000000000000000000000bfbbe5d422204cf00cfd069e93331dc900cbaec8716fb84a600cf3f689a352db5c00cb1d24557d0ad4800cd8161c2de1e05f00c934ca0286c478100cb87b20d99060d100c7009ec22f11c7c00c90daf4db266c0100c18b582fcc5d5e700bfdc1b788f496bf00b786dca09f18ea9⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨714,92634,0xd10098773d9358800c915c2edb27903c00cf5afcd543c9ed400c76b642e473ec3a00cd99f70f560ad9100c581aecb7a0c93200cb90ea2e559f91e00c32f03565ff6bcc00c7fa381ae1736cd00bd7ad1eb5bde0c400bfb2c4aa20665bb00b385bb3efc50adc⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1017,93694,0xc1a49207a4f0e6d00c1b237dd7267efa00c1bb2e841ab011900bf0a005df726c1200bf34d96fac7625000bf4d4376522e1c300b76497571135cd700b9726a68d189f7200b9e7ae9c71327d900c9b2f3835ecc1e400c5532f6cf713bdc00c92221af9f5b45600c3b3d13e554416600c74f88d76dc0f5900c1c149d8ad435ae00c53d67ebc3f701500bf5cc1812a6e84800c1797e4d54a7d1400bb17b99cb7de2d300b96b6a23db4625000b133a1041188a1200c1a49207a4f0e6d00c1b237dd7267efa00c1bb2e841ab011900bf0a005df726c1200bf34d96fac7625000bf4d4376522e1c300b76497571135cd700b9726a68d189f7200b9e7ae9c71327d900c9b2f3835ecc1e400c5532f6cf713bdc00c92221af9f5b45600c3b3d13e554416600c74f88d76dc0f5900c1c149d8ad435ae00c53d67ebc3f701500bf5cc1812a6e84800c1797e4d54a7d1400bb17b99cb7de2d300b96b6a23db4625000b133a1041188a12⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨474,94480,0xbdf3b2f3eaa897c00bf0150ca568a3480000000000000000000bb4e73eb23b396600bb805c6e2e5ac9a0000000000000000000b507f3ad24e007a00b5f36b0d62abd0f00c7012d5f11411af00c18facd6c96396f00c5548a4c917ce3d00bffe13fba0a610000c388b552fbf560d00bf06843649e27e500c17a04a8d02848a00bba199f28f3488c00bdebad2df75d77000b75ec6e3041292e00b5ca2942d7732c000ad61ffea4b257bd0000000000000000000bdf3b2f3eaa897c00bf0150ca568a3480000000000000000000bb4e73eb23b396600bb805c6e2e5ac9a0000000000000000000b507f3ad24e007a00b5f36b0d62abd0f00c7012d5f11411af00c18facd6c96396f00c5548a4c917ce3d00bffe13fba0a610000c388b552fbf560d00bf06843649e27e500c17a04a8d02848a00bba199f28f3488c00bdebad2df75d77000b75ec6e3041292e00b5ca2942d7732c000ad61ffea4b257bd⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨547,94447,0xbb3182595545b5b000000000000000000000000000000000000b7bc8016e0a1c99000000000000000000000000000000000000b1addb4e850e4c700c32e537016ece3e00bdd5e6ebcca7a1b00c19128c129859ce00bd2ce5dff88bcdc00bfd1a0ae3c566c500bb38694f6c394a600bdc5cce9f71fdac00b7f158bc378727400bb2b98fa6bac1f200b374a47e4b14bd300b3094aa026af30300a978b6accdbd6af000000000000000000000000000000000000bb3182595545b5b000000000000000000000000000000000000b7bc8016e0a1c99000000000000000000000000000000000000b1addb4e850e4c700c32e537016ece3e00bdd5e6ebcca7a1b00c19128c129859ce00bd2ce5dff88bcdc00bfd1a0ae3c566c500bb38694f6c394a600bdc5cce9f71fdac00b7f158bc378727400bb2b98fa6bac1f200b374a47e4b14bd300b3094aa026af30300a978b6accdbd6af⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨672,94317,0xbf656d3d1b610fd00bb15eea9881e28900bdda93316966af100b963fb9d135a39a00bd12afe363760ec00b76f3336602a42900bb0792bf1a993d200b51763c9d4c06c100b7494d75dc7322300af56bebab747aae00af1af3901c99be100a55a6138ce9ccfc⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨359,109298,0xb53cda9bd855c0100b548323116fcc7200b54fa52e987230000b14ec4dcf98367800b1880c9eaf602a100b1a8afd40fcecac60a94bce65e21b4cb00ab7ba66315dc7d400abfb6773744065400bf1bd36da16231700b9655c387923bda00bd44435854ffd8300b78820e1824ae2f00bb3e9641ac666dc00b554b866d60a4ea00b7fe628f421a2ff00b1bd65be7bdf96f00b3fc47c73fb7ca400ad24cb9c74d339c00ab7d6c1581d427c00a1d70f7279a820f⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨289,107947,0xb1631ac60ef861400b16ec23a360aaf10000000000000000000ad9291df50b002300add39e611bf58f10000000000000000000a70302f08668a0500a7f5bf7b8b5c0e600bb2e7dfc28dc55900b57b9fbae538e6100b95e0e86b62614100b3a66817ee1c48a00b75e606f5996cfd00b176e37637d22df00b5234ce776e376e00adfefede7735b0a00b142410d396780900a966ba8d18470d600a7e06108c6e4d4a009f1a2ca19927af5⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨308,106997,0xada024e650c84cf000000000000000000000000000000000000ab03726cd160cb4000000000000000000000000000000000000a39fca3edf7c2a300b74e7063651e69200b1a26186301e5f700b58718ed043d2c300afd74dd4225f9d000b38dc4eb17d8f2b00adaa5e47ee5a50d00b151df73e03015000ab2509b18fb817100ad7fcafc9a6343b00a5713eb61bffbb300a51bb22b60f60cc009b2f9de5fe67bd7⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨413,106573,0xb37d4deab7113d700adda4af045a857100b1bf61efb19bd3c00ad0bfaf92fb98b400afc76b51d442f8d00a9e3c6dff89ce5a00ad7e17dfdae5e3f00a73e2bf326de8b100a99c319d929e3c300a14825d31bd326800a120a8e668d8b5b009712e498619b40c⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨304,107353,0xa5f3484776e2d3200a702335dad080dd00a707d2802e776a900a30a8fc986e86f200a3378d995e81bd100a351304a8a6c343609b06caa214e0241009d2ed066e5b4a13009d9464fff40a2fe00afb988f453e0d2a00ab0f13e2c5b7aa700af005e2fe6f29b900a92e6b99c47e76c00ad0026e10079f4a00a70ba6f93deddae00a99f66e7962db5e00a36174bd8048e7b00a5a013e2b7b53e7009dd29007b7710c6009d3819ef23ddca20093716bfae28be21⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨268,108087,0xa31df7a8756cde000a3270175151ace900000000000000000009f4445747dd85d6009f77a784828b467000000000000000000097a13207994050200999283a60294fdc00abf5f67622603a500a7310f51ed8ab0300ab21feb8f5555de00a55314cd3edf36e00a9222ae444bb09c00a32d4e87d50aef400a5e18b5417b8359009f99e8b9b9c0be200a3099a81efba17e009b1f1aa8fab881400998c84690795f15008fc4792c3db50b9⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨286,108041,0x9f53c9f70eefd670000000000000000000000000000000000009ba54f3a7a7b70c000000000000000000000000000000000000955198a700e3cb800a91f4442e2594b900a35afaa7cd9b6af00a74cb880904a5a300a1834b71f500e6b00a54f8b10e804277009f5be27bbe792c400a31a8f097217c7e009bdab25638735bc009f3e8165117d6ae009729daec793a0170095da4cf54d426b2008beb954dd20ce5a⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,108032,0xa54e116c9a341dc009f90c230845fcce00a382c12515bc0e8009dbf031188f755e00a184e31e7ed9036009b8f0c322d9d395009f4280080b2b6aa0099040e2a1866d24009b58a67217ce52f00930bbb01b398d330091e6d369cb0a2040087a1192d6ca3647⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,108688,0x97a3e612e78b92f0097b16ad7c713de50097ba7062dada5d90093c6468f50dd3f20095069b36b6d4f8100951aa849b711427008bc1eca154771fb008f0abc931fe7a77008f5805764b3016f00a182546054db1dc009bce4f86506f32a009fbb486ffbbf7f40099fdc10afe69228009db6b24bdbc447c0097c069d689e19d9009b60f8c450c6a70009527422cef9bf3700976213f11147bfc008f8909ef9bfef9c008de67a6481e64c000852c1e8aacdc777⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,108984,0x93e5d4d0a0a9f7d0093f474c6527a3cf00000000000000000009118507a812a9f2009141ce685f8926e000000000000000000089653fab7e3f431008b6a1435f2f4b24009db3836b2be834300990448ad392d42a009bf36e806de58d000971f4b55e4a860b0099f1940b86e98de0093fe8073fe7c91300979c3430d1000f200915d045dc1c59be0093ca5e9ab912e05008bf433b7cee2baa008b41fdbdfffc87f00817dcd4f1222eda⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,108399,0x911a8acfff092be0000000000000000000000000000000000008d5f02d3111abca00000000000000000000000000000000000085e18109cf1c7430099e404fe3d453e100952178d5acef1bc0099171a629b39d95009341d9fc4879aae009718dc1521b8e6c009121145ce9e960d0093d87e41e9829c4008d8ab56afbf45d700910a0f506c5face0087e64eab4b60ba60087017c24bdd281b007917dbef831bb97⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,108143,0x9708c25004a5c0700913c9efc79581f0009531788abc471e1008f5fd93d05d2ec3009331b219d8da475008d37f15ad77f474008ff5af2a107a3a200898c9f382e4bf14008d00742f29905cf0083266be358cea9c007da3288e052654a007137873180bb32a⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109284,0x891ba4d8cf49cd400892a1118933a3de0089323ba8cec62680083f4ac1a769a60100853de744d871fe600855f2b0366e5954007976e623d925927007dbfa59d6d95cdc007f31e57c584c4e100931d2099b201ea6008d53747531dcc670091439a98cc31cad008b7137e1980f6cc008f386b48ddc19a5008937cc207c9f9b6008bdca1bc81bede30085742ed9af2395000879363d15f8a690007f626add2cf14c600752ecf6a9c9a47c00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111139,0x8518600399f2df800852540aa1ee4abb00000000000000000007fefcc23708f2f800813a34c21abe0050000000000000000000751a63ca8938ac10079cd997afa18a1f008f23f0ef87bff0600895916c5ae32c3b008d4554ab9c9fc8b00876fd361acc3ac0008b3362f8806156f00852dcc5e0d27eb30087d0b5b397850970081631884cc2a2b90083aa7b013952285007b6db13140c02d40000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,112340,0x8117efc56a55d9e0000000000000000000000000000000000007d0e6617b6fffac000000000000000000000000000000000000712331095c1bf6c008b20726e775a16a0085536461400f4d000893e196d3d4aa6d008365e9d159a10140087298d32c2b4a9e0081220a2853dd7aa0083c018188216c1d007d4b8690fe3cb4f007fa32a0ec0fe47f007713ea7351676d50000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,113229,0x8716d6b274344d4008146f96434e9cd400853099f8cd9b365007f54fb2d2210a81008318451a20a5477007d0d437e00dedbf007f967d5bf09eba500791247ac120a7de007b52b32d2d058ed006d5c1ce13d84efa0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 158970775632563351511808236418147334663630822989639299188586320

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N49
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
