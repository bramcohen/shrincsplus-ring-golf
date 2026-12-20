import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N31

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,31,30⟩
def factors := Factors.ofNum 5390 10206 6088

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d540890f810477600d540890f81047760000000000000000000d740890f810477600d740890f81047760000000000000000000d940890f810477600d940890f810477600d190ab53614595300d140890f810477600d390ab53614595300d340890f810477600d590ab53614595300d540890f810477600d790ab53614595300d740890f810477600d990ab53614595300d940890f810477600db90ab53614595300d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨613,65538,0xd5c01a726acb9ab000000000000000000000000000000000000d72326334bdd0c1000000000000000000000000000000000000d74f85fc134beb700d904baa71436a2600d3fae1aaacdbed400d95c017249f2ab200d552685d60b39d800d9cfcb07a3274ad00d5c09c284801bdd00db33d718fa6e94900d724c90ae17ae0300db8f475e031dcd800d75ba5fd3f657b900db9c15e5a745f2000cfb6368013fe4a2000000000000000000000000000000000000d9150c78c6d2921000000000000000000000000000000000000d967d8f8df9bf7b000000000000000000000000000000000000d99e09d6dc6773300d76263b3fb3bd0d00d73991eb36fa5b600d7d8fa4df9295df00d7a29680460ca2b00d93b0840ad2756200d9155d458876e3400d9a19e26414d13f00d969e2c9559249300db0cf33df2aa3bc00d9ad24f652488c300db022dfab18d03b00d1ca5c101146f18⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨886,65538,0xd97d90a1c5be83b00d93bbea80254a3500d99d598c9f5282c00d9530cc20b4759600d9acbb84ecb50cb00d954d676cbc8a3d00d998b75be86dc6e00d92c3cf0eb5cb9200d92e5da647dc41600d7212652c049f5200d3240e6a37e30d400cdbee258aff7e70⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨452,69789,0xd7975f7181b912100d79d673d3889daa00d7a15d28f87f50000d5c796935eb3ee500d5f20b30bcfab0500d7051dfd486e30400cf2d12353aeae5000d1e05e16a05d3ab00d349b12db32e17c00dd53e6392604e0200d92875c60e0a94600dd359a835d94ad600d9096119c5c90e900dd03d4c2a16a4bf00d7a40ff003d9aec00db7bccd0a3330af00d70ccad9a0da18700d98e9fd996a6c4000d38078d1c5eab5e00d1d2bff11dd650000c90d4f43d71d7bb00d7986d4dbb5af7b00d79e7519722bc0400d7a26b05322135a00d5c922e909fa0bc00d5f397866840cdc00d705e4281e113f00acf339c6dd17fb7f00d1e39fa5c8651df00d34b51f5473209500dbd87f9604c66cb00d929202c61048ff00dbafd57be56188900d909ff3ba72fab500db6b9f969c2960800d7a51dcc3d7b94600db0b16b98b72ac700d70d9104767d27200d9199269222cbb900d382199959eea7800d133f3be7b3f47c00c91557394f5b98a⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨623,77655,0xd569701bcfbe01100d56f4c6614108590000000000000000000d35b84979f5804d00d37bf0d928110d60000000000000000000cba6cca078129b500cf1bddc6019f3ee00db982bcb0b38a6500d756a51d1a75d6300db4c0c1ab85545900d710497b45b868300d9e90d2d7af0d1400d5735776ae73d6000d93521a4fb9807900d3914b0d7ffc10b00d710d0bc4f06c9500cfae221d94f828b00cd7374d55d8c28e00c5227f8378d7ee20000000000000000000d56b74229afb79100d571538ba7f510d0000000000000000000d35def7dcc80df100d37e6ba272bfddf0000000000000000000cbb30d402a17a1800cf1f6d2eceb6e3600db1dc85ceea965b00d7584c256cc873e00d9d2fab2a3d536900d711a903eefd5bf00d959135f6b1120f00d57560bc77183fc00d7b6905e2a5e84c00d393cfeba32088900d585017c93cf82c00cfb2001774c1df700cd08e50eb3979f800c51b20d578fabcf⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨656,83168,0xd30f17efefe926e000000000000000000000000000000000000cfdc8772fd4574f000000000000000000000000000000000000c94f7826f7cd7f000d97312df71b2ce300d52f846ad5652ba00d918c1ec50d4d9f00d3beadc7d72658c00d77afb13168416600d3131acfaa2f6f400d5aed89e00722d300d102be43aa0697900d344938f05a9fe200cb84ae5d3e33e5f00c99757e0636380400bff5c98ab3fd072000000000000000000000000000000000000d3117d1915bf9dc000000000000000000000000000000000000cfe180364a5bfe3000000000000000000000000000000000000c957b752ef43cd300d9050d62e420be500d531dd3cb7bb26200d78cfe1e705d94300d3c24b4e9862a8000d70cf45c14d1ad700d31584a8194c3ad00d533b22c9f9f01900d105501771117ca00d1d3210b6e36b6f00cb89f158fc6f15c00c926900b2f3ef3800bff843730889d52⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨732,87457,0xd58eb002440971e00d1c9cff822b1de600d51f10cd9ce5fe300d13d46cc57e347600d369e4c1558ae2a00cf6599365e408a000d176948bd8caa2500cd21e90cab2900e00cddb3bee02d6dd500c7073fae908725600c5109622751201400bb582f50dd60d24⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨614,91428,0xcb794585bb279b500cb85ecf2529131e00cb8e3c81fa12e5200c7ad94bb8a11aa800c7ff923c926130900c91724e283f18c13cbf41b2df9e1bed900c1c288ef6b5151400c332c20a3a810b600d37b5ea2ad21d1500cf2ad68e6de1d5300d30231e9ab7c42c00cd8719d3276e43400d12db613a45050e00cb93e60039f0e0300cf16fb312a0f70900c925f76e23ea61300cb1d2dca037b4a300c364a17eeffea6d00c136566f7fed6e500b7b554cf9ce459d00cb7c79384ab099100cb8920a4e21a2fa00cb917034899be2f00c7b331d840a915300c90297aca47c4da00c919f370df3d4163cbf5c413fb576b5200c1cb4a099a4ad3c00c337229751fdccb00d37880396dffa4000cf2cde0c4eb158700d301f3de9a982c300cd89d9f196c095800d12f330ef299dbe00cb9719b2c979ddf00cf1bcd2a6fd103c00c928c5fc7f3616800cb2c0fc077903bb00c369020c077b68100c14174e8e476b8b00b7c0ebff30f6f6f⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨649,94666,0xc798c48351289a900c7a651c1eff9d9c0000000000000000000c3d722f48ea237800c518228c9eac7d00000000000000000000bbdaa92a1a1344a00bf178e512084cc200cfbee778df6c83300cb5b03ab5516a0000cf257c6b412269900c9b53d2fb31b9be00cd49ec118aa13cd00c7afc3951f0854600cb2ac409181e7fc00c535eaf46e6261c00c74ea81ed23823100bf9df6f71d3346300bd71837c906f1b200b3ff39b04d231fa0000000000000000000c7a00346eec73b600c7ada37a25955c00000000000000000000c3e2fcfa8f7896700c51e492b027e20b0000000000000000000bd063a3f60dd66f00bf22919ab01aaf500cfbc9efde84bb5100cb60078ced82df900cf26028138a71d600c9bbe29b12e6b8000cd4c43a135a4afd00c7b722375ec65e800cb2fdc26db48b8e00c53c3620fc21e9300c75b1956256c29100bfa9cd7c8fff6d900bd7d9a08cf3e03f00b50ad465b585df7⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨685,96336,0xc3c04d4d5829346000000000000000000000000000000000000c11a82b6041b909000000000000000000000000000000000000b975c72cf42aea900cbed914cb5bc67600c77c7159e21603e00cb3ef48e3c96f7e00c5d7e066897b2ef00c961d487380af3400c3cc2018cefc86b00c7400398107616600c1467dc69b40ae700c371501830fb16800bb86c9a80578e3000b999a6d79990ad700afe45541cc0f316000000000000000000000000000000000000c3d5843d4133cc6000000000000000000000000000000000000c12ca78298a4435000000000000000000000000000000000000b9bedb9a386baec00cfaed8edee444e500c78b53b9b393ec000cf166c8a8973e8d00c5eb4097cfd297200cd34ddfd6933cef00c3e17bc918a04bb00cb175923259e94d00c159191bf4d571100c74261e29e01ae400bbac0dec6806bf100bd65985c03d502f00b121ef15261333b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1626,97087,0xcbcf2c39fbd19e000c3b35f2d54ff0d400cb28f0b88a2d11900c30cf6a34d7f59100c945f48540bda7f00c10558e8c9bbdaa00c720ef9ef5c2d6b00bd67f954c9d624400c33afc804e8003d00b76d0cb28c0350700b94e20ffda3c73e00ad1162fc6e52fd0⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨958,118927,0xbdfdac76547e60d00bf095fa396d513000bf104b38295e02f00b9c82b4126f941100bb10282cc1e16aa00bb2944d1078389c3cb14d53721aa995300b39f323b809026200b519f32ccc312e700c932ec4fd7ee1f100c368f830707791f00c7411074c9b8bb000c16888488a3bbe100c51bac462d5af7900bf15022f6a517a100c1913f6ffae2c6c00bb393433b741ec900bd50277a065cc2b00b547742d6864ea200b3549f37c71e44e00a946fac7868bea1⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨298,116014,0xbb0006972252d7800bb09f04023b86330000000000000000000b5ec4d230598aac00b725d5fffd3c94e0000000000000000000adb39b92956a24100aff37a190165b6100c51f6edf02e73c600bf4e18b87b9283d00c33416612d9e86b00bd567f23fcdcf6100c1190b49290b8a500bb10de50def9a7300bda2ba169d79f5700b745b5e33bc7f8c00b98d0830f74170d00b174c310641c42f00af5ffc53b5e59ca00a5614b57cb3ccdb⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨328,114229,0xb70f71161ac2cc1000000000000000000000000000000000000b322b48b163d436000000000000000000000000000000000000ab42d6f1c5a92f500c118d96f570854e00bb4651f1ed562d700bf32427a1a4711400b955250c2dd73fd00bd1e2930322744000b71769c518eaba800b9b73c768e324f100b351769c1c0bdd200b5b13071943061600ad54d9f4bc2f6a900ab784843e6b38aa00a14183d33f0ebb5⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨362,113357,0xbd1e567419424bc00b74b3152f5c114100bb3a7030cba497500b55cabb775fb9e300b92733c8a924c1e00b31de5fe4adef7600b5c0219d920849900af46dc5ebdfcdcb00b1a022c0d4200f600a7dd7a8b95ba18b00a75bd99d26afd17009bcaa8519d3dbaa⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨327,114014,0xaf05c1e89b9bc5f00af0fdfd060119a600af1684ca2ae004400a9d648f66da080e00ab195cd70ccd04d00ab33b2c1b1d0d013ca115b63e6e661f700a38f73d2c96f94d00a511a1323b1ae4400b928f74eb6ee24400b353b188134393200b742fffc969910e00b16113ac4112f4400b52911f59994f0800af1b0ba731cb3d900b1af8e9d95b910400ab4468ef647e0c900ad62f5e9e49e1b600a53edbf4af3ed6600a328f2ba7a3c25200992a004bf89f678⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨275,114925,0xab0ae450381646500ab14cdeeb3166150000000000000000000a5f4f057104510400a72c27392b28b7a00000000000000000009d957e40619676b009fe4adeb92556bd00b52ed4fae62272500af568a350fb5f7300b3473151da5a45000ad61ffe69f1360c00b12c82dcc95b07f00ab1bba2b5ca872f00adbd9bbc22d685a00a74d5feae674a6900a999f292441e1eb00a16b5f98142ed2b009f5dc24018f82ce009555370f43be7ab⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨301,115093,0xa71ab993cbb71a0000000000000000000000000000000000000a325cc1266c21c80000000000000000000000000000000000009b359a6cf34fa7300b135462d1b0528600ab5b5163207196f00af4e4e38b6aee3900a967b858ebf93e000ad34ea0d6de62d500a722de11f93f03600a9d15b0bbb97a7200a35635b3b7400e200a5bd1f7001e543f009d4cf5e2190d4cb009b7ee7b39d3b79e00913a09069abe832⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨332,115185,0xad3fececf1db8fb00a76495c78aa6ed400ab597152c08656900a570e37acd3b50e00a93e3dd10855cad00a3285cea96ef24900a5d81f2c077b8a0009f497e8505d28a400a1aa879a5707fe30097cfb4f3729efd5009763db7b76ec98d008bbf0d7e5a01a63⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨293,116240,0x9f0df0dd65be560009f186d91134ee94009f1f50cd56510150099d8dc48d1ac57f009b1b05d473cfd1a009b35921047fb3aa3c9115f45e38f7f69009387f83c8d99ff000950bc1b769545c900a94c1269c8c361400a36dc892321a9fa00a76217bb81bdd0300a1748bdab9672ae00a53eceddb12b945009f240215230206800a1c460fe8baed1f009b466ab5b5dd47d009d6a53aa5afac01009537ae82eeb916300933021d4e12b2f2008926d03a31aa213⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨242,117248,0x9b12577ff1ce7e0009b1c95ba7654387000000000000000000095f73906a05876c00972da5963ba692e00000000000000000008d9984b34a9c365008fdf524e038e57900a5513140cd18795009f6f785e9874bef00a365044349439e4009d74084fe729a3700a1410cdda3d7022009b23bd3262ed3a3009dd1b1884a17eac00974f1ae60ded9be0099a2ac3ab6adadb009165958c6bc8caa008f682c29837ff4e008554086cd1e8e3b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨269,117366,0x97221b84c5e82fd000000000000000000000000000000000000932784bd6a55afe0000000000000000000000000000000000008b3989daa0a32d700a1569bebd81bfce009b730eabc26c864009f6b240c76483f7009978c4eebef1e66009d48e5649f35a2c00972a7fab6916e790099e595072d67d660093583ddf67207e60095c7b175043742c008d4af5b88d91497008b8bd82e256584a00813bd0fac31a91e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,117353,0x9d60dce4a63e23300977bbb18f6f749c009b75fec9bd4ede700958196721869de1009952366a991a1c7009330194a7e5a4ec0095ece5c6c59c47b008f4c911ff0249110091b6fc3a68d53750087d673635b452ff0087647583a7c1f46007bbc7b0cd0fe611⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,118022,0x8f191f85279a548008f236cd6aa7782d008f2a4cda2d5701c0089f42912f72dec6008b27703d93dd81f008b4114939436090008142a98bf44e3ac0083b062cbfdf4d2200851c18347a6f08100996a0be637eca2e009384b0d6c74514e00977c544888ae1c800918604d0cc3a742009552149f7cc33e6008f2eda637230b630091dad4a0af6a2ad008b5131f1457247a008d7e2953a525f12008547292b9042690008330549e970ed51007934ed4bd7c44e8⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,118372,0x8b204f3ef732a8b008b2a95e1950b7b00000000000000000000870ed3526d7a8ea008740ce67619d43f00000000000000000007dcce6400134fd400810f38a97ab019600956a2df49523ece008f84565107bd9cb00937c22ca3993076008d85f3baa16c803009154172209b1390008b31aa511e07240008deca8585ce1c20008761ab1c042abf60089c08f0738bd9f600818549517eafd98007f76b744bfddc6e007571ec0f9606017⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117784,0x872def5ba6348f800000000000000000000000000000000000083370562ab64b9a0000000000000000000000000000000000007b225999efd21af009167dc74b5ec5a3008b8212a4a03eee9008f7be31b446d0cd008986aaf0f1a49fc008d57ca89c25d0c50087365605c34b3c10089fc8f121cc7a32008368749198b7ebf0085e0dc81bfe1295007d5b56761cc7732007b09219f2493673006b451bcd50d5320⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117341,0x8d64358716f5ab300877e4ae28e67ac8008b78f877b1615c1008583aa3ce7d969f008954bcc071a60de008331c496ad0e0e90085ef50d400d2bff007f4b399924563ca0081af79e97da949f00775b479a55663520071114d60816489b006300c8a96be8b41⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118235,0x7dfc75a451ec8fc007f0c5dfb7f9bd5d007f145f29d39fa9d00797d8c82cb10f000079ee66d8bd1068b007b12fb0ce01c4d5006db1e80932b5be3007306f83d5feabda007367c7054ea8d5a00895dcad81b4ae290083762b9d8a4874400876d6fca573b89f008174cef570e1bfa008540139c915959c007f19d36f08c10720081b243bf778f20d007b2487d567c9bee007d3323a491dc8450073a1027122299af00671204d1fe6239d00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119821,0x79d4c2c2116e9360079ecc380d73a0ef0000000000000000000755c7df146d99790075c82ebea52892000000000000000000006946d6313f32d44006f0f2a872f25c3000854a25fc2df20a9007f5f20a3862232f0083540165b0be43e007d58593f0f6ba1b008124f485aeebe5d0079fcab9745c8e47007d8c810e689d22600770545e0d0debcf007935241585d8b95006fae1b0bfd433be0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120821,0x75b7e9a7a2c2b0a000000000000000000000000000000000000716a18d31ca16c100000000000000000000000000000000000065510616a2a971300812f4c22b992c3b007b4167f161e83ce007f35e8017221d78007938b89d5486835007d0937c655e230d0075c9c963d52dca500796793c438991330071ca83c33c924d500752548865927b6e006b442c41b246d160000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,121526,0x7d1241e8ded8c5c007721e4eb3643362007b164ad12cece03007517bfccd469ee80077d6876fa44f59f00719124c9969cc94007535bb4e5a998cc006d66d1ac80335d9006fcfbaea970a881006192e77956bf4400000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1305757502708178211854286955426015281913023671420312498887039

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N31
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
