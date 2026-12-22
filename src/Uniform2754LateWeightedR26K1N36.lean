import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N36

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,36,26⟩
def factors := Factors.ofNum 5217 9570 5878

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d52c8f91c6088d600d52c8f91c6088d60000000000000000000d72c8f91c6088d600d72c8f91c6088d60000000000000000000d92c8f91c6088d600d92c8f91c6088d600d177b376378ab0c00d12c8f91c6088d600d377b376378ab0c00d32c8f91c6088d600d577b376378ab0c00d52c8f91c6088d600d777b376378ab0c00d72c8f91c6088d600d977b376378ab0c00d92c8f91c6088d600db77b376378ab0c00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨474,65538,0xd5c31b10d0b30fb000000000000000000000000000000000000d72534b5886b96f000000000000000000000000000000000000d75280e063d994f00d90676b008f786c00d3fe3afd2ce0e1100d95e5189b82a01200d554a474247b7c200d9d2e5f7d80bf0900d5c39cc6ade932d00db35f69f1d580e500d726d78d1e096b100db9256f643d7e3700d75ea0e18ff325100dba121a339abc2a00d102d91471af5bc000000000000000000000000000000000000d9053043188c43d000000000000000000000000000000000000d9535c3079cc915000000000000000000000000000000000000d98718f4e64284a00d74e841d1238fa500d72797b8c1a8ec500d7be737c28b7dfa00d78a96faeb2bd9a00d9296117ed19cbf00d9057c06daea4b100d98a4c94aae5b2900d955457c730541f00d9fc48003e278e500d995431844d721a00d9ea9cb558a439e00d1fd671b420b2b1⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨718,65538,0xd96a2e8ca34000600d92b86f560317de00d9889b5329e749000d941e3598720dd900d997bdc90049f6800d9441fc7027f15d00d985cd88c206a0a00d91eae85f72148000d922fdd145108da00d71a4c20282c93b00d3498317e0fbf3c00cf0cc39b577397d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨451,69668,0xd789a19c75de3d100d78f5db439a86b500d79321e7c75696600d5be4a5ddd7e4d800d5e6d43e241dc1c00d5fded6a39cf89600cf4e39869204fc400d1e920bd9a9682500d34bf37af7d201100dd45a0fffb0a9d700d91c29eba86f46e00dd29497637f260b00d7fe16a3d34ac1600dbf4e525048180f00d795b2cf302428300db70a278604b0e300d7064ad9dacc83c00d98945a69d59e9d00d3816ec92e6824c00d3141ae28181ff700c9384cc063b3dc700d78a6bf25f8a92300d790280a2354c0800d793ec3db102eb800d5bf744b9a730c300d5e7fe2be11280800d5ff1757f6c448200cf533082cd3008800d1eb9c3bb82c08600d34d313a069cc4300dba866d93fbf3e200d91caa49e6cdc9800db84be61954d23400d7ff0417241627c00db488f6664d789400d7967d2519d07d600d9e5f1441d48fc300d706dfd0b946e3200d90437d47e73e3900d382ac883d32e7e00d1547ec93ca31a400c93f7ca07c90828⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨565,77419,0xd56401231bb452000d569a650021be840000000000000000000d35bf1ee8dae90700d37b5b18c8f2b570000000000000000000cbdc884a72d33a100cf282e021fc5c5400db8cc8f63b8819300d74d70a7cc85b0b00db43fe7b401b24900d70a188d65c5cba00d9dfe4578ee7d9100d56d8b31b66eb8d00d93208ef6419b8200d39007e622fb80600d71299cb5f8a97e00cfb8e10c7c60b7a00cdad62bfabf032d00c5644cb123109f30000000000000000000d5658139ee78d9c00d56b28bdbe355990000000000000000000d35db2445c4a69100d37d275fe1fc2cc0000000000000000000cbe4647d5f88fcb00cf2a86ede64b7ee00db0471531dd28c600d74eb08b4d7c68900d9ab21aa64691d400d70b20f5c189d5100d93d6384322529f00d56f0f377b540bf00d796e41de5f384200d391dbc14811d0000d56ecd415d88e1b00cfbb75de282f65400cd1fef8c680391800c54724b774feb96⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨579,82856,0xd31029a3b1745c3000000000000000000000000000000000000cfe69946d083680000000000000000000000000000000000000c980dab8e2e4e6900d96ef063568a46900d52c8db87177e9000d916df33c8abdfd00d3bc8ace3c8207300d77ae3ba7a2093b00d314169bede189300d5b2f795d8c694400d1076cf3c7a9d9000d34df6dcff6ea2d00cb9ea475c6736d700c9eb4d5dfc8b99e00c13d0d8be054388000000000000000000000000000000000000d311dedd2087c5c000000000000000000000000000000000000cfe9d159e12ab78000000000000000000000000000000000000c9824179e8ca37400d7e3fbdf4c22fc400d52e4f54dc5a93c00d7719f1900ecd5200d3bf34e4f42685700d5f80c0466de8a700d315cf52e1edb2100d5231b0815d081900d10918ae434b97e00d1c2310fe7dfeb100cba02517a18170700c94cf5f6c5ca4db00c12cbda91d82f7f⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨651,87086,0xd57853ec2736dc500d1cc5103c9f890600d510529d92c995a00d140b796ed781bf00d359ecdb262da2c00cf6cd4ab7fe764b00d16a73a0d223ae800cd2d23d488c2ad200cdd8accff103ea300c72b34ade6a6dc700c53dd94b0531e3400bbc1ec8fb336f85⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨538,90998,0xcb8aac6c8e87a7300cb97955d305aafa00cba00ff43d637be00c7d0f591d03cf4000c913100c7583cad00c92b5370aa7beae46bf8a6fb50c6992b00c306107d666f2a200c362af88c8c14ab00d3840281009193000cf3237a9812f14100d30998f80e828c400cd937135d04416600d13937827cf46ad00cba5d6c3348838a00cf2649769a67fb000c93ab8f7645009b00cb3a2191c034db700c39b5ee40fc8b6f00c18b714e8b2faa400b91ce9b72b8c49200cb8e111e1034d6900cb9afa0eb207df100cba374a5bf10ab400c7d6feb88acf92100c916149fd2cd19e00c92e580407c539d46bfa8e022b50c4d000c30b1d249d54e4f00c367bc2fffa705800d36fd379e25c9aa00cf345b5db3331a100d1fada75eceb17300cd9657fbe9a827600d12c905dc474b1f00cba93b74b63568000cf1db59709e184200c93dbd8ac19958c00cb3a6e2394e86c100c3a06b8b46ae71c00c186042ddb4a90a00b926202ea3e7885⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨591,94097,0xc7b7e08f2a06b2300c7c5edd11051dda0000000000000000000c50859a9d09e2d800c53764f45567e6a0000000000000000000bd2982746845cfc00bf4cbcf45e0bf0100cfd30d63096c68a00cb6b8e236e14c3700cf34fff341e51d100c9ce1455a5334b100cd5f818aa9e8c2300c7cfb7f3fcf31ce00cb4497f19d0fa7700c556ceb6002f17200c77a9f7faba5e9500bfe6a45ac03e1a400bddf78ac0443fbf00b5534cc9f7e5de80000000000000000000c7bfba462d5969e00c7cddb9eb9a20290000000000000000000c50ee5dddae220d00c53e2f1870afbc70000000000000000000bd44c1ff2c3171100bf598d34d65d70b00cfbbcf17e77855400cb70ed1431c6c7800cf2799e08ed70e600c9d5384c987c20000cd51f80153fc90600c7d7b3714d26e6400cb3aff281e7f3d700c55dc027cc69cc500c775e6e46eba04e00bff4684875a897a00bdd8eebc09a750b00b561a6b4ef9168c⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨641,95615,0xc3f0e5d11981c9d000000000000000000000000000000000000c145c6eac8b1eb2000000000000000000000000000000000000b9dccc9bf141bd000cd0893a9202070f00c799254c34248de00cb590e47297ed1300c7006b06c7f3dd500c9841fb2e80887000c3fd68efaf2485100c7666e926a2026c00c1750029ae02eac00c3acd1b12d13b7600bbda067afb370a600bb0dc7637e0d80e00b14e35c945ae43b000000000000000000000000000000000000c5049be4cf8563e000000000000000000000000000000000000c15b01479c60ca3000000000000000000000000000000000000bb1a08bdfe8a6b700cfb95ed453281e500c7a9f1f113c3e9000cf1fd030cb548f400c70b6722dc7037d00cd43bc90b21a5cf00c50af146613d30900cb2af86a901521400c18abc447dfda6200c765ae47d0a15a200bd03a820a4ee9e300bdc20c6f697866e00b18e704efb73a60⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1493,96269,0xcbe83b0da9b7e6a00c3e398e2cb9103700cb3c230a4fa4ba500c32e2cbb446758000c9602f7b5f4a39d00c12b6bcd355b51100c73ef6c8bfd0c7000bdaade4886bd8e800c368964772bc4ad00b7d60618ab468b600b9b77048b2f91a300ad8ee2ab1a858a6⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨870,115133,0xbf155d27ee62d7f00bf204f687f90d6600bf277fd8e8adb6800bb0952e21c2cf9800bb3a4902ffbc5e100bb562ec9809047446b1c94957053807f00b50a4d0557d85ba00b566f5eff341bb000c9281ce58718dff00c3684c90a40908300c740778ffe2eba700c1751b26c92015300c526e2d42be2f4300bf2c65b9e405f7d00c1b5e807498469500bb67e2b3a25e2df00bd8a0e0af6e7f9100b59fab55e8c0f8700b3ddaa7e2451fe700a9f1057c88e9c83⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨298,112691,0xbb21d9ff2c0e73800bb2c71037a410bd0000000000000000000b72a2749a83f82900b76015e74b70b200000000000000000000af3284e185a72a300b148b2f1eef9aad00c52249c639abf3000bf5d3bb42516a9c00c340e650a891f4700bd72037d4fa25b100c12fda688fac09b00bb33d6f107d205c00bdd97c14a3a4b8200b7841a71ddb58de00b9deca69593cbb700b1e371ed5797fce00b1003af3610836000a70cffdf0632eca⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨326,111145,0xb73ebbf93c0d71f000000000000000000000000000000000000b36b274ec7a06f1000000000000000000000000000000000000abce61c07a786e900c128329591eae0600bb63ed16a6ec72100bf4c8c8589d481000b97fd84c769289900bd41d2c4690842000b74781f31df54ee00bb018f15f529a2900b3a10ac4a87539300b70cedc4545120200adca06a688b5f5100ad170ecf2e8ac9a00a1fc39d4e1be548⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨352,110424,0xbd3a7f4ba82710300b77807c37c976dd00bb63210b6b93df800b597cd07489807300b958bef6a3ca14e00b35bbe2a0e55a1c00b71072347c171c300afa418b2d06a52600b30bbdbfa638cac00a95beb31a178c2600a90d4318c98c8f4009d98c7f3ff1fdad⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨314,111133,0xaf4bd1a94e70bc100af581fce083273200af6034ba9b7ddda00ab3dd2714a3a6f500ab7939ee65a21da00ab9b12f36964c1c46a1c3a97a95e9b1500a52cb58c054424800a59868ed719ad8800b952f4a3888513e00b390ce8f06a860100b77aee1b7ba39f100b1ad03e11d0b96700b5686a0732e60c700af65b645e8c8e5300b3113d61ae783be00abb08d7627c28c000ade343e74246c5700a5da52d7859e99a00a3f50fbc8edc4da009b0aabbcd90a759⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨269,112013,0xab5fcde1c9b234800ab6c2bfd130652d0000000000000000000a762506cbc3ebca00a7a36bd41fdb7b100000000000000000009f53a2ec407039a00a1781bc6d93632b00b566da5d94f422d00afa3bfac65cc70900b38e956679f718900adbed638df6449600b17ac016d1e568c00ab74cdcad9d71e300af2538eb0cfc6ce00a7cee9b2c3e3e7000ab20b65b2b7f4e800a31527d11f5fed000a12d9cc876aeef7009738c02c7a33ca6⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨291,112125,0xa78351d3ffbaacd000000000000000000000000000000000000a3ae5e8a9847ae90000000000000000000000000000000000009d08cb9fb234a8900b17cd72e845cff400abba6a6d123b11a00afa769da1bfc7a800a9d83fb844cda4000ad9502d19cdf0ae00a78dc674badd55500ab3e7be121468c000a3ef235015d856d00a744201776075dc009f08c7b426017ab009d542b509ac465500932be49023b6952⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,112176,0xad99aa62c88dc1800a7d8813652a75dc00abc718e5b70aec800a5f7e87fdb02b0300a9b211d4fde833100a3a5d3f372e2abe00a750312868a3c50009ff24aaad0b9d7400a3435ec1c217e54009993b5af2d5283f00993c86df6561bc0008dc62e46dd1c9e8⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,112893,0x9f968de885fa967009fa4d83db4c1eb4009fae61a0dea451d009b8781b277ce881009bcb77bf03c3d27009bf1e33908b36e40093269ac7523726200957be75161854d10095f070de1d9a5b900a9b5e560756bfed00a3f7bb28434330600a7e1d08f485084500a3093ff58ae2b8400a5c36d663cb8b0b009fb4b2643dfb5cf00a35118d5f3c417b009d05042bbb8780f009f27cfb755f4e6b00971d2d5468df91400951dc728b7f0680008b3f4f411bb518a⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,113296,0x9ba47cb2273ed44009bb31cc5111cc6a000000000000000000097a363fb426201e0097ef8f3b684ec4700000000000000000008f39f62bbe5a5ff0091ab3debca8729600a5bfac497d6aa8a00a100b15e61bede600a3eaed654e97bab009f0dbbc03c87f6500a1cce75a12e162e009bbd2dcb2365065009f603bf93e04b1e009910cd2ef54cec1009b556b143881ef500933bbd1a4b60964008fb24582d5109460081479a5782c2b2c⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,113084,0x97b6d4113ddd09600000000000000000000000000000000000093d5cb0bf2e68d20000000000000000000000000000000000008b4787c91147ebb00a1c12c47717322e009d017118d90a87a009fedf04018302f5009b0fa182db0f789009dd28cd088c46730097c2ef7da12783f009b684792329e9a0009510b96b63f283500975fbcf1425d4a9008dfa4931cfd067e0087068d945289906007924d4c83617d98⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,113104,0x9dc39ce23180eee009902cf747eac485009bef983c59c23450097101cff6989f4b0099cfeecadc6ce460093bc0484a09c38c00975ad9810e2d5d6008fe8b9d5f1e865700932d1d8556a82e600877df83cacdbd2a007d2455bed092e1500000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,114558,0x8f68ea6a1729078008f7d71f0fe4627a008f8911a34693728008b0430d59fd1b82008b5772d46fc33b9008b80701bffc9b75007dd7fa492bda0310083209432da23c6a00838b0e8be537f230099bd2542e55d71a0093fb6ad37809eef0097df3dea1ef3bc6009304278f22922b30095ae412fecb3a60008f90fd378b25cd50093266928ebc999b008b9a554203cad28008d835809f804b2d0083ca0181c45b9150000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,116816,0x8b3f62fedaf63c5008b50994f05faac0000000000000000000085b60cc33832646008728b1796742d0c00000000000000000007963837b222be24007f2992d3fbd281800959ef63a4507ced008fd506c70ca4a1e0093b52bb79158345008dd54c8bc6d2bdc00917dc6ffd7d4fe4008b5c0050dc4e046008f007d6473d655d008758872b2bc7fbb008971d935d64fd78007fd848074c530050000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,118509,0x871d04de864ba8200000000000000000000000000000000000081ae64423e6caf5000000000000000000000000000000000000756e983226178ac00917256bd409d230008b9ff65b30a5feb008f807a587d1aecb008999ba3af660062008d4a6e103d6aa7800872989c8988739c0089b895bb2eed3a100831b06e4eb8442f008550a188b5057d4007b63be0a425a00d0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119737,0x8d410f3ef6babe6008766fa5f09ec221008b49801cf26d78b00855cfa0c5adb0760089165eb97d913340081ed99459d447d7008567d218a2e9912007d9e5f0cb0a4bc00081031373b3ed4210071b6415d19cc5cb0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2707454671474066886079984389282459811160974760695375517871437084

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N36
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
