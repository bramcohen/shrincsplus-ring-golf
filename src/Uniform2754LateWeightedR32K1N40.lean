import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K1N40

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,40,32⟩
def factors := Factors.ofNum 4920 8403 5486

private def p32 : Recipe := ⟨0,65537,0xd149e2fe97a67a500d107e8cbac852eb00d349e2fe97a67a500d307e8cbac852eb00d549e2fe97a67a500d507e8cbac852eb00d749e2fe97a67a500d707e8cbac852eb00d949e2fe97a67a500d907e8cbac852eb00db49e2fe97a67a500d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨279,65538,0xd789e0cc7b800d900d78b0ba335a94eb00d78bcfe8033e9b000d7c18991bedd6f300d7caddf2cac704400d7d02ed0712c3cc00d729d5be47878c800d77518544fba5cd00d79df14a6a495c000d9fe7714ab98c1300d5ece731197990b00db4989079c1a71100d73d2df0e1c918c00dba0d1c4cc680e900d78c559f75e266600dbfc2887cd8d67a00d7d38e5ef1db5da00dd1a37ae6893d3f00d7b6f109bdfbdb200dba8a46457e24a400d118ec3c70ca7b500d78a13d1d33305200d78b3ea88d5c46500d78c02ed5af192a00d7c1c92e36e836200d7cb1d8f42d1cb400d7d06e6ce93703b00d72a1ff3577bd6900d77562895faea6f00d79e3b7f7a3da6200d91e0bfb5942ba200d5ed22e391cb4c700d97194b618cfd2000d73d556506da49c00d9d3d82271a601400d78c88a4cd955e000db1d52b63737c2a00d7d3cdfb69e624900db3b161be08653500d7b73b3ecdf025400d9b7a6cfb11d0ac00d11b455fe4dd0dd⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨400,65538,0xd7921e6920f8cc500d79481d96d621150000000000000000000d73bd36c850161f00d74664446314db90000000000000000000d34c1f5562943a700d3ee966effb3bba00dbcc57fa3694a0a00d7a18e394c9d95000dbdc96ab825026700d7ac2887af8c8e300dbd451da06facb900d79623ab69d891300dba2c4cfc66ca0000d74d2e8bdcb156800db2243e6044166800d53180dacdd621800d545b0e220380c000cd39600556ec7550000000000000000000d7925a2a54591c500d794bde6237c08c0000000000000000000d73ba9b33f1b24200d7463bd17f566e80000000000000000000d347ac346e4738800d3ea3a29766d7da00db0569d40a1eafe00d7a1f2fbb358afb00db0f2b429ba463900d7ac872168e4dcf00db0b06efb25b20200d7965feb91d74cf00d9deffa76ba6cbb00d74d06e8156b7ba00d94bc2cde82a43500d52f59b6981e6ac00d362d18ac5207a200cbd4b8a45496188⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨253,71508,0xd5d827b062bf056000000000000000000000000000000000000d51d784bfee0603000000000000000000000000000000000000cffc8b6ae6c9b6c00db9819abe050cd600d761379f723844500db6b0bb46191fba00d734955eb7cde1300db295d98f2ceec500d5dbcc0e39889b200d9a984d6a33ae0400d5294bdb101bfd500d7b7af819e9b8c700d1793aac43444e000d16cd216ac6b33300c7d6316f8b76b99000000000000000000000000000000000000d5d655e4ce662d8000000000000000000000000000000000000d51a379c560f89b000000000000000000000000000000000000cfd8da4e017d24000d9d3d626a417eee00d7612c2c4e971a200d9a1a2b538163dd00d734320b5ce678a00d9572e923c153a700d5d9faca255b9c700d7ed643a09c4fa600d5260a90def0dc800d5fee2045afb6f300d16703a49e76fea00cf94781fde18ca200c78816f74affb1f⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨365,78858,0xd90d97a8ae020f400d583c73b57899e700d7b299c96e67cee00d52e91599f084e900d73bd90621c605b00d391822933ce9ab00d5886810b9f3fa100d19be1763d2be7700d34d000cb8cffab00cd5caee592337c100cb64521f6e1482b00c35575972646e47⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨419,84545,0xd10b60ea9c1156a00d1127b83d4c036200d11725eb20082f100cd8ad331ef8f40600cdc51145e57114500cde640d500e89e84ec5a8230e0de259800c92955a5d4db0c100c995459c0bc45b900d7964ab1267f50e00d34a26c2232f92400d72d6566b5a84f800d1db09f91c4200000d58af0c4f3c919e00d11a53a855af76800d3ac2aca40a062700cdfb4fcf24f379d00d128f12f912ef3f00c9d75499a22ccba00c7e21ff863a831f00bf76a06b0beba5200d10b7841f38a26d00d11292db2c3906400d1173d427780ff200cd8b043c9a114dc00cdc542508ff321b00cde671dfab6aabd4ec5a9a3468d60e3700c929931352f685800c995830989dfd5200d5d7343bfbc4b4c00d34a3ef4b4cb3e600d55f721761a31b300d1db2db2987b96200d3cea07cab5c21e00d11a6affad2846a00d1f9cc6cdd8f49300cdfb80d9cf7587300cf6481d707f30ba00c9d79207204845200c71baa12060ead100bf775a7b37dd751⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨522,88579,0xcd5d0746f57220c00cd65ebeda3f491f0000000000000000000cb000ef93eea9aa00cb234fab16075dd0000000000000000000c3439a81148d22800c575c106554a86900d528fefe37274d500cfd9db2572c5cbf00d3a44015205f2e900cf446ee75bc3f6200d305a46ee4ab5ab00cd6c1973c0ef40e00d110b0f6a8db14000cb3abfa1edd3ef700cd7f3503d0bf6d700c713cb30d15ff2400c51addd0529168e00bba1c44a8e25d490000000000000000000cd5d201ee05e8d900cd66054fbcc9e0d0000000000000000000c9ffe9b0024460b00cb23378119fc77a0000000000000000000c33feaf6a4125fc00c57462b5adddf1a00d35993e1d443dae00cfda1b6f1944f7e00d1ebc4eeebe96c000cf44951b75f0dab00d13367c6d63e95e00cd6c3333fdc68ca00cf42998e2ad8c0800cb3aa8b74b0e9f600cbc9deb150e5d3800c71321d2b064d9d00c3527384ad91e8900bb98d67792bbb62⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨563,90827,0xc9bc9f381d73d9d000000000000000000000000000000000000c750138fac326d6000000000000000000000000000000000000c10641f34817ac400d18b37cc327783000cd381dd79ac543d00d110c634deb2a3400cba09f47fee464c00cf4aaf6163c55f000c9c5a7522eceaf100cd4f3e4ff6c409b00c776699f3bb4aa200c9c38f9a855f44c00c309f321a72b01600c13d9980d30162b00b79d40b3685a505000000000000000000000000000000000000c9bc66ecee569cc000000000000000000000000000000000000c74f561dab9d9b1000000000000000000000000000000000000c101a98853df25700cfccadbc03acbbd00cd383fa3ea74cc500cf3fc7187e3c58b00cba0add1bec0acf00cd8527c0390e02400c9c56fa216d9ca400cb8d231ea75428500c775ac423d5297100c90e0c36405e34b00c307bef9444dc9400bf7ee494ef2f61d00b78433f57dbbeb6⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨605,92407,0xcd22bd0f1ea331d00c986a21c43cfb3500cb8c1325365be4600c7fdfeb1c878fa600c9d4efdd9c1032d00c70b45e398d544600c7c8f93176dc54000c393631d348a2db00c5189783e16fe9100bd9076eaaec657600bb803dcbf6a361f00b3287c6adbbbf79⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨424,94354,0xc3116c9c884f41000c31ae1cad99188900c32117f46b685bf00bf396b7ff1a01e900bf72761c88c03f900bf92f67afa031cb4eb716a8269a83c1100b9621253cab788800b9de09c8b005a0800cb2a285a72e17bd00c5cf947ad1db7cb00c9895fb822f79bd00c525b05518a85a300c7bd09562bd67a700c32553525dd7d6200c5926c3e7e6efdc00bfa79649c34bf2200c1a6deccbff77e200bb14f412e1a5d8700b9166c035613ccc00af95247eac63a0000c3166db15be0b6200c31fe2dfad22fdb00c32619093ef9d1100bf41f4ef17270a500bf7aff8bae472b700bf9b7fea1f8a08a4eb743056f4dc18cf00b9704c60ee83fad00b9ec43d5d3d212d00cd5cbf934bbf9e300c5d678452e6acf700cbcc1ee5f1667f700c52a2a3d9bd68c400cb04464ddd7357500c32a546731694b400c7d6b47c5902f2f00bfb01fb8e8d2ddf00c3ee9f3a9dca0cb00bb1c1119738c11900bb45a9f726fec8e00afb5dc9fcafe6dd⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨763,95987,0xbf2c2c222c1557a00bf361a740f3a45d0000000000000000000bb665130e1c517000bba57ebfb3df5080000000000000000000b3a59f3d2aa69d400b5c78904e3b3fe900c74f9785bc4189900c3030757398c61700c5b3704a7f3efb600c142a36b3d2341000c3e562f66d7652a00bf3d071137e96f400c1b9545cf63714700bbcfad12de0f0fe00bf00572348489d000b74b13248c6483e00b55187ea7b71e0a00abe3c24b09a070f0000000000000000000bf38145002079b800bf422041df6130d0000000000000000000bb7b27d4121418100bbbb0497f61d1df0000000000000000000b50ef557989c45300b5f5c29e345ca5f00c98888cb7d62e8600c30b3841ecb07f400c7fd52a823363b000c14d6ab71d1c94200c71bdf788ed48b200bf49210df1c9cdd00c5021b4ebe1f06500bbe5a21946ac5d200c12bd5ec54dc6f300b7638738ccbdd1700b78acd6a54c403200ad2d038969425c0⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨865,96533,0xbb52742fd734cc5000000000000000000000000000000000000b7bc599c18930bd000000000000000000000000000000000000b1531626f7b041100c3704fd72e5dfe800bf1b9a2c5492c1200c1dc0744e3183c100bd60496db21376800c1097b9bc41809200bb5b20c692b169600bde8104ca8a190800b7fbeff55fb31df00bb24af7148feaf500b34778b1a6d2d1300b1821f1e48faac400a7e06a8e0fdfe8e000000000000000000000000000000000000bb68bec6c17e040000000000000000000000000000000000000b7e54c355a48de7000000000000000000000000000000000000b1bb280a38ce33a00c5aece63414c11600bf2a5aa214a600a00c516666051b054600bd74007aad4c00500c3368785022ddd200bb71a728392a18700c11d7048553f3d300b91337de6af115b00bd5658f611d166500b3795248883d0c900b3c3a345fc7cb4e00a942ed7c7ca416d⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1024,96626,0xc1d6e74623e0b9e00bb4e038e8d8c3b000c12ff3aaeb8148800b9a118e4d289a5d00bf51ed929dbffa100b79e1f009a574c100bd326794fef996800b52a82cc9f6118a00b95d572ad63c07300af5ed496c58c0e600afbea8b28cc1fdb00a52d6826a3577e4⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨595,111326,0xb55369aeb69442400b5601c71698fe6100b5687373168760900b15977ab03b0e3d00b1965ed95ea0f4a00b1b9127dca69d884ea93a9289eb67cb900ab75493d636e0d100abf7bc5e2cf30a300bf4616a31eb8e5400b994a83fef660d800bd6d2dd4295bc3600b7b26dce1178db000bb5dbcfd833ec2100b56e2203e5a50b800b90feb7535df27300b1cf17bb7186b4600b505ac8366d94a000ad23c93b6a8ff7200ab553a25bec1c5300a17abefdcb4e41b⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨301,109846,0xb17106a57c9f88f00b17db817b84c0dd0000000000000000000ad92478355a118f00add69a40cb1c2510000000000000000000a5bcf31e3c9b70600a7d4a352b59fafd00bb509804a53a12800b59e2d2f39fb61200b97e4a076f52ec900b3c3bb442f1776f00b7761b8ef4028cf00b186945c3b21b9e00b52f19976b07f1800af0218527555e0c00b1438616bdb24ea00a9571835666fa4600a78308d70944462009da7685534b1f45⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨327,108754,0xada3908d839ba99000000000000000000000000000000000000a9f5a7f8d3c2bd9000000000000000000000000000000000000a356f02b7196b7700b767c5ae078d3a200b1b964272d6955a00b59d6587f5d571800afe801509ff133100b39b873efb1364d00adae6bbf09a6dbb00b15475111d6c94500ab1d9644633871800ad730832b3827b100a54b4ef3094589d00a3b01927c2c9d1900999cefd6fd1fd80⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨373,108337,0xb38d188c02b7f1100ade42b022293f9200b1c9951fda2e49d00ad0c4a267915d8c00afc733db1b5c02600a9d6e606c13ab4c00ad7237ea39f331c00a727913671e93fe00a979999c72ca02200a1059e532544d45009fa6c9013a3cf9d00955a28d5622ab88⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨326,109270,0xa5ce2c9c910ba4800a5ded666dc75f6a00a5e9c80d01580de00a1cb63e74b3234000a30f7d7ba84909700a3274dee1425cd04e99681e76c664cdf009bcb7e01a2acd03009d36bb613321b8c00afba6caafc23ca800ab0a5b61b75640000adf796058e4a1b200a922a8f8aa99d6f00abe99bef662f65000a5f13ccba60047300a97d43211cad12e00a3366a8441985b900a55f0d0dcc43fe8009d684bc442f9d18009b97a0cfdaf599e0091b88343152c27f⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨284,110312,0xa1f595426893a2000a30350563511b9600000000000000000009f063671584574a009f348203cf28f7f000000000000000000097112a965f09d410099233fa909bb2e400abe1efdf9b19d5f00a71ebc47eb9c0ce00ab100cd74dc6bab00a5369f010ae2d9c00a907b5f125053aa00a309427084239b900a5a260d9d71c335009f536ab85f0f5a500a1aaec1360117990099a9eeac19b84c30097eb3cbc4585a20008f04b2f0e895f8e⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨303,110540,0x9f1a25bd040c3fb0000000000000000000000000000000000009b4447576fe1fb300000000000000000000000000000000000093ad8ba2f44742e00a90678a1a2bd59e00a335eeab254eca800a728496a5d079d700a150441a6a160d100a520b857b0ae56b009f217be9306476f00a1d069e09861037009b72db1a9e6ddc9009de7951c009e1ca00959f067d4cdadfa0095197d0d86b36a0008b00ef3577acf82⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨336,110678,0xa52157df212811e009f5304c2b4880ae00a34616c05331314009d6f283dd1e5dd800a13c86c7daaa18c009b39ccdc4101028009df4f4ae347d6a600977dd97d40a943e0099f0df7800359c600914afea87d130e00091176add27672b10085b9f8651108f5a⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨291,111716,0x9732762feb6401500973d90d9b6034b1009744dbd491ae16100932a20e2b4139a80093601fd6202836b00937ee3f71a94f5a4e89d6dff51338576008d268fcd5e636b9008d8d0604031591300a13fef08a0d288c009b72697c5ce6892009f64177e3ce42e200998b128e464ea75009d522cb5d073525009749d3ca8ffc045009b012506df2c07e00939269dfc9dd2ea0095d003fd178e012008dcbbb1fe644d54008d118bbe6c6387300832094814cd0928⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨251,112642,0x934caf2ae39c90700935801dbe7d28ad00000000000000000008f5626406597557008f9211e16e4bf1a0000000000000000000876a00c392e3bd2008979b0a91e19175009d5a268ee80ebe400978c9721cf12a8d009b7ec149024258e0095a4bd38731bbc500996b5e075a8427500935fe85340ecf5700971a90bd947e045008fba12735d4e6e900931ba2e35ad7d18008b126952925d31100894ddb927748c2e007f595d3ce10c777⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨271,112683,0x8f775a4246821c60000000000000000000000000000000000008ba99f6a633fb9a000000000000000000000000000000000000851e61c5f91df60009977a39bd25a0a00093abb8fd75535f90097a015cdacfd1140091c76934f2c356400958e0e8d7b2ac5c008f81178ad15e2ef00933abec730639de008be60c7c1d8b02c008f46264276b50fe00870f35f2e76b8410085816b68562d979007b57417171dcb21⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,112647,0x959dbcd2189c4f1008fd41da502464b70093ca4d36f831515008df2698432fe9320091b5a33cd27ceaf008ba36cce5d8caf8008f555ad2bedf8fd0087f8bd107ab771b008b4f921de480da40081bad8d79945375008172944484d6f7f007717075f4f125d4⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,113282,0x87a1574baedc7140087af8cc9fa701700087b90844e7fa50f00839d422386e4e710083e21948561f6f2008504820145689f5007b5611b4dd2d9f7007daa2f6ad9dcbdf007f150294439dadc0091c5f2f8e7c71da008d00365f9759827008ff2860bf01ee27008b0db5b29243a64008dd4711e5442fa30087bf4fd294383e9008b619e05bf41131008510bc8cc2e9a3600874188f720002ab007f3d8ca7903d223007d60cd8c1acb70300738d2711d7d3d0b⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,113586,0x83bc39d3149e2ee0083cb0f9415fdfc600000000000000000007fc9359506128b900810bd1724054222000000000000000000077782ab75fe3da80079e73e5c7bf288d008ddc4f8672cfacf00890c188667a319c008d04e66e514ccf9008719e020cc09f1e0089ebda7d72976200083d543984cf025600877c3ee665a23330081259041c49a61800837bd8fcd2dce7c007b647ec0f7879200079165bd478873630069d601a510dd6f3⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,113312,0x7fdb1929f4df9490000000000000000000000000000000000007d0506312874275000000000000000000000000000000000000738c6879b4aecea0089ea11024793a67008513c774e1573c700890d4e743a3d55c008323445e27139e60085fed62276d39f7007fe7a42a2e26da200838e82debb42241007d2c94e83d327fb007f8db44f530b048007721f8bc1f47a6d006f7d6690c8bd5280061cf73fbc3c6891⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,113360,0x85f942ff5d5a30f00811c43c272d6445008514ecf86d51777007f2af044b5dd7fa008303f1b3157e12b007beb06011714e46007f87922f7db5b6b007912fdafdc0636b007b59545a4b5526a006fcecf74d3df2a10065d90fc67274b3800000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,114928,0x779782653f2d5f60077ae364c202811d0077bb1103dadbcf200732a519ac9e3b8d007388030e97a9da00073b6238b7f53c5a00671def14d99be92006b5da77b14f5c6e006bdeaad4b61ae160081fd72ec72445b3007d1cf15a96567e30081119c2930d5614007b23dc4f84d5bf1007debd85593609dc0077c3d33e4b54eee007b526dd338bd0d60073d34794257d1060075c645340a80319006d157831ba5552b0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117331,0x736e2a257fa33a00073816af63852eaf00000000000000000006f00508eeff1f5d006f582dd7ecbe624000000000000000000061aec14d8cef7f90067688d714acc7fc007de410d2aba7b2500790c569e5685313007bfc234d4f28b7600770bce183b7b92d0079bb826a9d9286000738e2d2a79230ff00772b1852303b36a006f8e4cfd362902a0071b7a6901aff10300691e1e2df9207f40000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119117,0x6f4b7b9d8a04a8c00000000000000000000000000000000000069ff261eb152fb30000000000000000000000000000000000005dbc2e628a03cca0079b72831d19c2240073e3b0d7a3da88c0077c5f962526f15b0071dae69c82fff6b007585b89a54e7b10006f59a51ca29a9c0007304bbeed2a4822006b4cc2dde9f1092006d9496a407201ea0063af08416c525600000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120380,0x758297101f2dbc9006fa7d32aacd40fc00738af864d3d0c7e006d9a9af362fb98200714d3c8acdce06b006b2309b5e2eaaaa006db0022ebe33a930065eff96fb74010a006939a39e851d41a005b098113cc2dda10000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1011706175017818787670750603425518447016437983341129679627532

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K1N40
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
