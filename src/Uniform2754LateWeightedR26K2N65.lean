import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N65

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,65,26⟩
def factors := Factors.ofNum 4268 5156 4429

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d343dd4f202e73b00d343dd4f202e73b0000000000000000000d543dd4f202e73b00d543dd4f202e73b0000000000000000000d743dd4f202e73b00d743dd4f202e73b00cf94d4a2e83a10a00cf43dd4f202e73b00d194d4a2e83a10a00d143dd4f202e73b00d394d4a2e83a10a00d343dd4f202e73b00d594d4a2e83a10a00d543dd4f202e73b00d794d4a2e83a10a00d743dd4f202e73b00d994d4a2e83a10a00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨49,65538,0xd5d3a2e39393069000000000000000000000000000000000000d730ba70f01b4d2000000000000000000000000000000000000d763f92bc30824d00d90fefbbeeae99800d508427087ca3c800d96af9a8fa734f200d560df2e2b067a800d9e3fe6cfd4acf200d5d4249970c929b00db41db2833a199a00d7325d4885b921400dba447f8ef2ca5200d770192cef21b4f00dbc1a4f2e35cbea00d3014921a819166000000000000000000000000000000000000d721a92e5db9bb4000000000000000000000000000000000000d779440b2609fe2000000000000000000000000000000000000d7b787f381521a900d57576851c2fb4100d54790ef6efb18200d5f2726b1f4234500d5b54dc4b6cb48900d74c2c9ce1ddfb600d721fad1f4946e300d7b933bbf70929d00d77b5347061fea600d91e29fa1eedede00d7c6cb3cfb1548400d91ea63f15dccb300d3157a85dc7637a⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨142,65538,0xd79f4d33045f42300d756aea3b97238000d7c41c287ed530300d77224b8356c42b00d7d96e3c484ecfa00d778a13bf8d2c6a00d7ccc155a1798fd00d755916d1ed71c300d76b52455e98c9b00d57ca7d85233f1300d3829d2d909f60100cf9daae9fd1e713⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨420,68921,0xd5f384f9b445d2900d5fa2ee36933dfe00d5fe8f487b84ab200d5319c4553b2db600d549c2a6be8e49a00d557854995065fb00cf83db820d0ee3c00d19b08f2c33402200d3086f4f3350fbc00db889f89c0a074c00d757c3f437f676b00db6b8739c0c72b800d7398b77958b0b600db395cbc9c4e04300d700c54ce0f7ded00d9e08addc0cab9500d56040a03fcfb3a00d9194de553b6c5600d32c7e214c0d15f00d38df29d201abc600c9a0f54d822e5f400d5f035c37464d6300d5f6dfad2952e3800d5fb40123ba3aec00d52f17adc2bb28d00d5473e0f2d9697000d55500b2040ead200cf7807c72f94eb700d1951f15547705e00d3057a607bf27da00d9137e42eca31fb00d755b0f5be9204d00d7ffa647c8c186300d7379fedfcc653600d7ba3c2ea19058500d5fe3b63820ec1400d7545932cc5e3c400d55dbc08aed801100d58ec834f7db93e00d329893294ae97f00d104a860dd803fe00c986d72d867c90f⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨627,76050,0xd3f518889659f4700d3fc247feb1ee510000000000000000000d30acb2a19881f000d31f1957208cf630000000000000000000cd1b981d2f86c5e00cf11adb0d590ce900db031eedf9f733d00d5b63fd72995e0a00d9b08fa3a72fdef00d5667a8f00deac600d94ae3aac7ee04800d5007fe841972e400d7bb52eac076e2f00d32c6d343f89ca500d5b1fd5ea29104b00cf7ae5398e1f8bf00cf17550fffd7ac900c5f4253ce3c46db0000000000000000000d3ed7c04726b51000d3f47e3009f138c0000000000000000000d305637760c54d100d31997cdb78690e0000000000000000000cd051e88caf731f00cf0587c0bb56b6500d76e13690dc480900d5b0a43005ef2a000d732b44ea6ff49a00d561aa94d1c08ed00d5d690e9c45db4900d3f952d4207ab1d00d53c933acdbd53e00d326db4564cf98e00d336ba30f812d8600cf6e30992e7588200cb81d783f2ce80f00c5918aa213bd2a9⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨492,81224,0xd1a5be26741f28c000000000000000000000000000000000000cf9893ec44251f0000000000000000000000000000000000000c9de42b611886da00d9068138b14c24500d3b15895fbca77100d798dfcf9172de400d3494e6b8f5a76d00d71f7579ec38ffd00d1ab16fa5ed8bed00d55aa765a247c6a00cfb4ba8ccb09f4900d322895a2d0842d00cb9ea8b48cac05c00cb54f04869b30d700c1facb78e40e124000000000000000000000000000000000000d199eb462b43759000000000000000000000000000000000000cf88c45c1e203e9000000000000000000000000000000000000c9a54f9ca0d06ef00d574874c0c4864f00d3a7e01d8d87d3700d523692db460fc100d3417a10fd1ffd600d39b1d77f5c0d9300d19f32ce92f735100d1f274b745c2f2000cfa4920af3ea94c00cfa3e268b9d54bb00cb7f09cca4561df00c7dbb00e177b5f700c192318b8a453a4⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨422,85437,0xd33d432257d37cf00d15c4f1f23ad1f000d1d6b6d83856fc100cff14dcb81eba7200d135feef001a45c00cf26298cb5baee700cf572725772498000cd042b69b3ff1da00cbf45fc0051725f00c750d576dc5268000c511bca1563c0dd00bd5906cb72582c0⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨289,89231,0xcb5e931b852439100cb68fbdfc118e3300cb6fd204385a63100c7ce7498054fdeb00c90c046ef397b5900c920fac2537b16080c1136f9ae407a1b00c33ffe4c5be5b7400c3a8433d5362ff400d33c1933f7e598d00cdf6c0346431d5600d1bae992dcfcc6000cd54172daae62e700d10e82cc98b418100cb747a6076ae9fa00cf0d158a536e0a500c92e480974a6ff600cb48e1995494d8100c3e8138ab1670d900c32ed9a53fc06b100b9ff815caf3465e00cb5f70aa52bb0f500cb69d96e8eafb9600cb70af9305f139400c7d014adf6fd90500c90cd479ec6e8e700c921cacd4c51eed80c11876927bfe02c00c341a74ca7325fe00c3a9ec3d9eafa7f00d1952a0e081d8c500cdf7cdf9d62b0ad00d11d916437726d800cd54d01f82b8e7600cf5e9a1993055d700cb7557ef444575e00cd603f7869e581000c92f18146d7dd8400c9b8297dc8d772100c3e9bc8afcb3b6400c191524a9a013dd00bb02469648465e4⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨399,92007,0xc7b0762d40eea9500c7bc8a268cf29260000000000000000000c527fb8ca5ce16900c5530fca16145fe0000000000000000000bdd99099bd3558b00bfbf602111e82c000cf9e9fa70e6309900cb45a8212cc855b00cf19d75b17331da00c9ab0cab1fd6d2400cd4e3bb90da341500c7c4f151c8010a300cb494c730ce5a4400c56fbf138d2829000c7b29bde682143900c138abbe2614f9e00bfadae8d6689adf00b75b7e1f6b4d5ac0000000000000000000c7b24837241f37e00c7be61500e60c650000000000000000000c52933406e2584500c554582baa8910f0000000000000000000bdd5136a77fce4500bfc039e1b86b88300cf0a4cf61eb5a6200cb4705fece2c79600cd6c4080aecec8a00c9acd25157ccc7500cbb1dbca6a9913500c7c6cbf8e22d0c200c9aebf863bba2c800c571120a97713fa00c71fbd72f637b3d00c13940ad63b024c00bf1ed1b255527d200b743f616fe7700a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨467,93169,0xc50ec790bcfab83000000000000000000000000000000000000c190f50e511d77c000000000000000000000000000000000000bb98deac2564f7c00cd0248e1306a4cd00c793a487e714a4500cb5b6ae7530062c00c7061981b85771800c99934d004db7d100c51495cf75ecd4100c7942d9d564731c00c1bef18375edfb400c50ef05405d457a00bd598e6c680990c00bd0dc3255ce91ad00b390a2dc67fb717000000000000000000000000000000000000c515c483777c57c000000000000000000000000000000000000c19d09323e678ed000000000000000000000000000000000000bbacf3f97caa37d00cf23b48f53ce0df00c79d631b97182c600cd885f1c819dcf600c70c67f696cb53700cbce27c56f7c63700c51b9772875ec4e00c9c87a04521128000c1cb217c5b925b000c731ff2ce51571900bd6521e8a25be6200bf30ab05928ec4600b3851807a814549⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨960,93588,0xcb6560de05a3d8e00c502132b9e2761700c9de6771acb4d9a00c34df4af353ca0000c917be4bef4496000c15e95d4bb5278200c70fe3a0f4e96f200bf135a1f00c5ad900c35bf75f7f6cbd500b97a8f3241fe82b00bb58f4cf67b695700afdfdc8d1314fca⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨595,99170,0xbdc23c42e7be54700bdd045472108cd900bdd97d117d225c800bb18ce455b4ce8d00bb4314b922003e900bb5b2b35752db5100b38bf564e1c83fc00b5904ecef377d1000b705350d109e98e00c72374ae8e24a0b00c1908846e28693300c56fc8fee144eef00bfe7557f452cd6700c394452bfe1ed0600bddfc4c71b117bb00c16f5e8560ac1ec00bb6a743d4f2317000bdb3993792a764a00b72a928664d89fc00b5cecdaa17e971600ad683ff1a8315a5⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨321,100283,0xbb1ac37b539a00800bb22a585a3ea90d0000000000000000000b776b38c67080e500b7a96a181faad180000000000000000000b139e2dbc595b9400b31a8126c6ea70700c370e1da3d547c700bdf163b08bf3e3400c1cd3886029addb00bd2c56383ba44fb00bff9fc6eea6533400bb28227c73ece9100bdd487ce459079800b7cb24fad1adfe500bb2cb1aa33748ab00b3851ecde79383600b33957547dbb7ff00a9b9f43d4c05966⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨378,100440,0xb76e488c8b6ceb9000000000000000000000000000000000000b5057baaa5348ed000000000000000000000000000000000000af0ba215bb4b2d600bfd15db23e5aa6100bb371dfb007209900bf230549ccd0da800b9787031d0d217400bd40d511923697800b775dea83aee7ea00bb2bcc1ac4f430800b521380a4e9c77600b7833c9fcf19e8100afb6e2e6f492f6f00af83e67a63621b000a5f567a0888e96c⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨454,100686,0xbd29fc02b47d16e00b78a6bde47e916d00bb737963209b5bb00b5db6a65f2b7eba00b996d546eba54c700b3d36a0fe9a838000b774ef1c9105a5400b159d0771df4f0300b3c7d35043a13c800abbb7075ca9f88c00abbe73b8881ac2900a1fd55cfde975ef⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨317,101822,0xb10acaa1e881ea100b1130fbefaa093f00b1187e34a4f42cf00ad434d833b8bcdd00ad7433fcdf00fa300ad9010d819051bd80a5a9c0919a3f21700a7b8159b5cb179400a920ad55a74bf2100b97effba526017900b3f323e96e3c23a00b7d6d0698dc59c000b327ee3a321cf1c00b5f883905bdc75a00b11c318437bd63a00b3beaba17ce299a00ada1bf19582573a00b10084af4c66d4400a94aaea5581b6f100a9083532fe1d7a9009f79ec260cb032d⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨291,102743,0xad4e2fdda0d9ebc00ad5782ebf2c1f410000000000000000000a9ae3bf443e0fd300a9e8c61196935740000000000000000000a36332a2a1f96fc00a53a44071b8e7d700b5df887c613939d00b134f11810173fe00b5249b57cd4e76500af6c1aa9a9d7d3e00b33920899120a3e00ad5e00a9b85380900b11a65911abdd6c00ab07db40817e61d00ad5fb372eda00b600a5b12f4f3a1dd9800a56b1c5298bdb4c009bedc183045c952⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨352,102853,0xa9afe3063af08eb000000000000000000000000000000000000a72c6f243b2279f000000000000000000000000000000000000a131d9cb011533100b32d41dcd6862b700ad81479c29fb9bc00b16fe93cc9ae47000abc716f8ab728cc00af8bcd086b0460400a9b8db1fe5cffc700ad68a7f378e0d4900a74c645cd1feebc00a9c61f18f4d494c00a1ed8719fdbf60e00a1c8bc8f958948d00991cadbd45257f3⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103036,0xaf80552f39983e000a9e70377989e68e00add4366de1f3e7300a91ece0f0d21a8700abf50dd2a24844100a71383f01b68bbd00a9c0faf6470649a00a38ed1dd5481fd800a70cff18943a176009dfdaff289b1d3d009f09b9fa62680b500951041dca25cf38⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103740,0xa33e5f2ce83fdc100a347b49a27544c400a34def2f7978253009f843294f58478e009fba9787ef60cc7009fd95797ade237d0097f48e78e0fa8ab009b0ff843e403491009b5988d568454af00abe523ff03b0ac600a7328944c21163700ab24c5d011bf00900a564e2d4525586a00a93495d66eb69f100a3520f2b1ef6dc600a70d5cf430ade39009fecaacce7fd27f00a3346e2dea7268c009b88314db828e46009b26d66a53c50a90091971741e1e0be9⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104011,0x9f91e25a0bd60d6009f9c9e3a2edbe5e00000000000000000009d05c673d152cae009d271c6e7b34c5f000000000000000000095ac2535c0efbc0009789db63d12403500a92a57e43e65e9400a3789b0466f976200a767ef5b19703d000a1b6fb56d2ac17f00a57de848a39f32a009fa3f9b0e68ef1700a3568d23a133345009d3cee72c1491f9009fac10fedb5cbae0099084d5e74503f200979cd100bbc2626008f10ecc79a35092⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103457,0x9bf72e63e2f5656000000000000000000000000000000000000995c26b28b3cb43000000000000000000000000000000000000932f8d10b2719fe00a56743b59580172009fc5c954b4f47eb00a3b3a7e610514cc009f0a2ff9ec3ee2600a1d20a9c2e0e493009d00b9613a25695009fa668c388fba5100998102f333f6474009d078a795dfb591009513a14f19c6fca009368f19b518fc9b008717195c9e9f19e⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103365,0xa1a4f602f34f233009d09a69c56e589a009ffdb787564fa48009b36c63b7660e55009f0e3c61f52f3f50099269a61b5c1d93009bdbcb1dd2b487a00959b221d39ea9dd00990c45d23908714008f7b7a40f2440fe008b8acc5d82e471e007f803a7b79782c4⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104667,0x951cd82e9ccbfdc00952a773159de6270095322d8caf0f0f20091166ec25e78c4700915c78d58ad744600917ef4256d59ebd0085efadcd5f947c4008b220b2e27e1391008b8bd3af0d9b629009de28280c13d2e100992ee2d9f011029009d1eaad2a462c4e009759f6ac8cd414c009b247f134103eec0095376ed610ea8e60097de2eea3cd7cf3009194bcd112f764b0093c5701d2b42ab6008bca5d80fa153fe0083654fcc4cfd3a900000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106647,0x9127feffc8aca5d00913499c56e64c5500000000000000000008d231b86ffaebdd008d696ca809a8cf7000000000000000000081755dcaa59dca300872b157f5781c1e009b052077b57e5fb0095454330bdc9a7b00993006e05ec400e00936b49041f79d9000972ed94b87ef82900913cf91dac7ad3b0093e8dda8adaeeb3008d94cf813e09414008feec5e629d90860087d933b3a06c7060000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107943,0x8d348db4b23f1b4000000000000000000000000000000000000894706900c724000000000000000000000000000000000000007d8100f5184e32b00970f679bea63ad8009150563c6b31afa0095383c2fe0ff7f9008f7307fadea6dcd00933331f00fa9ba7008d3ed372179cb23008feb694721f207800898956e624422a4008bf0b484e3e89930083658c4b5f93b350000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108987,0x9312b4d829ace2a008d530895ff7e20400913859c3d3ff20e008b70dae1747533f008f2d1e294397055008933528ed8423ad008bcc9d60052c0e9008550462fef90077008796955fc5878100079cc435ca331bf90000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 21635647457740535362855866352048677707932856708369657581563157075

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N65
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
