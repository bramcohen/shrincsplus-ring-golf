import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N32

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,32,26⟩
def factors := Factors.ofNum 5351 10066 6042

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d53c237305be85d00d53c237305be85d0000000000000000000d73c237305be85d00d73c237305be85d0000000000000000000d93c237305be85d00d93c237305be85d00d18b2c4fc72e27500d13c237305be85d00d38b2c4fc72e27500d33c237305be85d00d58b2c4fc72e27500d53c237305be85d00d78b2c4fc72e27500d73c237305be85d00d98b2c4fc72e27500d93c237305be85d00db8b2c4fc72e27500d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨580,65538,0xd5c0b41f1a7baa0000000000000000000000000000000000000d7238f418901b0b000000000000000000000000000000000000d7501d72aacf35800d90513971080a8700d3fb8d4d232601900d95c77fc7a5453000d552dad824fdfce00d9d06a0b347a07c00d5c135d4f7b1cd300db34439991f7c9b00d72532191e9f84d00db8fe301318c4ad00d75c3d73d6e8c5b00db9d13a5f376c2b00cfc5d34b41b8f4d000000000000000000000000000000000000d9118b2cf2ceecc000000000000000000000000000000000000d9635151777d0cc000000000000000000000000000000000000d998f48c9d346c500d75dfe71b2d5cc600d735990e2c4a1d100d7d31c44a982c8a00d79d49040ac2d8a00d937208afce674100d911daddf69f57800d99c750fbc2eb6500d96553f97e44cba00db09ab1801fa7dd00d9a7daa00df495800d9fe9ad343a73a600d1d4782cf63547d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨847,65538,0xd97940d7602d96d00d938237c8b089f500d998bb01903cf0000d94f3a9a7016d0400d9a80c408e1c0c100d9511b4f15a56f900d994795f08367ed00d92930a34f3388e00d92bc30071a9f2800d71f7c1a16869c200d32b68453867f2b00cdd04034774b55b⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨452,69766,0xd79430fe674d1ba00d79a27e3d2c470c00d79e12b62fd05c000d5c5430cfad98dc00d5ef495361761cd00d7039d9f3c6057f00cf335c441570c0800d1e19ceda69386500d349cca89d5274f00dd50acf1dc5382500d925ada1ebbfe8c00dd32ce390f8a96d00d907068c350ed8c00dd01ad25dfc0ab000d7a0bded69e287f00db792acdcd7e19f00d70b3689028616100d98d24ab9dd442400d380438d21024cf00d1e321fa7b6e4df00c91563c8f7d65f800d79530dd4f3634300d79b27c2baad89200d79f129517b974800d5c6baf8bf1c66400d5f0c13f25b8f5400d70459951e81c4300cf398db88c083f700d1e4b5a7e1df45b00d34b5905baf854a00dbcd960aed55d2c00d9264f689b421de00dba60bbf56aaad800d9079c8c6df190200db63a46121a12be00d7a1bdcc51cba0700db0593481411bd400d70bf27ee4a782500d9149f53e08e58f00d381cfea3ea82ca00d13a2a25d87756300c91d4abbe380fff⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨610,77608,0xd567fb26819d47b00d56dcacccb294fd0000000000000000000d35b3f7b6e4a65f00d37b6f105e7b9f90000000000000000000cbb103ee1ea251a00cf1e0320d24f04600db9578d3e1024ab00d7547318b436e9a00db4a1837c51292300d70ec4a95a7c45100d9e6b7b8384625300d571cd1c84b877900d93431de342194600d390a0beadb541200d710e3133c0920500cfafd0a862e215800cd7e691bd3da5e600c52e8ad2ac55fef0000000000000000000d569e429630920d00d56fb6c50c907440000000000000000000d35d87c02577c5e00d37dc666b7e81670000000000000000000cbbc6465cc65bab00cf215554f41636600db17fc9d340008700d75605032cc3a8200d9c9d68b520d8e100d71012542bf1a6d00d952b12bab878ce00d573bb18c4b4f0700d7af30c40f46b2100d39301a4f1a4f7600d57fb29de8110cf00cfb36d945b3184d00cd0d1da43e8dbc200c5236d609d5ec72⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨639,83107,0xd30f06f7cf6cd06000000000000000000000000000000000000cfde0822a51fbdf000000000000000000000000000000000000c958cae48c514a800d971df22305b88000d52e9de320fca8000d91818594aba42e00d3bdcbb6f3be66500d77a92df60f2dc100d3130464afa0d4600d5af37e6d1984e300d1036711a9003f500d346169b8e7ae1600cb895d1d3f69cb400c9a6c3d3f91093b00c106e0cbb081789000000000000000000000000000000000000d31148e8e93a09a000000000000000000000000000000000000cfe2a8f457e1286000000000000000000000000000000000000c95fc4ff4803c7400d9009fa4128ce9e00d530d817e94591700d7869874ce1d8b900d3c13817b0cadc400d708f512de5556700d3154ac65e6619100d52fb376f4ecffc00d105cbbfee1a09600d1cec40ca48b88300cb8ded2bb10b0b300c92d9305d461f1d00c1053499bee579b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨713,87384,0xd58956356b2d8a700d1c9d8a781dfd7900d51b7e5184f912500d13da2fcd9405eb00d365ee2b0158e4c00cf66aa9e2b80eae00d17361b6aeb9fba00cd23d54f5bb632400cdd9ca3da184f0400c70e09ba4d1340500c518faf0dc77a4e00bb6b855d4b95482⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨597,91342,0xcb7c50ecf97091c00cb8902064cbe46b00cb9157f09a2474e00c7b414bf6c0a45300c9034ebc0d982be00c91ad229c6b9ac23ebf4f2c7525ffdac00c1d056d509c7da300c33bc30348bdc7800d37cb228ac9a0c400cf2bfeaadc1c38900d3036563e9bd20e00cd89240bfc1982000d12fac94fa3849c00cb9705c31374b6900cf19b5456ae8a0f00c929bde071b3d7000cb228d9a7a9e9c000c36eebbe7f7e7c100c145f988d3e908f00b7cd8f42092c66200cb7f8daa20c90f900cb8c3ec37416c4800cb9494adc17cf2b00c7b9c5ce47eab5d00c90627437b8864300c91daab134a9e473ebf6a7588ba8ccae00c1d958c35e69ccd00c34043fa730ec0e00d37617da9f5ec3200cf2e0b82474790a00d300974d6b98b5100cd8beb60287302f00d12e24e1baf1a5100cb9a42803acd34600cf1bb3130de98e900c92c9667dfa40f600cb2e7148315ab3900c3736cb5a9cf75600c14e1a7afe0d58500b7d9d1970ce587e⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨636,94551,0xc79e70cbdb23af100c7ac13c1601aab80000000000000000000c3e1db14468b24600c51defbf77ecba70000000000000000000bbf0dffe31ec7dc00bf2177b9d00988500cfc26ad233689a600cb5dea8439a776300cf283c9121b672900c9b9ac03af1eaf000cd4dd162326509500c7b594894755fd600cb2f81cb9c70f6700c53c027f39c55de00c756d98a581864800bfab8c800e6442f00bd859fa5d4b58aa00b50eceb553720350000000000000000000c7a5cc7c0206e6000c7b3829ba5538ca0000000000000000000c3edf05f4f2055100c52434cd0df886d0000000000000000000bd11c5e33615e4500bf2ccdada37739300cfbbb0c72f9525c00cb62ff95449acdd00cf25d2b62741ca500c9c06925b77b25f00cd4cd6a30f68a9600c7bd10720e0294c00cb3191fdc4987e800c5426c9cdbdcf7000c75fd9b4082365f00bfb7bbcc07ea02000bd8e6585161a97100b51a96742254c75⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨674,96189,0xc3c949a579390c3000000000000000000000000000000000000c12292a42091113000000000000000000000000000000000000b988b51f2fc9d4800cbf406e80465a1300c781aa9b3a2656d00cb43b9daa844aca00c5df627230c697f00c9682539ef7196f00c3d53bf2966030700c747229a576872b00c14f24bbcb0ac1f00c37c622788fb41200bb9637744c9e2d200b9b1822a3c3dbd500b1024e0161e01a2000000000000000000000000000000000000c3df152d2d6ff4d000000000000000000000000000000000000c13549ea5dcf8bd000000000000000000000000000000000000b9d46b29139490f00cfb036983d0cf8e00c790e9a7ea5c05c00cf17d27e08c29c500c5f33f777bbb0fa00cd374d6d7c0067500c3eb2cc496a7f7d00cb1ac4e0f8ddc0600c162549fb4251a500c748cbb7bc5f6dd00bbbcf510391982200bd76b74b11e23dc00b1357799fb359b6⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1596,96918,0xcbd35d0e97d43f500c3bc4a7938ccbf400cb2c3dfea95143900c3131e359abf23900c94a96873f87c8000c10c6a8a9cb397000c7265ae60b0f23500bd7463e025291ab00c34354f052faaa400b7804481aee9ee600b961074b4df294b00ad2777be11d8883⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨938,118083,0xbf029861cfc7a5700bf0d2f0c0ddf54000bf14235596e549100b9d5907c452f48100bb17b7a76638c2300bb315224024da7b3eb1638734e24da7800b3b484d634f47da00b527f58cc2801df00c92f4cbd88fa62800c36774f70c5e28100c73fa56597e638700c169deef562b7a500c51cee5e7ff554000bf18e03b6bad0a000c1974c325b82d8100bb4191620735fb600bd5a803124ad96b00b55783167d3c83700b36cf35b8ae347100a9634307225ed32⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨298,115275,0xbb05f31713e8b9b00bb0ff80eb3d20730000000000000000000b5ff18cb9c4bd0b00b730589f971ca190000000000000000000add308dfee8c58100b107f1e70bc94e300c51ec53ff38b3a700bf4feeda32f8f6b00c335776dc876acf00bd5ae029ebd229300c11c9bc6707d7d900bb16f8f2eef61c700bdac2fca860791000b750f55358f667d00b99bae6112a156500b188c16e462664000af7ba27dafe59b600a58177c36ef50cc⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨327,113542,0xb717dd4b75538d4000000000000000000000000000000000000b32fc9f8b7951fd000000000000000000000000000000000000ab5b99ae01e81fc00c11ac3fc949db4600bb4b0f72d145b0000bf3655256fc01df00b95c7898dd718e700bd2433b01a88bfc00b71ff8b7d7d28d200b9c49f86c7f53e900b35fd2e5e8bfe7000b5c3f45d3fef0fc00ad69e085a2d3de800ab98426abf0fc6600a161fbdd55790ee⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨358,112701,0xbd22c5dceb3d52f00b752debbc291d1500bb414882c8d811000b567190cf08336200b92fdb706820b2700b328fe0aee9c51900b5d15ef2b7f301000af57ad6f495bf7900b1b58818350f0f000a9022618bd9a1c900a77d6e3451e7ad3009d0399ca2ec62bb⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨321,113366,0xaf1264574e01a4400af1ce6be9953d1e00af23cdb97eb082f00a9f419e962da46200ab2aa613d44ba0100ab4656dbdc39b253ea13472abfc9839b00a3b37bdcd655f0600a529a759ba946af00b9300cc543fead400b35e74f39269c4900b74cbc1ce437cc500b16ea769457142a00b53450bf19de3d600af28818e67cfbc300b1c42ad215fd26f00ab57e925320b0af00ad79fa74e6fdf8700a55a8f7617cbc5700a34caf7f17dc7680099535ae8344af3a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨270,114262,0xab1a347478fea2a00ab248f357ebe1090000000000000000000a70d25dc3fc4d5900a7419cf909f406b00000000000000000009dc61c83467412700a10a39a173018bf00b5388acd67613a900af644a757165c2400b353cbaa5a09fa700ad72ad64d282e8c00b13a7c28efbae9e00ab2bca3502f9e9500add6e5d30ff05fd00a764afd318ce9c000a9b7fc4994d1a3700a18d6f1cf497ea5009f8aa8c9b03035f009586df1868aad48⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨295,114407,0xa72d892695e2efa000000000000000000000000000000000000a33e4634ac67a5a0000000000000000000000000000000000009b5c78d0a740e7f00b141d20b8c6f9c200ab6c4eaa3e31c2800af5e1da3e26d4d700a97bee18f2fdab400ad46176c32af65600a7361858d5c100000a9f01f3fa722e8a00a371a2516fd359600a5e17986990e270009d6febf82d3e0a5009bb2f6f92e88a5f00916af2e900eb7c1⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114477,0xad4fb4c152aaa8800a779414ba56358700ab6ce3b8298a8a200a5890bd69a0aec100a952e2a4751450c00a33ecf9bb4e942c00a5fbdd58892b36e009f67919a57c4fa900a1d1b27fc3dc31c009905e422a6270e8009788083718babe9008bff8f81895afab⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115221,0x9f28dd87a1177eb009f33aa70cb63aed009f3adf9a62e5372009b0f507db439ce2009b405af9af095cd009b5c1448e4a770b0091692dadbafe7b80093e25f1ab1ab0be00953cc8ebbd39c4d00a95be355d2694a400a385e34e520dfda00a776705466dcbb200a190fd96f918d5900a55561222b7f869009f3fa58706e65c800a1ec22f22f20e81009b6d80994047c9a009d96ca9628405ee00956cbbb4bda328a00934f899754a9579008963a9452e49a2e⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115659,0x9b31d1b51bea522009b3ca3df280e76b00000000000000000009726cc36d0e96cd00975ce84eacc92c200000000000000000008f02aaab6edd50b00912f27013b9949900a55eb03d696922b009f88630b0affaa700a378c462d66a8b2009d936bc431ec2bf00a15942f22b62a6b009b44181c791aa71009f00415203023620097807b773b4654e0099dea6f63aab6660091b2b0798385ebd008f9dc39d2489c1c0085aa7988e4d5019⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115160,0x974149c382cb16400000000000000000000000000000000000093534ed0dacb1910000000000000000000000000000000000008b466e704b6d31100a15e55ed8f7ab2f009b881d53852523b009f7a4cbbb1824de009995efc2564472d009d5e5d03229960f00974a2ae8275b601009b094e4a475279b009388e71301c975e00970110859d608e0008d84a57c0cdf0a3008b258d53896e485007b7bee32b636fd9⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114777,0x9d5c185bbc488a6009785af137edfa8b009b78a71d6bf0860009594163fb4e724800995c3b66c938ba300934624cff3b5e75009702ff089946111008f69e2207a6aa0d0091ce231ef439f4a0087869d8eb27e392008132794fa2e777100732ef2ba9455fc0⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,115683,0x8f0fd19d25fddd5008f1ee5f3493aff3008f276faf747c7f60089a1ce1cdac6bab008b0e8d464d07574008b2ce72814d97bd007de832f357db585008327cd9752b54a0008394b0eca81f1da009956d40081ce94800937e7af7e6b46ea00976e18f883333af009185956c5bbfc2f009547e2a0af1d01b008f2d410039e20050091c71ad06c4ebdc008b4013cb2e1694b008d49ce19970ce130083d510a48b757d20077361821ca7507a00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117257,0x89f619371b69d8b008b07de0b885e9f40000000000000000000857e6e012c33cd00085f42ab4f1990900000000000000000000796fbb71b205357007f3105dd21960b90095445488f2bb651008f67bc4e9ee268e009355597ade8441e008d6894cf2a9ecb500912cad7871d83dd008b105cb73cfa026008da03bc03de136300871e5c7840087a200894c66e1f6d800f007fe3cc86d961e850000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,118247,0x85d7f6ae72fa03e000000000000000000000000000000000000818de81d68b6b1d000000000000000000000000000000000000757b31a75c78e8700912a8a39efc1639008b49eba9a8e250f008f37b69c9e36ea70089480f69497f5f1008d10b04cf81afa50085eb1456333275500897a157944b4c9e0081f76506a6a1f0b00853bab5c7b3fb7d007b6ca5db85ef47b0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118944,0x8d0e6fa48db7da800872a18a4a8abc9e008b1865079e47be3008525f6dd874caec0087e49086c0f3a030081aefe2cd480a5b008546239ebd3d854007d8a92a73b215c4007ff3714c19654700071c55153126546c0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 388547568490716543319660024764036330781574588742866584529793254

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N32
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
