import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N60

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,60,26⟩
def factors := Factors.ofNum 4280 5233 4452

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d348b37b4161ca100d348b37b4161ca10000000000000000000d548b37b4161ca100d548b37b4161ca10000000000000000000d748b37b4161ca100d748b37b4161ca100cf9ae05a11ba3ca00cf48b37b4161ca100d19ae05a11ba3ca00d148b37b4161ca100d39ae05a11ba3ca00d348b37b4161ca100d59ae05a11ba3ca00d548b37b4161ca100d79ae05a11ba3ca00d748b37b4161ca100d99ae05a11ba3ca00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨55,65538,0xd5d09cfe0ff8b89000000000000000000000000000000000000d72e99d73bfffa9000000000000000000000000000000000000d760ae4b4625f3b00d90e390b9b3855800d50699797293d5f00d968adf15ac132f00d55ea54806f5cff00d9e0e0dd122d6b900d5d11eb3ed2edbb00db3faadaf30968e00d7303caed19dceb00dba0e86612deac200d76cce4c723f83d00dbbb4b79f45fba900d1d09d90dd54146000000000000000000000000000000000000d7247003f371794000000000000000000000000000000000000d77cb0fbab51215000000000000000000000000000000000000d7ba91531996d6e00d578a6c8a1d0fa200d54ac456e6971a400d5f6b0e8ccad37e00d5b990378a0cb5900d74ef6c2aa89e3000d724c2dfa7e876700d7bcbd976f96fcd00d77ec81738e715200d92016387b5151600d7ca0ef698fe3f900d91e81678adb4fb00d1faaa5b830512e⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨156,65538,0xd7a07e1908fc2f100d757d052b39d51e00d7c503b4bad796700d772fce8741b51400d7d99a058af3a4900d778b724b5ffd4400d7cb5320f6fbda800d754011b20a418600d76678ae158aa3600d5727fafaebf5a800d35bfbd5a8f8a0500cf65adf27870fd7⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,69066,0xd5eaf067883f6e300d5f19ab4797c83d00d5f5fb5ab8a015c00d52817815a6d47800d5402194f9ad70b00d54dd41741fb5d600cf589436c40d98a00d17f9a4e3d4853a00d1f24b141ac9e0200db85c00c874a1b200d7550171672cd1a00db67df9662a5ae300d7360cf9664d9ca00db34d596768c4fd00d5f8f6d8664d4ea00d9d5e7e568a3aa500d5568532177a17200d90e5bc1d4383e900d31c3e0ed63fb6d00d358faca235a2fe00c965433e65dc4dd00d5e800073dff39000d5eeaa542f3c4e900d5f30afa6e5fe0700d525df4be55428300d53de95f849451600d54b9be1cce23e000cf4e586950a045b00d17a7c678391aa300d1ed2d2d611336a00d91599e3e27a0e700d75327786d28e0900d901170e419ce4000d73456ee156719800d7ba7e81dbd58d500d5f606781c0d19500d751f59a3addd8700d5544cfca260f7c00d585646995879a400d319af1b796462100cfcb337ff403aee00c94fdb37bd1b29b⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨608,76316,0xd3e26ffa433ed1b00d3e9629eb16fbc30000000000000000000d1f979017d40bec00d3109f8f5fe17f90000000000000000000cbf1512c5d2e1d000cdf44fe098c157c00d9fa3e316bba65400d5ab8d42a0ac80400d9a4bd0bd66388f00d55c0d6c897d65100d93fd5c8f8edd3500d3ee2caf5c7a2a400d7a87cd4030235200d31daeee738de0f00d598b6433f4a95d00cf5f037bce6f50a00cddf686f189e4c300c5a62201ef3c2750000000000000000000d3dbd15325add5700d3e2bb448d277b30000000000000000000d1f030766405ef200d30be482f7c63130000000000000000000cbcbbc240e4bf6000cddff1e3a5d5cc200d76b078918144a200d5a69e66a527b4f00d72ee0b4184959d00d557d62daaeca4800d5cdd5bd62a108500d3e77f67f621d6200d533d4a3380fe7700d318e56dfde038400d3294614440f78000cf54590687e8da300cb5076dc4ecdc8300c5570a0d17e5f78⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨486,81547,0xd18e352eacedc17000000000000000000000000000000000000cf7bc9ad8fbcb5b000000000000000000000000000000000000c99e234c682165e00d7f78abb1e66a3400d39ef9a9cc8f75100d78646ad14f2d0400d339ab5f3ac2f1700d7108aec7fb17d400d193635a70b60de00d545801f07e04c600cf96ec52ced0cf900d30c1aa74dced4500cb747937319d94000cb1fcff22d4493100c1a083889d9cc9a000000000000000000000000000000000000d1842698d5841bf000000000000000000000000000000000000cf6e8506612edb5000000000000000000000000000000000000c96f8c6814fa01400d56abc8eb0543e200d396cdb8c73983600d51a6a51a83312100d332f38b0931ef000d38bc7be2731a4400d18945b0ca05c3900d1db4f2a56fb1d300cf895addd59132300cf89a0fa9556fef00cb5a84be350c16c00c79800b75fedbe400c14fcc7b80d30a6⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨441,85782,0xd32f42895a71f5700d1489093acf85f400d1bfb25750d8ee000cfd2a52a772f09d00d124b2c8c5a2bf000cf11a525c24d47a00cf4070cc07a5db700cbdc904f0e0785c00cbc8f521a78f6a300c722dc108feff4000c3c7d45db20201300bd12bb1cedab74e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨304,89626,0xcb3eeec5758e55e00cb489dad1226b2300cb4ef9bff1decd000c799f43fbd8fd1e00c7dd57d9cf3688700c901deca01dfaac76bfc316aa021276900c30f10ec5afe84700c3691a9044f1e5700d32558375b7f2a300cdd1b89ae2629af00d198d9c96201f2800cd39213e01cd77300cfef6275645d54100cb534ef20cf2fe100cde648b73b6953d00c90e0d95d924e5600cb20281d2ee8d1c00c3a035229f3095200c1e603f25ccf54900b98c6c99dbed95f00cb3fb7afb5583f800cb49669751f09bb00cb4fc2aa31a8b6a00c79b682e819e0a000c7decbc89344c0900c90298c163e6c6e76bfcbbfae0a2093900c3107bf66071d2600c36a859a4a6533600d17b3fb8e6a7a1b00cdd2b02c1aac4e100d109ea7bca33ce000cd39ca34e2d482a00cf43e2c2acf35ff00cb5417dc4cbce7a00cd413f89adacb3300c90ec78d3b2c01700c985f2f45ad7cb600c3a1a02ca4a3e3100c14530aa81df98600b99072375dbe787⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨416,92490,0xc7804b66f322ab900c78b5d26ef6bcb80000000000000000000c3ff12886f8e42e00c52672331c7011c0000000000000000000bd7af6fd6c813fd00bf7306dff90b6fd00cf794757269e7c700cb27ae33624282900cdfda9e3716845000c980e9c59f49d0800cd2b4a380536b7b00c793114835be73f00cb2280dbc4a40fe00c5405f2c8c6b7f400c774f9a95f263c000c105db3796b656e00bf4fedac5b8927c00b705a4e284fd5c90000000000000000000c781f4ad57eb23e00c78d0b12bdfc6000000000000000000000c500af38aa8509500c527a71044192230000000000000000000bd795f56cdecf8500bf74257cd8d273200cde8d9188ace2be00cb28eb5bf3182b500cd4c424dc80c96600c9828546c08f33700cb87ffafb4e297300c794c25e5b285d500c97f8f0a0c25e0600c5419d7fa60e73500c5f309e7919a8f100c1068cbdd9d423d00bdc4b4bbcb7925500b5f44763d0154dc⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨459,93731,0xc3d60b6a1da349b000000000000000000000000000000000000c152eb036903c47000000000000000000000000000000000000bb4244de2197a5400cbcbd42fac6e4ba00c76665a859b78a600cb3309951b6b0f400c5cda0b7de95f9000c965d6cfa88ef0400c3e07f0ea0ff08100c75c1c4e15082a200c17bda7166113cb00c3c70fd27b2ea3f00bd196906a728dde00bb9b07518baeec400b32ae321d15330e000000000000000000000000000000000000c3e1c43b099b9b5000000000000000000000000000000000000c15d036252de940000000000000000000000000000000000000bb542ad500e1cf400cf05d33d752a7d300c76ea42fc3e032600cd5da701956143600c5d842d6ee955ed00cb9781482aec07400c3ec406b46675b300c98c6d1bcb6374500c1860c78da26a9100c7031c5e54ebba900bd235d78c139e1500bdd413ad951a0b700b325a71a518011f⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨976,94196,0xcb3957b9c69dced00c3beaab62276a9600c9a0485a2231dc000c31e8c111370c2700c7e187d10ca015600c1289b1571f9b2400c5ccb9a9ef8ce5f00bdc704f0dd8a81600c31ef303481b85200b927495c72f912600bb03daeb5cb7ba800af577ed6348c100⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨589,100026,0xbd74cfb3d8c98fe00bd80c937534ee6700bd88a68ec94665800b9c24472112b32900bb0442a11281c5100bb184661325e5fb00b32b5ff8b65913900b5314bf10d7d0df00b590cf9829a842800c5f3e6d8dafff4d00c155cf728796a8300c5384faad4f054400bf9b528629ae4b900c35297935bc0e3d00bd8e023be3409a800c12db0d120bdfef00bb24f9ba5e764c800bd591be3fa128f300b5cb44359a3712700b55704d71b1f51b00abfb47d28060ec0⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨314,101150,0xb9c74ca3ffbd95400b9d47d22c2f01330000000000000000000b724032ec06c23e00b74d7e5b54e8c190000000000000000000afcef213dbadb0900b1a5ccad7d8e72800c3338ea66c8fa4800bd9cb9a3cf8a0e200c17cc1fa1f646a800bbecee44f72a4d300bf9bfb9398fc5c000b9ddacdbcd782f100bd7649685ff2c7900b7691a767adb4d900b9d1da0079ce67300b3258f0054854e700b1c1b3ea6d9961400a9310a55f592f48⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨370,101302,0xb71f2ccafdd25f9000000000000000000000000000000000000b38e8213dde3cb9000000000000000000000000000000000000ad815a6afdab95b00bf79152931bc3ae00b9f5e42f27ace8b00bdd30cba250b34900b92c5adbbd4276e00bbfc134f826856b00b725619aee3a47e00b9d26e51ed9b26900b3bb25241c0491a00b725303e7136a3c00af41dd52a78a70300af0c5813c9a579000a550862a221baa7⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨448,101511,0xbbd57aee1b047ad00b73567119aac4c900bb21eea67413b0200b5711d778b8c22c00b939886fc889c1400b3652946c0af28700b71a830f4c5d12e00b101ac3bde6688c00b34fd74deeeb17300ab3993e2840a04300ab2c3a5c7ece28e00a14933d7bb213b9⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨303,102624,0xaf8c36707db24fe00af98d9e712bc6fb00afa126dcc15679300abd27e22aef95a000ad0daed201e88f500ad2271a582225da76a5200f2673a0aca00a72f8a16b254ef600a7909c0ea805e1300b9258e7ecd315cb00b37d1122728f21f00b7659f858a6124d00b1bf4e35707b09400b57a689b9b929a900afa6ce9548417c900b3492010cc3ca6400ad2f9e3e9fda7d100af6e46930eb14b900a7cc0471e17433400a75e63a9941035a009de0648b25942c0⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨280,103526,0xabe375e93a0493200abf171c682c97d60000000000000000000a92e374d435223600a95938adc0b2eef0000000000000000000a1d935d14848a8200a3a7cafc83a3d5200b5659e84f92593100afcb2d6183144f300b3b09fa3a0ff5f200af0beeb96d4f43900b1c94dd8b08f71500abfb2ee6075c5ba00af957fa3ccc83fe00a975d8aef486abe00abeb37c0e854b0300a5274475cf7df5200a3d687da2269644009b33c70af1d85e2⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨344,103614,0xa930a77aeb53c7e000000000000000000000000000000000000a59cda047a0c0590000000000000000000000000000000000009f8d6dfde882d3800b1b54652107bf4f00ad16bc70f0b343600b108c0fbeea6a2400ab461fc26274ada00af19798e82052b000a9373d79fba545800abf8d4c6b7ea64600a5cb1a1d12dd03e00a935e4db6a728d200a1469da0d3a754500a11ce35db1c84c4009758a8e87f0c09a⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103768,0xaf0f8da6265975000a957215e4ddf40500ad482126904173700a790753799cee8700ab5b23830434cf000a57b171ab5e062e00a9321e37ff8128400a30bdf1730507af00a5650c0b4759f65009d4513e4c6c4e20009d41e8424fde3ca00933d2e44ff68c63⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104470,0xa1a9df71c2f326c00a1b6b721ac8661700a1bf492b2da5a94009df91ec3ec78046009f211838239bcae009f35bf9234bf17200972efeaf6f226cb009952cb4bc93bc860099b0a20ec7e9a2f00ab4def76e94443f00a5a4ce4a967576a00a98fc0abd9521e900a3e563ed0046c7300a7a0675e8d7987100a1c4f620f6f8bd200a5655a2aeb92b64009f42ba6a27da58300a18ccfb8479143f0099ec266249b39ec009959bd6067859e6008fd3c544ec030e3⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104748,0x9f05e454a3cdf1a009f0d23e5c0fe80900000000000000000009b4bbd327c28fb7009b77e56d4131ae1000000000000000000093fa4cf1bf1df910095e0294dc456eea00a7901b110ea269c00a1f7a0b7d72054200a5debe896bd682f00a122cd035d9e5d600a3f60ca02ce8dad009f121c8f21bd54e00a1bb030e5a9c1cc009b94d0e96fbabda009f0d7ff47ec37e600974549488adb3540095db65987c8a1d3008d33f8a9cb55411⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104187,0x9b40c9fcf6ef56e00000000000000000000000000000000000097b124546d5f5050000000000000000000000000000000000009161357ad5ff8d200a3d6753e6d16c89009f2848c8d356e3d00a31af4e1aba2273009d5876f8e0a92cb00a12b5237b17fb29009b4794e1305e5c7009f0b3a5ddfde2450097e13f87c5c701b009b45b706a5e7b4100934b70bfe34ec16009193f8d3cae7d7200851c110bb3d471f⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104053,0xa10e22029dd1b44009b5409b1d07ade1009f449fa68478dbd00998a71a6ffa5770009d54a74f01f4991009771132442e4772009b27a885d0b9f860093f862c018c8dad009745c83be22574d008db6377d01d809b0089933aed5f72bbf007d6e6b0c89021bc⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105313,0x935e318a373f3ca00936f420535c526c009378eb77d8c76b7008f4de497576b54d008fa3d18851a74bb008fce1f0a04e58b700851b82134aa89c400894e440ea24775a0089c86c57a2ea12f009d2ff4312ec726800977caa45385bd4d009b66a69c09aee880095af60e53c2297e00996a590ebc9e78200937f80d3472d2a6009723fd990cd8993008fe8d899873b4e400930d161ceb6278f008b0852288c4c062008154b28e08f509500000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107260,0x8f6637220719084008f75d51e1c0efd400000000000000000008b573cc7ef4548d008bacdc34df4ffb300000000000000000007fab19c446d26c2008558af3b62e46540099437d9364e208100939203a08d5c2470097762d798cd12fa0091bdac96a302470009571407f81e8d55008f8033f7ff5a007009326109f3c7199c008be1ae3fb9ce31f008f22c633f87267b008710d25d49833d00000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108530,0x8b7065e3112c6c9000000000000000000000000000000000000877e28709316dff0000000000000000000000000000000000007bb869b06eb5fd800954afcfe67225c4008f994705c515b6800937a712ed410c34008dc0576f79e34770091711c05a4e7fc5008b7cf95551ebe68008f23ca1fb13d0470087ce50108ba0bfa008b220b4b59b811000819c0ff9e06f7d90000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109521,0x914a41e837f4691008b96c9ff1098f5d008f7578caf5f220d0089b7db49a99e4be008d655f945d37aeb00876b00111d26ebd008b0ec717a0fd5780083875adc0ce5d0a0085d8fa7a2d6b8300079074071087b5980000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 10727495602346352696135795388306018841365358929539819630243606455

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N60
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
