import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N64

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,64,27⟩
def factors := Factors.ofNum 4270 5170 4433

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d344be6e6c093d900d344be6e6c093d900d344be6e6c093d900d544be6e6c093d900d544be6e6c093d900d544be6e6c093d900d744be6e6c093d900d744be6e6c093d900d744be6e6c093d900cf95ee0a070b8cf00cf44be6e6c093d900d195ee0a070b8cf00d144be6e6c093d900d395ee0a070b8cf00d344be6e6c093d900d595ee0a070b8cf00d544be6e6c093d900d795ee0a070b8cf00d744be6e6c093d900d995ee0a070b8cf00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨50,65538,0xd5d2497448470c900d5d307d7bcb32620000000000000000000d72db91affed46300d7304d2704e3ff50000000000000000000d74f7f836727bed00d7634f58e3ee01d00d90f97ebd9c730700d507ed5eed5faa900d96a83fdaa9312400d5606d12d468fd100d9e35ea5205848600d5d3898d99e949500db416ab89e70d4c00d731effe9a81d3700dba399f9feba2bc00d76f6f5a100792000dbc05b085fa91b900d1f86f0e2683fae0000000000000000000d721abd847cdcaa00d72223ffebf74380000000000000000000d77698fcc35ea9200d779da1a6f229380000000000000000000d79f03c485b23fd00d7b80578dccfff300d576012e7fa7b5900d5481efe4e9347100d5f32ade3db30ff00d5b60ab342334a800d74ca5818aff1f300d72275dc4262be200d7b9cb99b398f4800d77beac4cbdb69e00d91e7919e2cf1b900d7c7535e5799c3400d91e8a5c4b3327100d3108cc1ed0b388⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨64,65538,0xd734b2ef3661a0a000000000000000000000000000000000000d714f6548f9410a000000000000000000000000000000000000d51277c3dd3974500db32222a5d4606500d7196dff6f31b2d00db4ce6df5992c6000d73014dede14a2200db5c26baceaf06400d735a77826af8a900db5212f93e71d8a00d719432d8db323e00db0b4422e73c00700d53d44439fa148900d72eaaae9a141de00cf67eb20e9fdc08000000000000000000000000000000000000d77f7fe33b22cae000000000000000000000000000000000000d757a284081ce1f000000000000000000000000000000000000d5510176d38d0c100d7aaa20f05b064800d75de52e097625800d7d08ed2834d24d00d779f91dc14d55200d7e694fcb47f1e900d780b48a937322b00d7d99b263d46dbe00d75d10036bdddb400d775b8451d477d100d58706d595ce59e00d392cfda808886a00cfafd7aab42ed2f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨174,68897,0xd7c48cd2650e1ce00d760babec99e4f100d7a52e788f0a59500d742863d34fa02800d76dbd1d36966fc00d7097303dee8a3b00d71c61309e9174400d56fb1c63db89bb00d553d220c30637600d32cff26e0138c900d1062b553463b2600cb70b27aa917ee9⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨343,75925,0xd50090865b2c70000d50542dad9501f500d5085882c81667900d306f80d96796dc00d320f752136d2b100d32fc766b875de500cbda923bd83cc1600cf2250d1979827f00cf7f7dc95f92f0700db0caf79b24584800d5c6a705e9b09a400d9c0f7eedbac09700d57434eb8c22baf00d957785e3b8454700d50a727f8a190f100d7cb797044d564300d3392db83b025b500d5c41eade5e0f9500cfb884006154d9d00cf93ee54805208000c70ec0a2d009d8100d3fdb9e60e8d6fc00d5038f47856a67400d506a4ef7430af700d304b9a13d16b7f00d31eb8e5ba0a75300d32d88fa5f1328600cbc9314f65a41ed00cf1df8967af1ff500cf7b258e42ecc7d00d77c9533cf47f4500d5c3f7e696d69bb00d73f2e38d450e2000d571fa0c734af8900d5e9cfaedeb49af00d508beec363356f00d5491eef9f8ec5a00d336ef4be19fa5700d34506ffac87fe800cfb42bc544aeb1500cd0f6c5e4de633400c7004bc8c48d11b⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨495,80929,0xd1b878a11b3fd1300d1c032297c2ef870000000000000000000cfa25a81d26ccc400cfc8c726d273a8a0000000000000000000c97f5e6257d63e500cb858f9c987307f00d9117864afbbb4900d3c3ec1c152923d00d7abc63ee3a46ff00d35941b2a3d9ca900d72f73788d31ed200d1c58993e520b5500d57592cc0ae07b400cfe21d0a26414d100d34add8d76bb6ad00cd12b53feafc45a00cb7e3e918d197ec00c3506e54a9ab23f0000000000000000000d1b1cf184bb176d00d1b97e8e135b8ee0000000000000000000cf99b569ca9f6da00cfbff40188c5a8a0000000000000000000c95f622f9a03ea600cb743aed33f505700d58511b240f6a9300d3be41c26b7789d00d5319828fc4612d00d354b3ea1460c3d00d3b2d71891e6ec900d1becf1bb41a1b900d30cec28c68b6ac00cfd92cabd25877e00cfde574d7c5d67d00cd09a21309bb27f00c90b3160646473700c31604e43c05cca⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨481,84478,0xcf548dc0b7f4769000000000000000000000000000000000000cd349137d13c9cb000000000000000000000000000000000000c74c307f7ff7a0800d5dae44c27d8ade00d18215f3236fd1100d5630e2b37d114600d1191326fead44700d3dc52c471bf67d00cf598ecc3b87fac00d310e5cca232fd600cd4d008c3cfb7ee00cfafcb3daf7de3700c927caa82ab34fe00c7da32a936ddac300bf5dc280c9c1a08000000000000000000000000000000000000cf4b3131eb4799f000000000000000000000000000000000000cd28c79308e3407000000000000000000000000000000000000c724f1a976a11e400d352cfbe333d3bd00d179d9b3f9f4fda00d1fd05dcdb6126100d1128c5dee0077d00d1569294014d4cc00cf5022cdd96a1df00cf8ab95844582d400cd40ee143a2004900cd3a2725a332d4c00c911e815f4781c500c54d9ced3e317ff00bf17b191b41eac5⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨431,87544,0xd106ea10a44e05c00cf1cebb1edb015100cf7c61ad07ff9ab00cd8c1ef600cd6c200cde676ec490f97d00cbc51792070931a00cd04aa7379a4c9100c980f6bed15139a00c96e25b67dd25e300c3d89f2c7ad8e4100c181bf2fe5e7f9600b9d86182ed200c7⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨293,90623,0xc905201ff56988700c90d245df7199ab00c912683895f806800c54ed72543e1c4b00c58546d559f5fef00c5a44b32be0584e7ebd83570c355226e00bfc17da8949d4b100c129e5aaa33dd6100cfee0f330c3066600cb86714ae44764000cf5492b9a47982200cb03958b17103ed00cd980494671fd4700c915fe81433d61100cb8cf8a49f97a6700c5b7f9de7628b4e00c7d714f357b53e100c156aaa596e2ea600bfa5873de8a7f8b00b75f4b6535dcb0400c905c587fd33ad900c90dc9c5fee3bff00c9130da09dc22bc00c5500650eec5c9500c586760104da03800c5a57a5e68e98977ebd8a6093fade4c500bfc3d054180405400c12b0f0064f133100cf3d75ecf0dc66f00cb8742474e462a900cdb860df2f38e6b00cb0422632a43ed200cd09277d3ba778700c916a3e94b0786500cb049f67fbe65fb00c5b9290a210cb9700c73c823da4c015200c157d3fb589647700bf184a73b84baea00b762be75982a6b4⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨374,92959,0xc53b9e550e8803900c544b718fd764090000000000000000000c1a677a87c5a80d00c1e59ff44846ed80000000000000000000bb5412bdabb24c800bd399e0f47456ce00cd38ccb11eafe8500c7e948c9e58e29c00cba4a5893567ce800c73d113204cb29e00c9ec371ff802f0000c54b0c0a1d7e77200c7dd70bc142d17000c307d93fc8f8ac700c534a01d906ce8700bdb684f1be0493600bd31b8e3af7159100b3e90965197b4210000000000000000000c5439d65b6dba8800c54cb9fcd9a5bc10000000000000000000c1b4962e07ce75d00c1f3d6c7fddddda0000000000000000000bb670f40b80653500bd48b8a289de9c200cf61cf071745d8200c7f4272136949bc00cddbcb7d02783aa00c7442bf20de412400cd165f8d0c7b69500c5531189197691300cb0e0469de4920500c30efc5fd22bb8a00c75d165b70ac2fc00bdc5d791e1c6ea900bf59cdb10921a5700b3e263363364272⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨808,93844,0xc18576051c2d136000000000000000000000000000000000000bf1bd687f559f63000000000000000000000000000000000000b921f2688ab12a700c97c56cd266543700c5284bf6c1ed94300c7fb9fa2015b9f800c37d8f195c6176d00c7281300c82823900c18e0c12cbd8d4700c5212ff262aaa1300bf3d418c9b7b98600c17e8cc33254d1500b9e3ffccb49587c00b9794e2601d488f00affe52f0bcf5bac000000000000000000000000000000000000c19a016911a62f2000000000000000000000000000000000000bf2fd34a8f4868c000000000000000000000000000000000000b94e48cb93058fc00cbae33ee6bbdea500c535689dacd34cd00cb1f165fd75499500c38f3365415692400c94ee3fe9265e6d00c1a2b93c0c88bf400c74719cb99ba1fe00bf51a2f9ca0b2b700c3b0b417899e10100bb0c3a7042c6f2f00bbaac574dd71f6000b14cf4a8363a584⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨898,94083,0xc902e3a8521a52600c17db73b01cd1af00c7589daa714c7b800bfec94116477cdd00c590397b546430500bf0208247344afa00c381e2d6821c52400bb96a7168d884b800bfe92bea4092de900b7218049f77715a00b7caa8aa9cd157300ad67610d00f58e3⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨531,99361,0xbb4dbe9a632efb000bb5816cb138f79300bb5ee20c80cc76300b7a42732373864d00b7e2a547a0004b300b90320628193cc47eb12d3a1aebb6b9a00b32db44d1d3b71300b38b20df0d0df3200c3b1a8e263def6400bf28b52295aaa5c00c311391334e863600bd68a61a9d4be2500c12c57a0c4d11b600bb6382fdf49b8e400bf11dadd54edea500b90e6c90f6f052900bb48b69fb1c5dfc00b3c44e02df63e4500b3608359937f6a200ab09c321ea4bc4b⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨320,100275,0xb7a5bf5e498db6900b7b16962746242d0000000000000000000b5196f7114856b300b53f1ef09e5eb040000000000000000000add61768e461cf100afa76d70dc2dedd00c1126b00ce3230f00bb715064776464000bf574d2b127e25a00b9be728a7fdebab00bd7957a6fafedad00b7b9881672adfa200bb5ec34e192f5b400b5582e0cc31704e00b7c50a09310d7e500b124dad78bbfcde00afd1af173a6e78700a7484d59bc5ca22⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨373,100372,0xb5123a5c089f7da000000000000000000000000000000000000b188aad411053c0000000000000000000000000000000000000ab8f3f7e15d798300bd5bbff9c7362af00b7d03734df7c1c500bbb355d7c28194100b7192c77e631bc700b9e0b4c96289a1f00b517ddf3e7f86e900b7c21c15003f6fa00b1b20a86deb178c00b52311b4d703f2d00ad480d2f77998d700ad2044c6796a16f00a371dea9d4e101e⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨448,100659,0xb9bf1de23128fcb00b5276ac89b3a9d200b916c61b265456700b3643611fce6fb000b7316c8860ca12200b15e6124b0b7e7500b517f0bfcb6721200af030f8da53af7a00b1555ce0ff7725400a94a1bf65f5a3d200a94a9f753972193009f774f8e73ac627⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨307,101868,0xad8fdfc17f165cd00ad9c45c8be3404b00ada46a65292adf400a9e3526b93d873800ab164b3503d51a900ab2b2aa96d667b57ea33d53bf48119fa00a5478f5b7fe0d8200a5adbf654572b1200b71ff791d9692b700b1769e6b44c777000b561ceef58a7cff00afbbf56f67c76ae00b37adaca7adb49600ada9f6a06de727600b14ef125d22fe7c00ab38696d3536b2e00ad7f68f0a41e19100a5ec498e81fee8700a589b8628ecfeb7009d182d6859ddcb5⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨284,102840,0xa9f4481b27257bc00ab01211ac3e02720000000000000000000a74129b2a59d40f00a76cf94a4794f190000000000000000000a108da00e29200000a1d40d96a62e90e00b36889f14280fe200adcfbe855ddf04400b1b78ae80e61b0b00ad10f865d720e4000afd5c048588a59100ab05fe8d3a7ac2600ada6e12598ba70900a78a1dfe3e313a300ab069bcb6037b8100a3428c6af876fcd00a30e762d5975e4800996e58352a26668⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨345,102971,0xa742e30c590a916000000000000000000000000000000000000a3c0453a693ca700000000000000000000000000000000000009dc7ff92e10392300afc481f9dc98fd000ab20e03da9e17cd00af13fb90cba104d00a954c950fed3ec800ad287c2835b55c300a7499a9dd16c96100ab0db56738c20a900a3f01021ca0abaa00a752eed5acd99ed009f6f98abe9c7e1f009f541e4f9b6cd7b0095a64b9f5ba7e97⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103149,0xad2039b60643f0400a76cb0cd9cb5fa700ab5ebd77ab751f000a5ad0a6ddb7091d00a976e0b0171399300a39b98fe6e916bb00a74f7873a682e8800a1297600264c89600a3916fa16cbbee1009b7be30f40ec63f009b8b9f7dd11b0e6009195ac560220546⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103841,0x9fdb62a9cd839dd009fe95445e4d5bbf009ff2a2737b647de009d21923a83f5834009d4a2431a54f89f009d61139842ce71500957551e06bf63080097958915b681a0b00990199158dab48500a96b77bfeb2d2f300a3caa8bd6ce7a1a00a7b644799a1e67e00a30abc10bb4aeff00a5cd783597d7cab009ff8cc01087f2a500a3926aadb17087c009d6f7d7c177e8a8009fcc6bfde8607490099245fb2414385e0097b804fa2519464008f2f8f9a0f58830⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104097,0x9d1ee0450e46f87009d26e4252cc90cf0000000000000000000996c013c3463cfc00999dbc10a6b99d4000000000000000000091d260952550df00093f5389e5b6468100a5b121db062193500a1108f4ff12b33b00a50477ae4a79fe0009f3c95c1677bcba00a312ec1836c98a8009d2c6291891200d009fe90931cf0bf1e0099be4929c1c391d009d2af55ef62029900955f0d9b16cc51a0093906cb0300f4c9008731abe6e3ff5ad⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103928,0x99532d65d9a876600000000000000000000000000000000000095bfe588576e5670000000000000000000000000000000000008f02b308834b0d500a1f2eff75a17453009d39d0ca43b1d0200a12c9b6cfb2ab32009b6d732def43907009f3e01acb2086dd00995aa5eed77a19b009d1a964926ad4af0095f59d219c358ea00994e8229f68e1ce00913237244a9cceb008bb590a357baa02007faaade9bda783f⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104324,0x9f1dd1902876a44009966f1b8fb60996009d55dabec0cb24c00979dd1ca0c6a530009b6305278da07c600957d3a6859e60c800992cc6e0c07990f0091f148fe8bf0b560095348ea93940be8008b305d51bb4b2a200838c21f2c60df2400000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106302,0x915757dc1f21a7b009168f830ffd8563009172f316922529e008d2571211640370008d7a286746903d3008da3dd7482cd41700817815e48e38b2d0085cbe566749640d00873acaf16ff72ea009b3b8e771e180ab0095892ea8b8bfca700996fbe4b333d81b0093b6d13b6eedf6e00976b369af25fa12009179bff167f32440095177eca650af7a008dbe36b3b756d6d008fbf186727997b400876cf3cfbe30c470000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109011,0x8d48b4d2cbb82ca008d585ba2e11ba110000000000000000000891208ce34c6eb3008963765ca6ade5300000000000000000007d1b4897328ec3d0081da3b0111b4c77009743559cd240e2e00918e970f6b4d82500956e7eee8442f20008faf44f278b81a600935da6b0370837f008d62be388a39e900091067a288297cd8008995a691b5c2885008bc82a17337d5bd00837853d725e95350000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110914,0x893bd927b14ee8e0000000000000000000000000000000000008520b3e2bc5f37a00000000000000000000000000000000000079241cf7a88f02e0093396285e5a606a008d7f7664661b30500915d1c463e6898f008b9769e415e0b14008f47142d88148d6008947e9c2d521ec1008be65ccb3e0901c00856a29c1d41cd130087b5250200d45ea007f1b77408fcd4a10000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112188,0x8f25a30e5e64506008965863cd0d59dd008d42fa80298dea10087766ea50d2ff7d008b28eb95aad95570085250d6fc4e09a20087a9dff064ef85e00811ff982d77b86200835ba7b9f25173e00755d36ee050d1740000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 24488555023176024787598789233748187475613065304811604239716478613

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
