import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N65

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,65,26⟩
def factors := Factors.ofNum 4268 5156 4429

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d343dd4f202e73b00d343dd4f202e73b0000000000000000000d543dd4f202e73b00d543dd4f202e73b0000000000000000000d743dd4f202e73b00d743dd4f202e73b00cf94d4a2e83a10a00cf43dd4f202e73b00d194d4a2e83a10a00d143dd4f202e73b00d394d4a2e83a10a00d343dd4f202e73b00d594d4a2e83a10a00d543dd4f202e73b00d794d4a2e83a10a00d743dd4f202e73b00d994d4a2e83a10a00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨49,65538,0xd5d3a2e426e0c66000000000000000000000000000000000000d730ba7153e49d9000000000000000000000000000000000000d763f92c4a3134400d90fefbc3ecaa5b00d5084270d80c4e800d96af9a966e508200d560df2e97b89fc00d9e3fe6d904c87d00d5d4249a0416e9800db41db289744e6800d7325d48e98271a00dba447f97633ea500d770192d764ac4600dbc1a4f39a4dd2000d301492484377f4000000000000000000000000000000000000d721a92eba700aa000000000000000000000000000000000000d779440ba3a627a000000000000000000000000000000000000d7b787f42b758a400d57576858a39d8800d54790efd40243400d5f2726bb42f5f400d5b54dc53f9e88000d74c2c9d46cdc1400d721fad2514abd900d7b933bc7fdc69800d77b534783bc13e00d91e29fa7ba43d300d7c6cb3da538b7f00d91ea63f9378f4c00d3157a89760b7f4⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨142,65538,0xd79f4d364f10cf200d756aea62c4047f00d7c41c2c2c2fb0900d77224baeee7e8200d7d96e404b55df400d778a13eea2a07e00d7ccc159d085c9800d75591702081f6300d76b5249541f18600d57ca7ddacd59be00d3829d386415b0700cf9daafb20ec602⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨420,68921,0xd5f385072a573af00d5fa2ef0ec9979e00d5fe8f5607ab4d200d5319c5003b12b700d549c2b1a4f793900d55785549a7157d00cf83dbafa8c7b2c00d19b090c9ecd1bc00d3086f5cf5427c500db889f927c7d3c100d757c3fc1688ab000db6b874234a900b00d7398b7f1dab48100db395cc46cbe18a00d700c553aa0696200d9e08aeb2e66a3800d56040ab58e7a3600d9194def47945cd00d32c7e2f8fd41e800d38df2c25a746cf00c9a0f559a6740f100d5f035d0035136d00d5f6dfb9c59375a00d5fb401ee0a548e00d52f17b7c1875e600d5473e1962cdc6700d55500bc58478ab00cf7807f17cabae600d1951f2d88bf19700d3057a6d6a3b7b300d9137e490abdb8200d755b0fd0d4049600d7ffa653a65e7f300d7379ff4ff5ad9700d7ba3c39a14bb3400d5fe3b702d0727f00d754593c49bbae000d55dbc1316bdd6400d58ec8431ac3ed700d329894004cd1d700d104a87b2003efa00c986d79dcd4a1fe⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨627,76050,0xd3f518ab25cf07b00d3fc24a2a4f727d0000000000000000000d30acb41b4fcd8a00d31f196f3bd47770000000000000000000cd1b986ae82398000cf11addca4471c300db031efc778072200d5b63ff06338ff300d9b08fbd229231a00d5667aa4d730cd200d94ae3bfe41b68c00d5007ff9ad0204600d7bb530a977939000d32c6d4caced45d00d5b1fd855d7f88100cf7ae568bc1ea1a00cf17555ac6624c800c5f4255f4a313860000000000000000000d3ed7c2431a821b00d3f47e4ff0e50950000000000000000000d305638d7892a8800d31997e4480c5a30000000000000000000cd051ed978a54e000cf0587edc363e8d00d76e137d79f510f00d5b0a446f457ac000d732b460a91d9db00d561aaa8be889ce00d5d69107b364eef00d3f952f42299ca700d53c93517f7f4d200d326db5c42ef80400d336ba4cd17b34000cf6e30c96de53e800cb81d7f582b2b7500c5918b95664aa66⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨492,81224,0xd1a5be779e56488000000000000000000000000000000000000cf989450f175c05000000000000000000000000000000000000c9de43f6de905fc00d90681618015c9e00d3b158db71f972100d798e0127b6cc9000d3494ea367bebfd00d71f75acffa60b700d1ab174bd72d20700d55aa7ab6c484d500cfb4baf3079336700d32289a53cedc6600cb9ea961db6378200cb54f1516b9a9db00c1facbd5194a814000000000000000000000000000000000000d199eb906bd6226000000000000000000000000000000000000cf88c4ba20c6c7c000000000000000000000000000000000000c9a550d8f13b72e00d5748785d2d28e000d3a7e05c1b0177100d523695d3d2386500d3417a4392b134400d39b1dc0d3101bf00d19f33191b72d5900d1f2751b8364cb400cfa4926a6cf7a0900cfa3e2d5dbbaa1100cb7f0a77b28bd6300c7dbb1a77e6968100c1923458e60f727⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨422,85437,0xd33d439fdca0be900d15c4fa33bc710400d1d6b79d6e9aa5500cff14e96905e28d00d135ff7e2ed863f00cf262a18d9e0e0400cf5727de502ee5400cd042c0ed862f3200cbf46131d85868c00c750d77f91e2c0f00c511bcf9e71905100bd590ce3e2b10a0⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨289,89231,0xcb5e94db8f64b9900cb68fda4c0dd58b00cb6fd3cc79e6e5300c7ce782a55ff46e00c90c064f761458800c920fcb0243b92e80c1137150062ad0e00c34002eeb3bf05600c3a84880dbadb7100d33c1a55f6b4b8800cdf6c21281dc4ed00d1baeb483613a8800cd54188d6d484a800d10e83fae0fc44b00cb747c2af047dbb00cf0d16f9da0efce00c92e49ffb6e5dc700cb48e448131b21900c3e81930dfe081400c32edc691fd203f00b9ff84f3f28196c00cb5f7271bcd174900cb69db3aee4a13b00cb70b162a753a0300c7d0184e7c227e400c90cd6618925f4200c921ccc2374d2e980c118784fda788c900c341abfec72df1600c3a9f190ef1ca3100d1952b8064ad11400cdf7cfe0c1e1f7400d11d927cac0bf3200cd54d185599e33700cf5e9b9f0c2164f00cb7559c11db496c00cd60415577ef91a00c92f1a11c9f778200c9b82d0362f260200c3e9c240f34f6d400c19155aca0038d400bb02486d53241a9⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨399,92007,0xc7b07b27b3694df00c7bc8f2d401f0380000000000000000000c5280093ca05de000c553150574b53ea0000000000000000000bdd99482cc12fb200bfbf6d0844223d100cf9ea316474408200cb45aaed7aafb3200cf19d9e1025a9c800c9ab10ad23a32bb00cd4e3f1d5a775f400c7c4f660e9729ac00cb495076667cade00c56fc470eb4243700c7b2a31a4370fea00c138b2fc7f7f9f400bfadb24c8f89afe00b75b81bb473c04b0000000000000000000c7b24d491c1579300c7be666e72b0c760000000000000000000c5293856c09592400c5545d76c926e7c0000000000000000000bdd52584a885e8d00bfc046cbda2db0a00cf0a4f289a39faa00cb4708dcf7151c000cd6c43bebab249d00c9acd66a522b90500cbb1e02b27ac80900c7c6d11fd28046400c9aec4bda1b715400c5711778120827f00c71fc23486ac9b900c13947eeb1abd2200bf1ed43843359dd00b7440e53e5d056f⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨466,93169,0xc50ece2812f8181000000000000000000000000000000000000c191027ae094c10000000000000000000000000000000000000bb98f62481e311000cd024d8c5ad628e00c793ac17643f10900cb5b71ac642e30b00c7061ed9dca5eb200c9993dc963cb28000c5149c7345023cd00c79438146595d7c00c1beff56ffd5e0a00c50ef995846839200bd59a084db2b44a00bd0dd94e081c42600b39120443951e47000000000000000000000000000000000000c515cc0bc54dcb2000000000000000000000000000000000000c19d1878fab65cd000000000000000000000000000000000000bbad18a2fc4222900cf23b9d524171ee00c79d6be6c7186e100cd8866c1d2a4aaa00c70c6e1e6f36e5700cbce31e812d4d1900c51b9f07866318600c9c885d6093adb400c1cb312b40adae000c73209a0fd2a35a00bd653745bbd4d6200bf30c40c40e8ea600b38555e7144aba0⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨960,93587,0xcb656bc78b9156e00c5021ca6f15b22600c9de774eba225e600c34e021c0cc04a700c917c8d7d8615b800c15ea685ea8ddfc00c70ff011398ded800bf136bbbae6572b00c35c0e32ef0ea0000b97abea3ed8fc3e00bb594e353f9eedd00afe0233523e67c8⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨594,99168,0xbdc261da3bf2dfc00bdd06b89877fa2b00bdd9a3c43e6a41b00bb18f0b15e062a400bb4339d95e12a1a00bb5b51e01cb826100b38c85d58b2a79300b5909c2738e55df00b705636007c09b600c72382a2d03a25600c1909f25b0b58a800c56fdd7147e6ed300bfe7758fcec92f300c394605e82a197700bddfebc6684373800c16f7e3d798dbfd00bb6a9be23f8d27700bdb3d0c8742ab0200b72ac5882dedc9200b5cf810ed8baab200ad68fe31462e953⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨321,100279,0xbb1aec4bffc96f200bb22cee63692e210000000000000000000b77700acbb60d0700b7a9bbc8ae8665e0000000000000000000b13a87cdd08acea00b31ae1279e39f7a00c370ff70ed8dcb800bdf194b1eea122800c1cd6430ce1de6700bd2c789c856927200bffa36adbde66cf00bb284c407f1b45500bdd4cbc347c90bb00b7cb79aa0fe467700bb2cee6d3b4907300b3858ebb1ca3ee200b339dc19736023b00a9baf864728b8df⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨376,100434,0xb76ea7a545ed214000000000000000000000000000000000000b505d81d0124822000000000000000000000000000000000000af0c758423e22e500bfd1ab5e81cf49e00bb3758b47c357d800bf233c4fc26308800b978c088b64050600bd411c1a2c73d5c00b7763e9ebd5280200bb2c1cd956f73e200b5219816428695e00b783c93caefcf0a00afb7d525812ee4d00af8555cd214b87200a5f8209788776b6⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨450,100675,0xbd2a599da79940600b78af84c8d14bc700bb73fcceac2e16800b5dc28bae83b42d00b9977d5eecdd02900b3d44b2a6c64c9400b775abffc175e7500b15aae69589875600b3c917c033d926200abbd9fad6df55ad00abc1f192f8ac38600a301727ddb1d48e⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨311,101800,0xb10bcf7c74938cf00b11418951d1a0bc00b11989a86a3968d00ad4520cf89c807800ad7626aba09d32e00ad921568c63fd4f80a5afcf33f9859e400a7bc4fed5c04e9900a923210cb128c3f00b97fe6cc132185c00b3f47ad2d7f421800b7d8121f196992600b328d44d66144bb00b5fa1b0286020e500b11d3ec034f02e800b3c0703877f228300ada3cf03014f85d00b10204b25a001b400a94d57554998f5c00a90c650bf80ac39009f81d6e04073ca4⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨287,102698,0xad503f93df332f600ad599a2f66e9fbf0000000000000000000a9b207d8f4f8f6f00a9eccc5c855f3260000000000000000000a3696392da8d73100a53ece668d0a23600b5e154330076eff00b136458ea88dcc600b525dde357209d100af6de6d60bef06c00b33abc62954f35e00ad601d235512b0500b11c355ce67420200ab09f180a42a3bd00ad62d56934e1aa400a5b6815a892c34d00a572735f0faca29009bfa7960b1ac140⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨347,102784,0xa9b3c5b901d606b000000000000000000000000000000000000a73015ae809913d000000000000000000000000000000000000a138a1d1e1dc52d00b32ef8c9e6c30ab00ad83c3b3965ef7200b1724fad50461d200abca72cfd33c07200af8edaa9e32962300a9bcc92305496f200ad6c12774f5029600a75038969a2aa8000a9cbe4d84b2f95e00a1f685de9d6f2df00a1d55ddfcde930e009925ab370ed4899⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102940,0xaf8376919f6bbe000a9eb762ffd091ed00add88ddc5e85afc00a921c90c4f5d1a000abfa7fa2db9470100a716f1048cd941200a9c6ece7e228cd500a3953e428db68f900a711c0baa216ee8009f0562fab3549a0009f128bfd33ba79700951c0ceb024646a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103617,0xa343c8efadd16da00a34d3c137679a1b00a3538a7d011ad80009f8cc8c2485693b009fc40dfbf80b5fa009fe34cd56f70f95009903627cb6bafc3009b184af627a5868009b63bf0c1b2b5bf00abeab445b4610de00a73663654c906a900ab288c52286b7b800a569f1714e6ca6900a93930ebca7a23500a357b79a4878c3b00a712330fd91a068009ff6efb8c33c32100a33bbfe6fa14022009b939a2f97081f8009b3327385c03c070091aa40563ed3be1⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103865,0x9f8868b469ae978009f934f1331597b500000000000000000009bf4dc41d17d93a009d1c6457ef9e221000000000000000000095458a171b1150e00975b8d77468eeb600a92592e9b1c9a3300a3726b7dc31dd5f00a761f2b80a9ebc200a1af6245f81458d00a576bb1f7a87234009f9ac778fb5f91100a34e94b409012bc009d329ea64226c90009f9b681075ff7d00097e6009a80c508f009718f495698c4bd0089b5484dbd24a0a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103696,0x9bd174b9ac664220000000000000000000000000000000000009934ec2b1f288350000000000000000000000000000000000009169f864d51600500a55364aec89c4e8009fac05f3820061e00a399f445dfea8c0009df3bd3fd0d4d7a00a1b2f5ed167defb009bdba64253d0952009f83e86a91a4d69009959b2176eb6cab009bcd7225e2af8de0093a93685ad8cbf6008f3819372a6444f008334ce37307f20d⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104101,0xa1862904438e64c009beb35e8c4b1482009fd3b6df14d2f9c009b1bd6b4bb8ceeb009de70b7b5abfde00099064e37fb4639a009b9dfb110dcc124009557a7dcc502f310097aaa39b5f3ef83008daa09cecff0e4800871e1d1eb2f80ea00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106089,0x93d9ce355f15c890093f20fa9e696a9f0093ffcb7a337b01e008f96f357897cd4d00910604f590da1be009122d77b756b34400850737220512c04008941df73099a5aa0089b8a2a644b0180009db0054cf4d5dc300990dcf18c137410009bf889ab22e66d500972dce78ee8a2d00099f398f2204a654009504938a6d55284009781af011e3382c0091350ce0ad268a90093364325e11b9700089fed8d391065ed0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108804,0x8fc6ad7c0d7a30b008fdc402a859549400000000000000000008b7d348848a659b008beddd3660ea61200000000000000000007f8c87aa35f981700854be7bce91b5330099bbcb3516a8a7700951234626832a4b0097f80daec0b31a200932954361333b2f0095e21340c39d629008fea90b66338a8700936b0924ec9b8ae008d19a6d7df0ac0d008f3d26e03c3fb2b008707627d287b25b0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110707,0x8bb5ddd5c46cbf200000000000000000000000000000000000087925e8122fde500000000000000000000000000000000000007b98e3a851399450095af25ea706168e0091086a407e77ca50093e1426c709fbe6008f1988e72de7a480091c3ff83c237636008bc68647c6352c4008f511ad28570ced0087f81d27d77b614008b3058b8ac0736a00818cc8fae4d6b390000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111980,0x9194e653bb833ab008bee2dfb0e630d1008fbe3cb6094cc58008b0352802d51b64008d9b36f636fc4bd008797135493f8567008b27c207575b9ca008391b80f1ac4ad30085e47de79e0bb780077e8d1586edacbd0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 70436702926105384439304077526286701843408473125308645178509460116

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N65
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
