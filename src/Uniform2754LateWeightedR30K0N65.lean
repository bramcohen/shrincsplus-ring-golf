import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N65

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,65,30⟩
def factors := Factors.ofNum 4268 5156 4429

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d343dd4f202e73b00d343dd4f202e73b0000000000000000000d543dd4f202e73b00d543dd4f202e73b0000000000000000000d743dd4f202e73b00d743dd4f202e73b00cf94d4a2e83a10a00cf43dd4f202e73b00d194d4a2e83a10a00d143dd4f202e73b00d394d4a2e83a10a00d343dd4f202e73b00d594d4a2e83a10a00d543dd4f202e73b00d794d4a2e83a10a00d743dd4f202e73b00d994d4a2e83a10a00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨49,65538,0xd5d3a2e32a55382000000000000000000000000000000000000d730ba70a8d0669000000000000000000000000000000000000d763f92b627758c00d90fefbbb57295800d50842704e730e200d96af9a8acf8e3e00d560df2ddd5e08500d9e3fe6c944352300d5d42499078b5b500db41db27ec71dba00d7325d483e6e3aa00dba447f88eb3fd600d770192c8e90e8f00dbc1a4f260a8c2600d301491f9d08c50000000000000000000000000000000000000d721a92e1b7cb4b000000000000000000000000000000000000d779440acc4bf55000000000000000000000000000000000000d7b787f307c3d5b00d5757684cd917d100d54790ef26cd19f00d5f2726ab4db99f00d5b54dc45509ff000d74c2c9c99c0b4600d721fad1b25767a00d7b933bb9547e0600d77b5346ac61e1900d91e29f9dcb0e7400d7c6cb3c818703700d91ea63ebc1ec2500d3157a834a08ed4⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨142,65538,0xd79f4d30aa4e63400d756aea1f99f71000d7c41c25de4763200d77224b6431a73900d7d96e396a8b35000d778a139de988f200d7ccc152a442ab900d755916af8f2c6300d76b52428a7ae9700d57ca7d47ef32a000d3829d25d48a74600cf9daaddbe3ba86⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨420,68921,0xd5f384f01637b0300d5fa2ed9c19fe2800d5fe8f3ecdaf90a00d5319c3db0f571300d549c29ef4efd4b00d5578541b540cf600cf83db61774cbd000d19b08e049cf0fd00d3086f455f0d44300db889f83833503900d757c3ee98a539c00db6b8733b6c8ecf00d7398b7233fca3800db395cb70715c2400d700c54807ebe7900d9e08ad428c7b8400d560409851fb74e00d9194dde3761ebc00d32c7e171b06af700d38df282871ccc500c9a0f544d5768d900d5f035ba7b7b0f400d5f6dfa426e341b00d5fb400932f2efb00d52f17a69e96d7300d5473e07e2913ac00d55500aaa2e235600cf7807a8f6b3ed800d1951f040982a7f00d3057a573ee710600d9137e3e8dba94000d755b0f0860e55100d7ffa63f4e85cbf00d7379fe8faa170d00d7ba3c26c5dabbf00d5fe3b5a751b2e400d754592c04b327f00d55dbc013f9cdaf00d58ec82ade510cb00d3298928fae07b900d104a84e1a93d5300c986d6dd4f1b1bc⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨627,76050,0xd3f5186fe5422a500d3fc24671bbe7010000000000000000000d30acb193bc445c00d31f1945e7763540000000000000000000cd1b97e5a85705b00cf11ad91892f2f100db031ee39fad0be00d5b63fc523e80c100d9b08f917288f2e00d5667a7f66d908900d94ae39bb2e60d200d5007fdbcf8bd3200d7bb52d400f385d00d32c6d22cbc93d500d5b1fd42f6d08c100cf7ae517d8f721e00cf1754da936860300c5f425244ffc6e10000000000000000000d3ed7bedc3e39ed00d3f47e193f09ad60000000000000000000d305636797f73c700d31997bd9878b910000000000000000000cd051e4f26e363100cf0587a08f171a900d76e135a76789a700d5b0a41fa3cd75200d732b441c948a3300d561aa86957b9d400d5d690d4617dedf00d3f952bd4229ecd00d53c932a96f0c9d00d326db350e5055e00d336ba1d127293300cf6e3076b5f0bf100cb81d732d05301a00c59189f43c22cf5⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨492,81224,0xd1a5bde8b567619000000000000000000000000000000000000cf98939f9c785a6000000000000000000000000000000000000c9de41beed832b800d90681199d9e7b400d3b1586110326cd00d798df9caa4716000d3494e41110d06800d71f75531c769c100d1ab16bc6851dd700d55aa730abc3a3c00cfb4ba3f0623a2000d32289212c7f61200cb9ea82fc1f722800cb54ef789e1406100c1facb37033b964000000000000000000000000000000000000d199eb0dc9fd7d3000000000000000000000000000000000000cf88c414bf5c1ef000000000000000000000000000000000000c9a54eaa917c62700d57487200bb4a3500d3a7dfedf3e3bd000d52369098a4e3d300d34179ea8dae50e00d39b1d4094581d800d19f3295fe50e7500d1f2746b2b4150400cfa491c289a89e400cfa3e215c6fb76f00cb7f094a658c37e00c7dbaecccc1ea4d00c1922f572c3af80⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨422,85437,0xd33d42bec2614a600d15c4eb682f87f800d1d6b63bdc93ddb00cff14d2add4a72000d135fe7d853b61800cf26291de2f9a5b00cf572692f75d4cf00cd042ae70d19c9400cbf45e9a44caa3700c750d3d80e205ca00c511bc5e29a36b800bd5901d74e6f760⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨289,89231,0xcb5e91afea6da3000cb68fa703a746e500cb6fd0921e5bd3900c7ce71b0247c82c00c90c02e88994b4900c920f931629bae480c1136e3c5dc64f200c33ffa81ed1a67400c3a83ef27caa62200d33c184898b6ae800cdf6beb04b9a04300d1bae830205a36900cd54161058fe77b00d10e81d788276a900cb7478ec9b79c5200cf0d14607024c8000c92e4671d5b7b0900cb48df6bf78d25700c3e80ef144c9dca00c32ed769c7e069800b9ff7e7b377cd5000cb5f6f38992658800cb69d7f8e92d23e00cb70ae1acd1489100c7d011ba4ed15e100c90cd2ed9ebf22400c921c93677c61bf80c118752d634c36f00c341a3752b0d80000c3a9e7e5ba9d7ae00d19528e16a22b6200cdf7cc6e6d310f300d11d9080b8b1a2000cd54cefd2447cf500cf5e98ddc900bc300cb7556754a327aa00cd603df5acff72700c92f1676eae21e300c9b826a1cae094e00c3e9b7e482bcf5600c1914f9034fa6b100bb02451c4665d27⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨399,92007,0xc7b07214701958800c7bc8603d4987eb0000000000000000000c527f7677a5fc9100c5530b7ac61af710000000000000000000bdd98d6eeb336b500bfbf5571e4d574f00cf9e9cd393c289c00cb45a5d3b7d4aee00cf19d547c5f6b4700c9ab095f20d915500cd4e38eeee5cd6200c7c4ed283f683d900cb4949260fae64600c56fbaa8d1d3a6900c7b295e99df05de00c138a5c2a783f0700bfadab8487a0df000b75b7b31b00a66c0000000000000000000c7b2440ab789af700c7be5d19960aa730000000000000000000c5292f0e995da2000c55453cf38571f80000000000000000000bdd5045deab305f00bfc02f2ffeba59b00cf0a4b27423eb5700cb4703a2759427600cd6c3dd5e16c5c900c9accef233dce0d00cbb1d8309dded7400c7c6c7bb80e8a4f00c9aebb3bc16961500c5710d926d30eae00c71fb988398e42500c1393aaf63dff3200bf1ecfa6def755400b743e1e20dd5904⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨467,93170,0xc50ec242f0e9a59000000000000000000000000000000000000c190ea3f1a52396000000000000000000000000000000000000bb98cc2630e7af800cd02452122ddf1a00c7939e754c52a5d00cb5b6575d47962400c70615358b05fce00c9992d96b669c8e00c51490776f2f37700c794252d98fc2cd00c1bee660014d7e500c50ee8dc9e29ab500bd597fe0e82afb900bd0db1abf70613900b3909d1010b22db000000000000000000000000000000000000c515be7952863c0000000000000000000000000000000000000c19cfcef94b0388000000000000000000000000000000000000bbacd6a7a3bd13a00cf23b0530c80e9800c79d5c1223d0a8a00cd8858f6b39797100c70c6308063c0ce00cbce1f9cd6c438f00c51b915df8fecd000c9c8707d1f67ce200c1cb14e4785863600c731f6be2a20cfa00bd6510c06173cbe00bf309749575cbce00b384e74d5dbd3a9⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨961,93588,0xcb65564ee79c6e600c50209cb1b1c1b900c9de582df68e13600c34de789527cd5a00c917b44090068bd00c15e8596f5f26bd00c70fd80a95e29c700bf1349274e070b300c35be38d715e4ca00b97a618be3b1a2800bb58ca2d13877b600afdf4cb8f3ce59f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨595,99172,0xbdc2178bc6238e500bdd01fe98c001a300bdd957469621d7a00bb18ac17290e1b000bb42eff00aca70c00bb5b04f061366ae00b38bbaf9f8ea74700b58ffbb95544b6600b705042580603e700c723671c76a5f8100c1907205d625bd400c56fb520926e3b000bfe7364933808af00c3942aab4a4ff2d00bddf9eb1b969e6900c16f3f580574aea00bb6a4d071ad47df00bdb3610671043a700b72a5d1d5855c3600b5ce7662c345a8c00ad67e8e6d7bcd73⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨322,100287,0xbb1a9d4196e5bb500bb227ebf79fb1f10000000000000000000b7766be93f174de00b7a91dfa97715c00000000000000000000b13979e20e89d9100b31a2ed99cfb20e00c370c327b3d071300bdf134d4834cc3000c1cd0c77a3cd75500bd2c35bffe4e06c00bff9c2dacb6e25100bb27fb55393482500bdd445904d16d2100b7cad5ed65a3c3d00bb2c77fbcf344de00b384bc5d759fb6300b338b9257b270c200a9b8dcc3b5aecb8⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨379,100446,0xb76df7283edb19d000000000000000000000000000000000000b5052dd28d664a9000000000000000000000000000000000000af0b06bb9d9bcf500bfd11c078d5de0100bb36ebb2965702900bf22d680d6f1c4800b9782b2a1b96edf00bd40988af3a6c7700b7758c71f97f6a300bb2b878008dab4e00b520e6c435328d500b782c6dd2f007fc00afb61c0484aa53b00af82ad129016fdd00a5f3637f1194e33⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨458,100696,0xbd29af9e4574ce200b789fa23e89d03500bb730e7162a267500b5dad0a1504075500b9964d42199a0bb00b3d2b585f7312f200b77457ab87aaa7000b15920eef47d93300b3c6d4ef159acf900abb9d63715244b900abbbe492ae5a47900a1f8b879e1c93d6⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨321,101841,0xb10a05b87bb51d400b11247a3d18b96f00b117b4006b2989300ad41f3d9e824af400ad72c1814af23bc00ad8e9037f3f59bb80a5a572fcb52800e00a7b4fc30468bd2900a91ee120d94020900b97e522261b942f00b3f21f107ce6b6700b7d5de04bae8ffc00b3273f2a64df9b800b5f750fb7799bdb00b11b65e217cfacc00b3bd598374e7f1b00ada0357fb7ca6f900affed56bafad9ed00a948bb942f149d200a9052cd9e39ee15009f7450398fe41cb⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨292,102776,0xad4cc7c6ddc42e400ad56150f83db94a0000000000000000000a9abadf5348c43d00a9e60bcd885ab830000000000000000000a35fabb096737da00a5374a5db28b9ec00b5de53b4d1263af00b134092363f1dc000b523c0c723160cc00af6adf55310a85b00b3380829e036a4100ad5c8ed0dd4c72800b1192947c94bad500ab066f9e48d8e6d00ad5d93a50b0b8b900a5ada338e0899be00a566d8df0542d38009be6964558cd13c⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨350,102901,0xa9ada91ba4e8759000000000000000000000000000000000000a72a63d5e628a8b000000000000000000000000000000000000a12edf57d4d7a3c00b32c4cfe4a69d2d00ad7fdf80f0e96ff00b16e8c8e555564500abc5295d9c7cd4800af8a0cf9432185900a9b6993dfd69a7200ad66b0e8c764bd800a74a38878d5daba00a9c2de710e373fd00a1e8d990e1fc63c00a1c38a0273356a300991a0336743def4⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨416,103089,0xaf7f1cc7c1226e300a9e544be1dac44600add27a9bc7d774200a91d9c6f7f642dc00abf2de2ca07a24e00a7122a064bd97fd00a9bea296e83cd4300a38c749d30b74f500a70b50469dbccd5009dfadd4ea4b07f3009f09753abebe090009528e538d2695ef⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨278,104110,0xa33b2020afeca8900a344d3bc02937c000a34b32e57270455009f7946c87f9b6fd009fb1567833ecb9a009fd147dd58107df8097fd623daded4ef009b010275bac7ef1009b4f761b44c00a700abec04b1fca2c2400a73347d291159bd00ab27e3d4c27000b00a5648b5819623fa00a93677734fd0e3500a34f8a32287a92100a70dc2cb7e6a271009fe58cf241c7e2000a332af7e262ca5d009b7f797724f1d84009b46f683533701e0091c7f83f9a0da00⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨260,104837,0x9f8f45d3aec8aad009f9a42d4ffa821300000000000000000009bfe3fea49a36c2009d20f2540a8c13d000000000000000000095b12aa6fe3b3bf009776e351ce4838200a934f5f266df11700a37e3abaa39752f00a771c713740001300a1b9f6f7564130d00a584ae66ad7e00f009fa1e8e84f08f2600a3594d3cab3f6e4009d376f9ab457c91009faaa639f1fa13a0097ffda132dbfb170097c9f07eda7e091008f307e9a0d067df⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨317,104748,0x9d059af74dcbda70000000000000000000000000000000000009969eeb973981f8000000000000000000000000000000000000937b349c352640500a58732abf888fce009fe119bc9dbdb2f00a3d57d7e8528a21009f175f7477ada5a00a1f14b12ae43f09009d0aeedf546d2ae009fbf7f498e0942900998f319fb907cb5009d183d545f1212700952b528abbcd61b009527590d46aa08d008b6891d77523972⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104767,0xa1f89268c07ce2a009d33e04a06946e300a12e89894f00955009b652c7f807291c009f3f68c768a16540099533a4fa41c1d4009d1b6875e5c88780095e9236a37df368009953771d657817400914067754239dfd00916054bb84381dd008769aaac1c365fb⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105354,0x957d791b5dc9bbe009588f7157bdc504009590a26956ec8f50091c435f9fa905b8009303763779c9607009316519e77cf86d0089a964e1a6d0794008d22f3d5f0f6fd7008d7f713a1d5177c009f38faca4431a7400997c730c4b7e795009d73734cb6ce9c80097b3b2dbe83826e009b8126adc4fca9b009595b696a7031c000994af58ecb0400e0093222b681b23e8f009573373993cb892008dba1a80ed61eb5008d00eb81b66bd82007fc3c81794cc9c2⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105955,0x91b8f8cfa0e75160091c5f3e520b25b900000000000000000008f098f034c869d1008f318854c6db8c30000000000000000000857cb27ed789e24008932a7045d54c6f009b69f5ed49f2b8c0095b669e70ab89a50099ab50b1961417c0093f3b5b33bcb4de0097b9b55129e74770091cedb04af304d900957ed40dc1cd5c3008f4bb8c3127a76d0091bd172442a7bff0089d2d4f748036a800854619a91b89c1700792d86f1650eb7a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106243,0x8dfd2453d51fd660000000000000000000000000000000000008b3977b2c9d62ce00000000000000000000000000000000000081802e4cfb8f9fb00979e00df668a41d0091f4d65ac4da29e0095e6f222bbc02ae00911c3d6f71e99370093f40b63ab16bc7008f047212e5a07c60091aa44ecec474c2008b6359ce5c35733008dd375452e4299e0085670e823ab11be007d22ae92afa8a8600000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107227,0x93d0a846ce74f41008f17fa279fc23da00930dabab34bccbf008d3884dbf86d25500910d9c51b785d4c008b1310d706670c6008db0b075c17b7be00874a66ca450466e00898ea5044b0a970007dbe7cf3cb113c00000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109810,0x85d0dff6aa1a15a0085ea4f7ca004a2a0085f8b65519ac4f4008154901001710ec0081c52292b386c1e0081fc8e77536acd9007513d983b11b2ab007951529cb39d70e0079cdc9296efda65008fef8eb074b4ddc008b279c849b4b1f3008f169035c1ab10900893d2da0d448c56008d0640413576c40008701433cb370861008976876f948062f00830fc8d8c2fcebf0083e7e86f14295ac007b0baf0c682dc630000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113250,0x819b8b4bdc18ac90081b154f55afa7de00000000000000000007d1419011e60e21007d7c2c34622193100000000000000000006f9f903623088ca00755bd62d9e4669f008be398df0d324d300871cafd3016538f008b0697c01e3aa40008525ae56067c18b0087d83637d4f13020081bfc62d076f90200854312e8c4be833007dbc418758e445a007fc630ab8e35fd300771406f3965a3810000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,115971,0x7d69b6ea7eb74340000000000000000000000000000000000007907a614a044cde0000000000000000000000000000000000006bac8413472e8980087b755a25aac7650081fff0b9a97f8650085d16b876dd35e100810103a2905096f008396774f2ae2000007d79b0d475ceec7008110129f755680c0079619f822ed2d57007b94a2f0975721f00719fd4a96916c120000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,117936,0x837c31ad37df044007db7c294d3b71a700818b7837b0d8386007bb092769e76343007f50c958cc833fa00793298da337e536007bb210e56e125b60073f3d263b800873007732ef43449fcb600690023f5f6bab0f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 3380703734884490671411279705426604772317589088161494701906097614

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N65
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
