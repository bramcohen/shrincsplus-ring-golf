import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR32K0N24

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,24,32⟩
def factors := Factors.ofNum 5607 10967 6336

private def p32 : Recipe := ⟨0,65537,0xd1ae8b73c24c40500d1586f8fcea366a00d3ae8b73c24c40500d3586f8fcea366a00d5ae8b73c24c40500d5586f8fcea366a00d7ae8b73c24c40500d7586f8fcea366a00d9ae8b73c24c40500d9586f8fcea366a00dbae8b73c24c40500d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last factors row) ck32

private def p31 : Recipe := ⟨787,65538,0xd7e2f44dc6f262700d7e47a53b6d58b500d7e57a7bab79a8600d90a60807b7f7d800d9107712cc8e52500d913ef205138f6300d7237a34c080b7a00d785b396ad9732600d7bb0345fa14f4e00db416e6ec6dea5f00d735ee5fb76b65300db9ba76b685852200d78b440e333515000dd00d3aba8fdb4400d7e62900211371c00dd318ba0b94fe1b00d91622a717b75ea00dd41c16e03d5d8900d7dba3c51f0dca200db9b08a0d00385b00cf613909f396edf00d7e4d190791cfcc00d7e65796690025900d7e757be5da442b00d90b87d60879d0f00d9119e685988a5c00d9151675de3349b00d72612b129de39000d7884c1316f4b3c00d7bd9bc2637276400d9d6523b370e69700d73700065e2725700db2d71fa90fc61900d78cb2dbca191ae00db78928449d9d4600d7e80642d33e0c000dbc0826e365ea9b00d91749fca4b1b2100dbd5cf841762ae200d7de3c41886b4b900db14f1976125ad300cf86483369183ea⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨932,65538,0xd7c02ad836c4b7100d7c31acfe2a294b0000000000000000000d74fbe6031f441300d75c73bb10b699b0000000000000000000d311976441c09af00d3c7ade2b52e06500dd0d1064787df9600d7e62036783b21d00dd1237649e4b41700d7ea077c1b5ecc600dd07b475d4d14f800d7c51cc162ea0d300dbc8fc503d8757d00d764a0c0ba1308100db2b1f7446624ed00d526a54a52aa5e800d37e65be4487c5700cb2266a3f112d4f0000000000000000000d7c438272b9f40e00d7c72ae12f6174d0000000000000000000d7536ecd6928b8100d7602ffef292e5b0000000000000000000d31af665176a64300d3d1d98fd3061c200db8f2c52b8667d900d7e9de97612722400db97b8c55fd350d00d7ee0a246308df100db8907a276f076900d7c92eb3e9c432500db55b4f5e46b45d00d7686487c2f0ae600d9bf375632b45da00d52bf9c25c8c5b400d30f69437c48a9e00cb06b15d9e072b5⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨427,72505,0xd5e23af686e8639000000000000000000000000000000000000d512faf818f5636000000000000000000000000000000000000cf65c21b5ff6e9100dbb84f2fd548fb400d77b363392092a000db810787ad8140300d745162e174837000db33c7b7f965ca600d5e6581aac1ef0a00d9a81f8b53c500900d52015213da99ed00d7951aaf1efef2700d133639a5a074af00cf5811325b6f39100c58c1175f759889000000000000000000000000000000000000d5e9a9a311d55b2000000000000000000000000000000000000d517e68389f9764000000000000000000000000000000000000cf6e6f24fc3e31000db49b707e14e97f00d7802b65f9e176800db216930c59c5bf00d7499f77a80010b00d9d052f97b660da00d5edcf7f5e728ae00d941a0b71eebfc500d5251cf283ff29600d7344d66b62ee0900d1390fb3cfc5c2e00cdf605384748a0d00c58672ab756ff07⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨627,80044,0xd961402edf904c300d58bc86ae769b3d00d916f9ee08ddb5200d52efd0a8fc0b6b00d78932b92310fe500d3856fd537e617800d5d0a7d053d87d100d1786b41995daef00d361e62525ad87900cbf97918353ba6b00c9926655464242800c123a7a9fc9b574⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨686,86008,0xcfda8f2278b875f00cfe856fa27c1a9400cff163f6961c68900cd3ba2fc41e53fd00cd70dd5941c1d8100cd8f3176ed0ec1b2ec3c8fc043f475de00c78d6f14e6aa76600c914f40daabde4000d7854c17317580e00d33a4bfdce4e03600d71ae11cce7401f00d1b9a92d2fe07d700d5671829eba66a500cff78e82a3ceb4700d3713a329342b7100cda2704b49adf9300cfc4be483e0ae6a00c944d5ab75bac7500c5bb604508aba4a00bd4a243ae6e462200cfdbf9116a8652800cfe9c0e9198f85c00cff2cde587ea45000cd3d0f235a179e300cd72498059f436800cd909d9e05412012ec3dc260cea2450600c790789989cb3b500c91678cffc4e46700d726fd79256a85100d33b0a450060f1500d5af3b1e656938700d1bac202a95923f00d5131fc7592dac700cff8f871959c90f00d31dbd58e00cb7a00cda3dc7261e057900cf66961616e5d8800c9465a6dc74b29d00c55868671cc7dae00bd4dbbe79f76498⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨753,90447,0xcd1a9b29b23e20f00cd22b8c503728e00000000000000000000c972e9111b1231100c9afb8e3a6290e00000000000000000000c1438c53b6f624600c3cf1835b2c6fdf00d5078fea39b178300cfa1143f2a7617600d36bba952eb651300cf157b48d7c2e8300d1b41f3d10ce3fd00cd285dc528add4400cfad103fbf80fe000c9d8430ed8f0a1a00cd0fa5b4deb3fc200c565478cbae26ad00c1fb52d4746a70500b96912a85d9bf280000000000000000000cd1c5e0b15a975a00cd247fd5b8a035a0000000000000000000c9761118938885b00c9b2fe1cdc1bed60000000000000000000c150d2c7d86c62300c3d58f4680bded300d390d988106995700cfa3353a689f33200d3165284eea81a100cf16fad2309b4b800d14f45243acc48100cd2a27afbfd4eff00cf4c9011bc77e9d00c9db9acea02cafc00cbab0b05c85512600c568cc5dfb48f8c00c18b92307db952b00b96d7abc925f04f⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨800,92962,0xc94a37ddae45290000000000000000000000000000000000000c5c44916d7fabc8000000000000000000000000000000000000bdf4b71636236c100d1427d7b8c427c800cbf89f200994a9e00cfb12d7d5b1dabc00cb468470cd253e800cdf8d84f7bfe78a00c951e5005206bc500cbe411c8484a28300c7016847ba580af00c929ad83133879d00c13669c55e6b87400bf0ed219ef156ee00b538a83f1bea2ca000000000000000000000000000000000000c94d74812006cfc000000000000000000000000000000000000c5c9f813db554d6000000000000000000000000000000000000bf04c379a07aed200cfeb6d9d6769c2f00cbfcc5359f41b0d00cf4c1fccce0a5a400cb495c1620682bd00cd84be919b9c11000c9552a67d9a163d00cb77916669ac50400c7045eced373e6500c7d3bd5aa9b366e00c13c24fbcb02fbd00bda8c93243399cb00b53f44e96fbcade⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨869,94588,0xcd1cc82bd28f15400c925642a197917500cb79b4774ecb3db00c773e51b394ce2d00c9ae3c5c8165f1e00c573812d4c1468800c78cd1326e31f5000c30229a647350ad00c3ba7a29eff2c8300bb867306372b20400b97b70a6a9da02d00af88372cdf2925e⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨672,96506,0xc15b2b1cc6852c200c16850827bd15fd00c170f2ce6f7a3da00bd63ff7e31c5dc600bdad02779e127bc00bdd69c5454e17142eb3af0e11c2887a200b7421fb6ff194e200b7bafd80199b71200c9a103b29731ffd00c54135392f22d4400c90bf62ec81f18300c38aed9dab8d70200c723900c08b5b9400c176d4aaae0458a00c3f09fc91db8d3600bdf102599db6d2d00bfc81bc7d6ce1ea00b9027b10b9cb70500b58182979ea57c500abfa6ca61ab33a400c1601011f0c54be00c16d3577a6117f700c175d7c399ba5d400bd6bebf96df844a00bdb4eef2da44e4000bdde88cf9113d972eb3f2d231b6b7c3800b74cd00ba536e4d00b7c5add4bfb907c00cd09855ab644d5e00c544ac3adc4b33b00cb553b7f92d798c00c38f6693f84abfb00c973496f53176a100c17bb99fd84478400c73c35bd0decaeb00bdf8eed4d9e93b100c32269b03dc53d800b907d33b0cda3ba00b7eaec4d1406bc500ad083e3817f51ff⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨845,98269,0xbd5cab5d6d6411400bd69b674ec5ce360000000000000000000b96d035ae5a9efe00b9ba420408db0800000000000000000000b12dc809b4a2ace00b38188522c2cbff00c5b0c616af52a0000c14acc42f445eaa00c5111592695aa8b00bf8f094e578ce6600c323e29f78ed01900bd72d1b819395ae00bff1c4237d97e0e00b9edf34dd3ddbb800bbfdc74f3f758bb00b523502ebbd457500b1af647e455f6d600a92033c71903e740000000000000000000bd6745faa0020fa00bd746e0b9b539380000000000000000000b97e0f848d1d5b800b9cbf0cd841775f000000000000000002eb19bd44510f8f8700b3a0a7dbc9d1aa200c9138e2071a19be00c15286f5697d19d00c75bc178722972c00bf99084bd76aaa000c573b29713fdd0000bd7d9d0c43ecc4000c33cefe298f7b4300bb0004a4afd6a6a00bf4495e77567d7f00b533e1dcde28e9200b512acfc662bc2a00a95689efb105c64⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨997,99030,0xb96733dbaec2ec8000000000000000000000000000000000000b5a0500ba09818c000000000000000000000000000000000000adcb6aebd463c9800c1b402f0c67f2ab00bd4c2c7ad7409e600c1116832ef0e7c200bb8e86a7e27b5c700bf23818d219d52000b971e08f49d7fcb00bbf5a3ec08f483600b5ea57016e3dd6500b90cb12daf19dfe00b105726d0a74f1c00adccf835b50991200a50338796703725000000000000000000000000000000000000b9792a53b7e60df000000000000000000000000000000000000b5be778efc2ee4b000000000000000000000000000000000000af353c5fca3943100c5159ddf4e62f8300bd590626e3d460500c35c2ab0dc6c72200bb9f400b3743e4300c17336f9b8ce56600b9840d4e929ac6900bf3f675f49b3afa00b704e8a5a1bac5900bb5629a02cfaf2f00b124e9d67371a7500b125820a324517600a54a70b2a643d38⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1283,99286,0xc1153276bf6a85800b95e81cc4aec99900bf5aac6bac05f0b00b7a57cd225149c000bd6fd102c683a9a00b5883f667f489de00bb37ba07a94179700b1f867cbd37c9fa00b73d2150ff4bafc00abcc8d56333ccb900ad05ab25a9b487100a1065e7a14569ee⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨748,125780,0xb394b5654a4007900b3a682c4234701300b3b233eab07bbbf00af4706eb1acface00af89daed43a6bdd00afafeed62cb250d2ea556dbbed48d55600a7ff838eaf7266500a9615637fe64bb800bf2ff33f6b7d58c00b94b72fd24636db00bd2bcbf077263b800b7371699ea05b3900b9ee81e57a0ba3a00b3ba2b2155449c200b742c7170cb44b400afc81882b92c29e00b1e6da94abcbfb900a99d0e74b81938800a757ede513b22a0009d33c84ce6571da⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨270,122121,0xaf816caf7b2951400af9193236daa7280000000000000000000ab4e7737649f32800ab9543545c42e800000000000000000000a1c1c5eb49a702900a528926eb81cbce00bb089f16f5f60d000b51f46f6ba00cd700b90cca446f7f7f400b3163bde25ccf2c00b5cc8ebe3688bf800af9ce03cc7ac0ec00b33f234ef862ce200abc4a339de9914300af1272fb4c0e54300a5c6e1ac9f4b48800a365ac78488637000994ba4687a198b1⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨306,119854,0xab8520d20776193000000000000000000000000000000000000a77a5aeb86c63c80000000000000000000000000000000000009f48a44c8f83ebb00b5e6397c76b813500b108676397047e200b3f82611f9c458300af061c585323b6b00b1bc3a17902367b00ab919db77860bf800af3e8f175cea30700a7be3309286e3b300ab1f1995226434a00a18943fe8955547009f748adb7243aef00951e24c2295fb44⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨344,118681,0xb1d463b963a6cfb00abfbe1426a0292600afea26d6951238300a9fc357638e107b00adb3045a34b8c6a00a786a768a5c2f5600ab34f8d35e976da00a3988c038df946800a7059785a96e894009bdd8598f3d70f4009b452abfbe03861008f557c04034eed9⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨289,119244,0xa35199ecadbfd6f00a35f6ccae0321d400a36881050d87fbf009f110c47855ed32009f4ad1acac10edb009f6bbc7856ac36b2e93e6ab27be2a752009781fb12cc84c6f00990ae688298c01b00adcc5421d44b25200a7ee102e7af7c6e00abdd778402f606800a5e84e27b2e261f00a99ef0b5bbc88e400a36eb0800d1541e00a718ade55aab9c1009f809fcff78e69400a198f334e8779910099382256a1447670095edf421ef0994e008bc157fc5ca4237⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨231,120184,0x9f455e48e267557009f5272ea935c0ee00000000000000000009b0f9807e9f2f28009b4c059b9a6198700000000000000000009156ff3bd452e9f0093c4ee92470788d00a9bc6b1af9d667d00a3d81d16a2ab5a000a7c9d7035836e2500a1cfc6ec639a1c700a58d009927aa980009f5b979553c96db00a311c8c9bb061eb009b747c0e9411c88009dc14e0dde8f88e00955a3cca22e5f1a00931be4f80d8928c0087f7db92120e5a9⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨262,120408,0x9b45cf8f8e6534a000000000000000000000000000000000000972eee1c62c3f380000000000000000000000000000000000008dff340a9b7374600a5ac89483b86baf009fc462c3d5b769100a3b9721dfc596ae009dbd12fcdeedc7c00a180d43d24967d9009b502212b00ea28009f0dbb56d310aae00976821974db87fe0099d1e2c25dc1d1600912ebb9260f3997008f2c704fc615fd30083bcc669b9b99d8⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨290,120508,0xa1a1b07a7a5505d009bb60d63f9c8e2c009fadda912c9e4af0099ae8e27d1014f7009d75c976c637e030097433f3bc956c63009b026a6b0932fd700934605a4c2a8d6f0095a8190f44334ac008b778094c2524f0008b0ab231ee4af8a007f12ec6a46bba53⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨216,121540,0x9314d96769b754e00932049a4d6803fa009327ccd400c5143008db682bcae8e275008f095b5d146cfc3008f239ffab840ad02e8391b66c063da7f0087345313c0b14350087a8905c31ce071009d987ac2de8eb360097a7eb843290772009b9f63ab7074b5a00959a6b2e2c0de740099611da986b37c400932ceb14a7529180095d268ed01880c1008f344b2dee1f4bf00914daaa54f94d770087efb410a2264570085a2fd1307872e6007b78c7ec5d17bb4⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨166,122441,0x8f0a6af7f1fade8008f152f00629f1fe000000000000000000089b71027a2ca97f008b0bdcd03ebf280000000000000000002e81206a77ee7d1c500836eb7133ee637d0099867e7950df027009391e2cb5a0405700978ad954cd408660091835cfbcc923a400954fdc9f81be28c008f1cb5b5677fcb50091c6deb50de45d7008b2c38a26ae90c1008d7086fe77a7f67008515fe5e911a4830081e9d9756c826110077ab4b1e1cc4296⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨203,122410,0x8b0b5862d3e7f9000000000000000000000000000000000000085ecee091d36ef00000000000000000000000000000000000007db087043281538009575aaddd3af334008f7f16e0f745fb500937abbf4f2e5f50008d72d9cac7f8daa009144fb5b17274fd008b13d1bb0ee6548008dc14650f2120b80087245516b37f5c2008980c15d7960083007fee7f74231f6b0007f0469577918b5f00737d61fecabb99a⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,122233,0x916ab0694aa18a0008b72455e074b46b008f7024a27c29d8f0089670b6548fec8e008d3c0e52025601d00870a67031339d650089b08e181cace8c00830b3d5312fa0b7008561e2e2eb78486007b3e59b00302bdd0079c3d92b7bec4d4006de3e83b8d4b78d⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,122805,0x81c7e563485025e0081d9f22cd7fcce90081e5fddb3971415007d6b65b84831c8c007db44b446280d72007ddd8106839e54a0071fac6f8fc474b50075ed891e451a4ba007752aa2da58790b008d5c55daa08032a00876257968a4d729008b5e3b2d0ec66df00855330b51089a02008926f245404426a0081edf7f7732ad980085829924674f005007df767091ebada10081145cea10c5eaa00778cf331b3fa48b007374fe3e15be026006393e41561130e9⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,123344,0x7da83519e9bf656007db96459806384800000000000000000007955afc428f75600079a313363e8e0f400000000000000000006d7c7d0637eade60071eb3351d6fa74f0089412c46dbff0f7008345a5e38338577008741c4d21f937a0008136f054c8af9a100850f4ff90f5b6b0007dc540ec28b03ee00816b36c7b79a02c0079d60afb9d5693d007d1e3b5714e006500738d16d3da3246e0069713d6299af84d0059dd6f9cd6a16b4⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,123253,0x79969c2d0b7ef9c0000000000000000000000000000000000007561c635a548c7500000000000000000000000000000000000069766dc7740018a00852746ce06338ad007f2b7a5d03090590083285cb691416c1007d1ec2bd450b087007ff62d3ebfb1ac40079a3cd1f13373bb007d533091f5397430075aa984dea7997f007910d0c639e7937006f1d92fc893b40e005f09a990714f1ed00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,123344,0x810fccf940b0844007b139475e7ae7dc007f102ca071064e7007906e8eb2034e97007bc92ec9a16a06900757a363f8de1ffd00792b2d6a06cc903007158ff093d8c2d30073ace2054955a380065b3278a2e7e7080000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,124892,0x7116752f0991450007127f1d0675e3c8007131d87f277e9bc006b4290fdc9a50a8006bb81c7deae9dce006bf1fb1a0d3b42b005d0cd8f6100dc30006148c296ba304860061c21057206e188007beb187788affb50075ef37251c1f6bd0079e29092aca0a2a0073ccb5d7f9f600c00778445903f96df40071389793f8ae08b0073cdeae54a490c2006d0b452119dd5e4006dcee4cf4326963006304e38f3f754180000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,127313,0x6bc218c2f7ca0ae006bdde831d1c513a000000000000000000065cabd7cc85362f00674f47939ea29630000000000000000000579503c1dd21327005d5301d50bde5ac0077a4b8054e74c690071a4ab546b858aa00759496511dab84b006f7dc4e142c82e900733c2d5609a606e006bf04d36334216e006f6ecc21f5c4bd600679072bfdbf535d006987fdbeeedf113005f0d053eb1c7dd80000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,129416,0x676b1e44fca4eb80000000000000000000000000000000000006185fd9df9a309300000000000000000000000000000000000053a1a37388e7e1f0073588552ec18d0b006d55f94b25d280400714578b04f7ff45006b303049cf71a31006df0f751917a74300677e2c5108cd0fa006b19ca68af0597700631bd4806bf3d4800653f48e14b83991005995467853bca450000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,131360,0x6f0f8a4d3da168800690bbb5b9ad0498006bf8474b6fbcec90065d2b139cae0fa1006976cc46690aaf2006318fba1a843e690065969cc622e2f9f005d5835544f588ac005fc51b1f9a2c3a0004ff346f7b0234470000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling24 : ℕ := 102102802258111608270118500350418008718759511454730143781655
theorem bound24 : Shared factors (atLoad row 24) ceiling24 :=
  h0.shared (n := 24) (by decide) ceiling24 (by decide +kernel)

#print axioms bound24
end Fast.ShareR32K0N24
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
