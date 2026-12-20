import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N70

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,70,30⟩
def factors := Factors.ofNum 4257 5089 4409

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d33fa7f03529ad800d33fa7f03529ad80000000000000000000d53fa7f03529ad800d53fa7f03529ad80000000000000000000d73fa7f03529ad800d73fa7f03529ad800cf8f91ec427418d00cf3fa7f03529ad800d18f91ec427418d00d13fa7f03529ad800d38f91ec427418d00d33fa7f03529ad800d58f91ec427418d00d53fa7f03529ad800d78f91ec427418d00d73fa7f03529ad800d98f91ec427418d00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨43,65538,0xd5d6aa19b79465f000000000000000000000000000000000000d732de47840084b000000000000000000000000000000000000d76751cb63abdd700d911a643cc1d6af00d509eb4056731aa00d96d4576b71522300d563192d063f63d00d9e71d5395dba7700d5d72bcf94ca89200db440ec9405d70600d734811f199e58d00dba7b5b4ef7ec9a00d77371cc8fc56d900dbc8382db08d54e00d31b2396ab45588000000000000000000000000000000000000d71f6811f154dac000000000000000000000000000000000000d77686e26141dbe000000000000000000000000000000000000d7b5510a1caf7e900d572eea512d797000d544f4112b3e54c00d5ef14fcc29560200d5b1d490db6de4800d749f9017590a2100d71fb8a5f36864500d7b673f56a953a600d7788f445a9543300d91cc4da5be5c4b00d7c4618d918a01400d91f6162361969500d32e78ca0fe1983⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨130,65538,0xd79ed467ccc1e6f00d7562629a0bb63d00d7c3ffd9ee06a5300d771f47b85730fc00d7da1cbef023a8000d7793afb4c5b3ea00d7cf0fb48a3ad5000d757cb65240c35700d770f96156fda9500d587c2e6178b31400d3ab6004a90275b00cfdaa2a38a6c5d6⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨418,68774,0xd5fd42e469192cf00d701f7c3406238500d70428da786a8fa00d53c09c322be7bf00d5545870fc8175300d5623209fcada4900cfb2d49b8a9854e00d1b8db07479417200d3191064a6865a800db8c413f2f67fca00d75b32e11048d7d00db6fec8511b9f9700d73db102d731e3000db3e95fb17509ce00d705a71ee87e6ef00d9ec6ba25fef41700d56afbf2b9be15a00d92542451a6b29d00d33e2c8636bece500d3c7cce13e239ea00c9e3ec9eafcc09600d5f9909b1d0a74800d7001e9e9a5adc100d7024fb5d26333700d539343d62f0eda00d55182eb3cb3e6e00d55f5c843ce016400cfa544c757b2e2800d1b2131d2e215df00d315ac6f99ccfdf00d912636df9e924600d758e526e1ef90400d7fefee142b0fe200d73b8e10b14fae400d7bb9f3f77bbe8a00d703cdfa427712c00d7580cfa7bd81ba00d568266cf9f087500d599e8681a0e4a300d33ac8912a0571b00d12660e9dbf2c5800c9c4aa9d6a60e6e⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨642,75783,0xd504c44bbb81d5c00d50858f4cc87d170000000000000000000d31a1f2dfc60e9f00d32ee5cdc6949da0000000000000000000cd42163d935ecf700cf2b84ab30883a500db09cc6bfefd8d200d5c22096133287000d9bda14727f8a2f00d571fa71287c6eb00d95708a9788bbc600d50ad09fe75808900d7cfee3ee74740900d33c86d6929733600d5cda2491b5fb6000cf997c3d77952ec00cf43eb8af54854500c726b4e9e02d9fe0000000000000000000d5006d2c576b2b200d503fc5ce8a0e410000000000000000000d313e1776aa85aa00d3288b02064d9a40000000000000000000cd277a5b98dac4d00cf1d2b61bb8432a00d77289e8ab41c3c00d5bbce0512dc4c300d737c2a366f32ff00d56c87912fe786c00d5e14af4cd95e5600d506704ddcd7fc900d546cbd5e661dd600d336199660480a000d345ee7366bda1d00cf8a7f55dfc6e4c00cbb91a5e96d7ecd00c5d4162dc49a620⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨497,80902,0xd1bf8487992c79c000000000000000000000000000000000000cfb8341e10f353e000000000000000000000000000000000000cb12fdb4938705e00d91242daf642a5200d3c576092f5dee600d7ad3c0fcbf421800d35a6c3e4b3fc7c00d72fcacae89590500d1c50c673374aa500d571dbeef30049e00cfd578d90a7b73500d33b4a9482037a800cbcd96490fa784100cb91d669d28843000c332496d10f4867000000000000000000000000000000000000d1b1bc6253fbdd4000000000000000000000000000000000000cfa588d1b96197b000000000000000000000000000000000000c9e117624d0064700d5800b419208b9100d3ba938275d95c400d52dd5a1a8bd0ac00d3515fca7d4fde300d3aca3a618acd2400d1b7309429c992800d3064dd7b44e2f100cfc26763843499a00cfc1527f185913100cba77494ede146e00c914665cf6c668400c1df2e21f9cd646⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨405,85098,0xd34d248ff40b83500d171f4bddaa534d00d1f0b8387985d8400d1097aa1d64f6c800d14977fe89a961900cf3cbcdf708d14300cf70a9e4ffa568700cd1c5f80640aa7700cd1299d4d6f087a00c7848e8d7e0df4700c5476992242a9fd00bdad35e8e75886a⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨277,88847,0xcb81c1fb84b517e00cb8cf741a9d3e9100cb9453b6ae2ea7800c904b891721f23d00c92ceedebd1f2b000c943d86c410eb188ac14dd5ced8ecae000c3782670788ba3b00c3f06e40d7d923e00d355333d5b042ed00cf0fd07990bb5e500d1e09192a85234700cd71ecf236739e200d127d2302a2d2a600cb995794e36728100cf2a047ecb6fd5a00c952627e0a1bb9700cb76d8191ab8d0e00c51d058cc304ce400c376051c3fe69ff00bb468f05877b62c00cb82b63912d616200cb8deb7f37f4e7500cb9547f43c4fa5b00c905a118f66d0de00c92dd766416d15200c944c0f3c55c9b88ac153a35b71b2b6400c37a15773c6931e00c3f25d479bb6b2200d1b209788728c4800cf106369f3cc70100d13379284e7152100cd72b755a4bc62300cf7c6af078bd48e00cb9a4bd2718826400cd82f154cef108200c9534b058e69a3700c9f0cadd83810fd00c51dfd1024f395600c1eb5d94435773200bb49b058ca19139⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨384,91543,0xc7e6bceba96f01b00c7f3ef31eb3d09e0000000000000000000c5562753073fe3f00c585e15764b367d0000000000000000000bf258f6a606372800c10c73ef772a38200cfc83dff60aa59600cb6718c7ba8a9f100cf3808d7f45c6e100c9da384c8d3763a00cd757a645d3fd6e00c7fd1cd7f14679e00cb752f0349dd36a00c5a5a3ba7a5538b00c7f94647d87b58c00c173c2f5e4d06f700c1104cabde44c8400b7c8c0546cb52200000000000000000000c7e8b9d2797324500c7f5f1bea15ba3e0000000000000000000c5576d62e291e6e00c5873a0b99825550000000000000000000bf21497decfeea100c10ca84a08685ee00cf22cd8f319a14f00cb689a57994dcf400cd90274cff2df0400c9dc2b9db2a8c1600cbe0fafea7f315b00c7ff233dbc2e63800c9e426f0e425a5e00c5a708430bc9da800c74b77a54f95ae300c17425f906de84b00bf68853ab5deab700b79f6c69fd19961⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨473,92637,0xc537b2a75207552000000000000000000000000000000000000c1d8fa9b7da7d4a000000000000000000000000000000000000bd014230ccab44f00cd2250b3779705900c7c6cae28d4a82c00cb892fbe13d10b700c7299ffef0e8b4e00c9d3c4053cf0f5400c53e2738111dea600c7d4a72b1406d9400c30653498f1d30300c541ac10adbc13200bda6355de4b39c500bd5eb2fd46d7b7500b509b5442b4b0d6000000000000000000000000000000000000c53ffdad47b39de000000000000000000000000000000000000c1e755ee36c8dc1000000000000000000000000000000000000bd0c408c7fe8ac100cf45818bb8ae0bf00c7d2447b62b0b6300cdb8d8cf9627fab00c731137b9ac963300cd063bafffbe05300c546775f79c3b3b00cb06bb07426626e00c30d8fef50e6ada00c768a9f4134b47600bdb370cfc30fd7b00bf89359f8a560d300b50149a62fb9a9e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨946,93016,0xcb97da0d82fe0da00c52a044255e4ff700cb12f3bedcd38e000c384bf09da05e8600c944e3a46999f0700c19d8597f38e48c00c740768c246c3ae00bf4c018555d8d1d00c3a4bcc328f011100b9e173523a0404800bbc5880c2287ad500b14a64da3ed7105⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨600,98372,0xbf0f1c8139754fc00bf17532d7e14cac00bf1cb827341c03f00bb5c8f070c0331e00bb8f4507ef0839400bbac29ffdc3e33200b502d11372e13c100b7042da5823efd500b751a02542265e300c753a559ff825fc00c1d4ea0a932b8c000c5b098b7ade413400c1203d8c8856af100c3e1b684e0ae37700bf206500a0c091400c1bdea5dd44552800bbbe7fd9b3ab7cd00bf1160851c2b41b00b7810620c15620500b73b2a6e27ebd3100adf7bbc848bde4e⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨333,99471,0xbb5dc937b34bf3400bb67305679890c20000000000000000000b7ddad2bdf31c5400b90db96b35666010000000000000000000b1a7f73e7e150f700b376bc7ae459a4500c3b99106b7a8a3300bf2b0aff074de4400c316a48e114b7d900bd6cefd03a3245600c135b0296532eb200bb6dbb81c44c8c800bf23ee2953da74200b92240b291b5e0e00bb818de54d6ee7000b3ff2a0488b20ce00b3b1db9008cacc600ab3b37cda5f28e0⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨387,99638,0xb7d09ef5d5ee5ab000000000000000000000000000000000000b55473d5a0c6d68000000000000000000000000000000000000af70684855e5e3e00c11e43c5eb890df00bb805b73630e47700bf695226b80f21800b9d5cd0551302f900bd935188984235500b7d9ddf21657d3200bb7f201abb48e4200b576c70f183659b00b7fb68d7f1caf5e00b127ffd9f53439000b113d64e7213f7a00a76eafce77352e5⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨462,99926,0xbd787aaccfc686e00b7f43101eea6a1e00bbd9605019fc05700b73057097c84e9800bb06445692fc99700b52fa33d873146100b7e87f44b50799b00b1cbb74debba6bc00b5324c39ed862a300ad35b8669779f5a00ad455b26bf32ee000a3802e254ee084e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨333,101091,0xb163c5fe18bf45e00b16e849840a4afd00b175931c8fc3fc300adbab056f4dc98800adfbb20e4de844900af105e23ad66def8aa732df5bbc961bf00a93982dbc74692600a9996324f84307000b9f043424d7265600b54479fb154dd1b00b9338ec87a2b8e800b384561fadbad7c00b74d69ed116efc400b17a61e11f897e600b52c0f6a8c365c800af1c1eadbd238bf00b162dbfaae2a22c00a9d410739fe48ed00a9838cdecb7e31400a11fc6b7820c2ef⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨302,102034,0xadc871fdd6713eb00add4c57cc1060e80000000000000000000ab2d9236688474900ab54ffa4d537a3c0000000000000000000a503c0f4449fc1e00a5c7fdef5d067d500b73ea2f282b748e00b19bc3292845c8d00b587f88a2d2d31800afe9a5ac02e516100b3a82d1761fe06b00addd595eec1f69e00b184777ac867f8600ab6f3585676eebd00adefe2e9d32639a00a737a218e18795600a70ff130df05151009d7e32d0abc23de⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨361,102176,0xab2db86d9cd65c6000000000000000000000000000000000000a7ad6ac6dfe69d5000000000000000000000000000000000000a1c967cdb6d3c3a00b39a8d11f3bc81e00af07307ebcf65d700b1f93452d1dc2a900ad3986e5eeecbdd00b1129fc5dd1d53800ab33c3a7ee7b64100adfb90e97c2a21b00a7d910df61bb81400ab4697bb65f90ff00a36be424f4a43d300a36199871402caa0099c4574e7a2504a⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨430,102403,0xb10c7fe468d173600ab54f58f5cb038b00af496ee6f310c3600a994cbcfc66065e00ad641204272162300a789d6e0e34208600ab437dd9f9fbaee00a522efa5b38eb2000a78c9d7322e156a009f8435d0fab0b02009fa7ce6edf2eb120095e805a618f17b7⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨302,103456,0xa3cf715f7dbd0cb00a3dd6118e3e221d00a3e68846c52c5b100a11bd56806a502300a144f94a94602fc00a15c6a373832c0f8a998f3daf867026a009b8fd00e0dd42c2009d03fe332f349e300ad61046576c8e0800a7b9d404e21d2c000ababafa6bedaefa00a702708dfecd07b00a9c5676dbc7aa3c00a3ecc4ab33809fa00a78fb8921c7c9f600a16b4a2fe77cbbc00a3d205121cce69d009d28c437af8d740009d045da8d13530d00937616dd8d893b0⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨278,104233,0xa12bb4a5505a70000a133b8f4a64a21d00000000000000000009d8751c25ba2ddb009db9849e25eb565000000000000000000097567052788eda2009927583c129ae5800a9c5cb5c635643200a5190c2f5c5570100a9115ee07fe790e00a3476b2fadd7b0100a7221130d6d64af00a1394d0e3ebdb3400a5050931ebdae44009ddae14a591de6200a1492d76fb3e3ba009990d2b88c203cb009971b6f7f0c09ab008ff858fd9313bef⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨335,104211,0x9d9020c63fe9b860000000000000000000000000000000000009b19bc3a9c43dc600000000000000000000000000000000000095307f4aee7164a00a725c18fe90dd0900a169738f3da0fbe00a562a1a3eff64a3009fa69611bcaeb5000a37ac421e7a8262009d9808d3cd0a4a500a158a2bf38c1352009b35b58b0f01520009db7024bb4e52b30095dcd24014211b90095e7d6cb88203ba008d2f67d6a533075⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104313,0xa382ecf8587ddd7009dd810f1a7ad6cc00a1d2550b1047077009d136400bee3931009fefe7d31912a50009b07ffd3260ff36009dbc6c6c8b6e59e0097824fb962d3404009b0e86fcde5a137009304451a9e684b3009327fee6a0ec51e008934d66849f6bf0⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104953,0x973d5be6fccd35a0097464d7483664aa00974c45633906daf00938a17fa5479eb80093bec831516e4340093dc915bf51b0e1008d134b60f0337f2008f1f9ab28b6deb6008f6abc42bb9ba79009ff9732815777ee009b3395a91a7506d009f2e07e7fe62aae0099631e5848b0f63009d3cccac1533043009750393b793b786009b154b96e7156a30093ef4967d95aee7009744d9884a4062f008f9a630f4c6de8a008f598768e766e5f0085d809dd380a9e9⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105160,0x938c1eb70a424d3009396ae1dd961522000000000000000000091001b86530edec0091211641ece438600000000000000000008964881c6a7a0af008b6cb0568d94143009d3758b43e3fa7d009779fe1758d4b00009b7347a3028e78d0095b3f919addb86100998672f16599e6500939de976dd3b14600975c45aaab005bc009136a7f1164d2d60093b131584d923f6008bf816872c1b224008b4782febe0f6ba007f119f6d451168a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104997,0x8fe0c0e529e8ab10000000000000000000000000000000000008d41899412f64050000000000000000000000000000000000008592bc5c8386be20099714c97ffb16750093c01afc864827d0097b91958b6b4e4f009302fa792531e7c0095d079e721a0cc5008feadd87f3fddc700939cf5e6ff22ea1008d65ddbd22d3b5a008fee2de6e6734db0087c24edc2d094b100839518765a5613d0077a17ce51c599ba⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105487,0x95b2cb4a541f20800910741ce56661320095016bcca252db9008f2cd078d5e30820093099311dbf15e3008d143887e99cdaf008fc0fd3699dd58600896a92b639b04af008bd04b10108341c0081db750dbafa916007b9379a34536d2d00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107613,0x87fcb9469bc3ae500890b22122c0eedc0089125d3c0eb22920083b769dcd01d703008519793b6330c25008537e1ec914c82d007925bf562d51675007d67357e0e2bc36007debbf5b085d29d0091eb71fc995476e008d27171cdd5a22900911b234536c9861008b45fdc9ec57994008f1570db889e6ff0089174a94767604b008ba9cd5502b13d400854b17eae3c6df700875a4e5990c0e60007f1d0d3c8fb49170000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110450,0x83f021b4a9d7b130085038d5d9e39f3e00000000000000000007fa422114c1822900810deaddc8c4136000000000000000000073ba86a82d823c900797267b17cb18ee008f00e7341249a18008931240e3e15d1a008d1fad0ea613b0a0087468779decdd8d008b1013ffd2602d300850b2d1c478ffef008797252fbba81fc008132d06947e552f0083666c3de31c6e0007b25efb8c6a16b00000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,112411,0x7fe508605bc3d330000000000000000000000000000000000007bc0f8b2f0da8910000000000000000000000000000000000006fc851a953d8a3c0089fb494ca6b31b300852b01c5a2e911c0089171219af26df800833a1fd31b25d30008703250808993c5007ff6fbf0280faf500837fd074b382fa9007d16efe9d61052d007f5b0d859b8a7f00075bacf8c668d3910000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,113727,0x85e3d3b4a57985d00811bc010a29766e008506b86ffe3cfae007f25ba5e7ff51fc0081de71de68030dc007bc8f344dccba29007f551ed196eb92a0077c2e35b2b6c6a4007b15be02a6ad96f006d10c26a8c66a330000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1511288019241591846669513226867837199662546953247993950186220769

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N70
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
