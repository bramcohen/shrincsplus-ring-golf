import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N40

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,40,26⟩
def factors := Factors.ofNum 5109 9152 5740

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d51f6ed0d9a1c7600d51f6ed0d9a1c760000000000000000000d71f6ed0d9a1c7600d71f6ed0d9a1c760000000000000000000d91f6ed0d9a1c7600d91f6ed0d9a1c7600d1674a85100a39400d11f6ed0d9a1c7600d3674a85100a39400d31f6ed0d9a1c7600d5674a85100a39400d51f6ed0d9a1c7600d7674a85100a39400d71f6ed0d9a1c7600d9674a85100a39400d91f6ed0d9a1c7600db674a85100a39400d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨396,65538,0xd5c582356fc6653000000000000000000000000000000000000d726dbf313833c8000000000000000000000000000000000000d754ecea1f4254100d907d8cf42da4b100d50073a2c26bff400d9602a25e00f58b00d5566d7b363ea3300d9d561a46aa584800d5c603eb4cfc88600db37ab2ecab167f00d7287ecaa92110a00db94d3649b2759400d7610ceb4b5be4300dba55411be32fc700d123e7674e98429000000000000000000000000000000000000d7f5b5ec32b8a9f000000000000000000000000000000000000d9460739c26f0af000000000000000000000000000000000000d9783ef1328700700d7419757a50e9c200d71bdfcc1780c6b00d7ad3371b00103500d77af2ce2d68c6900d91de74750ef23700d7f646d55fdb25300d97b27bda5fc12a00d947db269b955df00d9e91c3fb8cab2d00d985cab281cb8f700d9da4c56baf5b8d00d313705e74cd032⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨618,65538,0xd95dbdd462b46ff00d9211c1071b384900d97b546dcae6f2b00d936e5f076cc30500d98a60876abdad400d9397dcb5877b0800d979e981771296c00d916363fcc53ec400d91c379e6c60e8900d716e5373d4214e00d368954d406dace00cf344e1d57d42e8⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨450,69568,0xd781b1e4fa07e7400d7873dd3bfdc1b500d78ae265f93b52100d5ba2a7c9d400cb00d5e181c1634536d00d5f7ec3a15d777d00cf6b8550f0b8fa300d1f3e5313cf717600d350481c217a85b00dd3cd0b029c90e700d91498fe62c96fc00dd21ca9cb4330ce00d7f197ad6957e1d00dbe9cdb5de85f7900d78d5dc0ba097df00db6a87f79c61bab00d70312d3db03d2500d987ee870737bc400d3851e6b93bd15f00d33958cc9c4f60400c95eff14da9997e00d78248d8d9c4a1e00d787d4c79f98d5f00d78b7959d8f80cb00d5bb0979b518adc00d5e260be7b1dd7e00d5f8cb372db018e00cf6f48889b30c0d00d1f5c6cd1232fab00d35138ea0c1877600db8ad70b25e0c6800d914f8e3070317500db6a5601fb751c200d7f248ce4b1c4cb00db332ea9f54d10a00d78df4b499c638900d9c8d9fc802106a00d703825266f022d00d7ef9a2c6ffb11100d3860f397e5b07900d170b20b134394900c96515ad2e9c8bb⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨587,77226,0xd5624d9e9b0fe5100d567d21df50d5bf0000000000000000000d35edea96d0bbf300d37db73c8a8f7380000000000000000000cd05f8135b998a300cf3476afa15041f00db86a8dcd724a7900d7489572817268700db3ffa173e9502d00d7072291d75688100d9dc2406d2116b700d56ba05507c83a600d931d6dd618362400d39202ab205f13200d7161fcbde1fe2d00cfc4fd5af0e335200cde121aab86cb9100c5957852c5d59aa0000000000000000000d5636639d7d74c000d568ec78035516c0000000000000000000d36016588be29b200d37ef7dbee6da380000000000000000000cd0802904aa795300cf35c61a164909e00d9ea5b8b2476bc200d74984d4265fdfd00d9934fda83327fa00d707e70c36bb6e900d92d0ec4644a59100d56cbbdf802365400d784b213026a5bf00d39348f6920726900d5630237ae0195800cfc67a2a34afd3a00cd2b733b96cab7000c56ecb9ae60b08d⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨545,82602,0xd3130e1faa91c45000000000000000000000000000000000000cff262455287b96000000000000000000000000000000000000c9ab6c813c18c3200d96e527fd043c0500d52c64c1aa4f7dd00d9176b54e3627c900d3be1fa1fbc6bf800d77da28776c616900d316f12c0c2ca8300d5b98d7f9b9d28600d10d309720f324000d3580fcd646134b00cbb6a6320ba4f8b00cb16ef591ba960600c17801c3c5f8479000000000000000000000000000000000000d314358796d10f9000000000000000000000000000000000000cff4330b1a7a4b4000000000000000000000000000000000000c9a7ffe0256d94700d7cdf717c305b3700d52dad5545dc7b400d762117ffdcf8ee00d3c0065ae17a09a00d5e55a43f56680400d3181b22986139100d51a784dde062f500d10e241d117e2cd00d1bb2c15779604400cbb574d065d79f100c969824fa48734800c15858fc49120b6⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨612,86802,0xd56c78e30c0af4500d1d1ba80d4979b800d508cc614f80c1d00d145e1ba1aa6c0600d35263ee95a20d500cf756f567e8699000d165eecc637870e00cd38963e1858f3d00cddc8b0fa7ac56e00c74b46034f9d42d00c563f26b5a00a4600bd1082c5b4ee511⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨493,90660,0xcb9bf8f27e4fbf700cba92fd4b8c991500cbb1dd9cb95c79500c7f1e3c990f934d00c92525893c5c9fd00c93e5508e47827f4ebfcce9a42426e8c00c3274755d75c25400c38dd3a31bdbdad00d38df0fcd7d167a00cf3a86603e0e42600d311a2cb911c8e500cda09278a398eda00d14503e4f17828b00cbb7c74c014a50b00cf35252500485c900c94e5062dd39d0c00cb54a9958e0ea3a00c3cc9643ac60e6f00c1d97c82d1fd7d700b95eae79d661e3c00cb9f8a5674e1b2b00cbacc138af5b84800cbb56f00afee6c900c7f84fb2e3eab3c00c9285b7de5d55f400c9418afd8df0e764ebfeec0988bf7ed900c32ced4e237d16100c393799b67fccba00d36d9a8dab50f9c00cf3cc2bac98c1e100d1fa07b4f1687ef00cda39be740b374a00d12e307b4f80f6800cbbb58aff7dc43e00cf22af3699b4fbc00c951865786b290400cb4984dee1238d500c3d23c3bf881d7a00c1c3d3f252345d100b96c7f9de612324⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨553,93657,0xc7d534fd20ae0bf00c7e3c663dfcd06a0000000000000000000c522b6f28160ee500c55428965885e8b0000000000000000000bd62385fc94857800bf7dced7436de0e00cfe7346e678dbf000cb7bf8fef2138e300cf44301d69e0d4800c9e6310e0a17d2700cd742416eed577800c7edebdc55e98e300cb5cb849016791e00c575275fbcd57d100c7a2e08d5a501bc00c114962c21cfb8600bf2572deee8197600b5a5903562c0e9f0000000000000000000c7dd9a6049f76d500c7ec40e64a343ed0000000000000000000c529d27b884c2b100c55b8604e5eeca10000000000000000000bd7f99df2a2bb9900bf8c4a86965fdfd00cfc0a55c72c7ee200cb81a8ce487e5b000cf2c8017314aa0000c9edc6929eaabe700cd5aa3a3e1f47c600c7f674c2ad6b04100cb47b675a40a6c400c57cae9f15fce5c00c79001419008c9600c11c5c4dd0beea700bf186ac72489c9300b5b6f67f190adc7⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨615,95071,0xc50efeeb8dc34c2000000000000000000000000000000000000c16d9a79bf39859000000000000000000000000000000000000bb1fa6c098682ec00cd197ed50e58ce600c7b457dad4a0e1800cb71a4b8f1dbe4800c713a34826dd56100c9a41d1efc694c000c51595dfa7d7d3200c789fcd329e610e00c19fe4268a002be00c3e3d2c82835c3400bd13ff3cdb88d8f00bb4e7a1157702a800b1af15744785e42000000000000000000000000000000000000c51c93ded344a7e000000000000000000000000000000000000c185ae5e0e61831000000000000000000000000000000000000bb51eb4188fd81300cfc73b1c8d339d800c7c6de55751cb8400cf2ae4318b90cdd00c71fcd01526569400cd53b38c0e1924700c5233ff36d57e1c00cb3e936ebee107b00c1b883eb2388d1500c787376fd88378e00bd2e66058753e6500bf0e74b405b3b2700b1fbe87ff4a4ed6⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1411,95662,0xcd01528243d5c3600c50843cd2ff73c300cb4fb96fb7d89cc00c34d0f1f6174a9700c97a1bf3b9a367800c14eceea484ea4e00c75be240beae55d00bde95e08e0617c700c393f5c150516cc00b91debe844850b100bb1117d96e62fff00af0a1612a9d10ee⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨809,112755,0xbf2dbd48bea5e2a00bf393c1ef9f23de00bf40c8e45e8530200bb2e40a1f4f17e700bb641524ee3bb5100bb82c1177e8d3fd4eb3244d507a34e7a00b544a28a1c9f55000b5b308942cce27300c92a5bf7469084900c37208fd3310c9600c74a18d9a5d71ef00c188559f3d7e5f400c538053d9abbf0000bf45edad11997c700c1decaba5f8997a00bb9637a7f6c802600bdc4c71e54e9a9800b5f6992e9cc648d00b5372935d1356b800ab5c20487d58c56⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨290,110631,0xbb44f13091ffa2f00bb504e23f86d6940000000000000000000b75e30b71b5d0f100b79a54ac8366a900000000000000000000af91a2c1a22aab000b1997cb2dcde95b00c52ecbb8fe85cf200bf73690d912272500c3556aa0230bf7200bd91fcd7da4937500c14b4bcd8fcbee300bb583d462203f1300bf0a028b86e4acc00b7c2776eee795a600bb192b0cab15d3e00b3299f36827ae4400b15b0c1217bff3c00a777410ad6a3961⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨317,109238,0xb76f73dbf44de6d000000000000000000000000000000000000b3b4d1bf2a114e4000000000000000000000000000000000000ad332975b581cd900c13f28d6bcb95f400bb86e4d0055538000bf6d11978ff7d0f00b9ae16e374cf1fb00bd6983244edf12200b77915fe030fe6f00bb298d4d4ff1ec400b3f1cffa848f3e200b743286aad0371c00af223a2e3af8d6200ad7ec19f53a5ada00a371d54851253ce⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨350,108610,0xbd5d6715e70ccaf00b7a9c15d5f7bbc000bb91a60c8d17e4300b5d6a843d6968e800b98e919a9183bf800b39bfd58d2219bf00b743ada9e30b53c00b102846e3db60a000b34b2207904fe2700a9d5649fee9429d00a97d631b386100d009f3ec17440da348⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨296,109346,0xaf964ceba73e16500afa4e1109fcefb100afae743b0b7a31a00ab97bc2d9fce79000abe0d8d398ff53f00ad0540a8a1713574ea34c2e9d4127deb00a5a15101993a74000a7194f688ab335a00b984154191d29ca00b3d3a68d5d9813800b7b99726018ce1300b1fe3b14708b6cd00b5ad866f837802600afb4fa31842118200b34f6f5caf6928300ad12784f7a6d1a700af38b9b4a959de400a745c617d9ccb6100a57b3e0b4968764009ba5ffebcb0db44⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨255,110174,0xabbcaf0a499fcc900abcba41a42a70000000000000000000000a7d77bbc337cd4c00a91478ad74c5d8c0000000000000000000a1007ccf8266e6e00a30c0ad1339211f00b5a720047d43e7800aff8a8ec05934dc00b3de9464d18edfd00af11f4dee97e02200b1d16be5d83859200abd613521b2f4ca00af7372cd49c6e0100a92fa8206794c3d00ab80258af18e2e200a385590486301fd00a1d375510d87b730097fab1e3a428a67⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨275,110215,0xa7f93a358c313c1000000000000000000000000000000000000a526a2ff17eafef0000000000000000000000000000000000009d97a01353bea4e00b1cefbb4197873500ad125eab2f3181100b10641a36b54df100ab2ae6c42807e2700af00e7bab88f46f00a90316661c9e27500aba086da44a90bc00a54fdf1b34e966400a7bb7204ae9b632009f81b817ec31fef009f0ea97f57a77b60093fbb8194a2902c⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,110216,0xaf00f66782cfdbb00a92e8e4aa1a91d700ad230015bb24faf00a7496f90d51078600ab1c57636b153f200a51bed47c853e2000a7c6481329d3f9000a15e961b7860c4d00a3c9f779c665ef0009b3c21f605c630a009b0680ba05a98af008f9c679fda139ef⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,110883,0xa112ea9b41f3d1200a11c88fb851267900a122f43f9b7b46b009d0f8dd8b10d3f9009d3f5eb4e184089009d5a66b7be4818f0093367e702ebacfc009703c432284cc0a00975f05ee84f15f300ab163126cf5226000a546359847d2a8e00a937943e3a701df00a35e284cbe94a1b00a72a402decec56300a12734787cfdc7200a3c974895813eeb009d6b639bbb58ac5009fa01584afffa90009798e701595df0c009520ae8fbebbd05008721de62e11af9e⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,111567,0x9d19cc5e500a35b009d23abb9e21227c0000000000000000000991aec0a0ffc0a90099503718fc917d400000000000000000008df09d790ddaf6e009306f0521fe5bc300a71cea0bfcc0f4900a14ccc67d19e41700a53d4c65354dd17009f636d541b4eb7e00a32ef89ef4b8bce009d2a771a1274922009fd73894b469e620099733cd9c0136e1009bcca84ed9795d90093a009a3673e8aa008bbd9b69629aaf0007f009bd29c10c0b⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,111720,0x9925f3ed6ba2d2a0000000000000000000000000000000000009537d773f15551800000000000000000000000000000000000089ebcfb0ef0133300a32150669bfac44009d51b96a6e57ac900a141e1b71606c79009b687a749c0b347009f33488ebd665cd00992e18624930e32009bdd3fc611bcd9600956c4589e490f170097cb5d7f3396de0008f3227f9dfd413b0081f7ec8b29b7ba600000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,112193,0x9f23b36096c3563009953e55f228775c009d42599fe76e01800976788ce4d6a2d3009b2ec5b933af2ad0095254651e8c78410097c1d4917f24c0600913b05901874204009375ea33d3bab3600871dc980f8e69790000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,114155,0x8fccc43380f8552008fe7e2c6d5a02fc008ff73daf7b22901008b3132336349310008b9c873e85b46c7008bd15eb53a2be99007d6121689d040bb0081afd357c5626c6008327942ec15f115009b1ce06dd02ab030095497a93a3612be009933269556dc835009351add973c64cc0097122a27783b4f8009100da10407cc8500936e09d6c325cb9008bf2c0b531c99e6008da69de16c3707b008356ad497126a250000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117039,0x8b8361221bef50d008b99b2f4152c131000000000000000000085c8e39d4380e2e0087460b13601f6c300000000000000000007909fe2c7225699007dbd48f7612dcfd00970385a5cd2a293009128e96a6e691bb00951005671fce883008f26961a848df200091d343ebf298015008ba87a1bd93ad92008f2cb4e8b7a79c10087821cdac1de3f0008973d2acb380ab4007f615b933ff5bf80000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119489,0x87438c29681fa3a0000000000000000000000000000000000008197e67f5ee544c00000000000000000000000000000000000075124895a15a26e0091bda6de1ca34cf008bf939142703894008fc8dfb946100b90089e90de495284c4008d7da65596956710087534e291adbdb70089df5ffd31dfadc00831eb746b91d96f00853aa585e8292c4007b0a29fcb4603db0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,121495,0x8d6db02752f963800879b81a220fffe7008b6ff91606f2122008585e0bde1ea33c00892b2ae204ceff8008303bfd4ae119050085686e97b2d7bd9007d739bb82b538c5007fcbfeb84f4922a007147e6509498b230000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 23084615975124069130433061881190876733761122222052168375533074611

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N40
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
