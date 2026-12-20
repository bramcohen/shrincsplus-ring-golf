import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K0N34

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,34,32⟩
def factors := Factors.ofNum 5056 8982 5674

private def p32 : Recipe := ⟨0,65537,0xd1609e00b05b7d000d11a18008d15fda00d3609e00b05b7d000d31a18008d15fda00d5609e00b05b7d000d51a18008d15fda00d7609e00b05b7d000d71a18008d15fda00d9609e00b05b7d000d91a18008d15fda00db609e00b05b7d000d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨373,65538,0xd79d042d06bc02600d79e439b1835e2700d79f1565f6b378600d7d3123dd32a0df00d7dd0b307ae7af400d7e2b9d301a078300d726c6c71a59ac400d77738e86eb2b8000d7a2e265362e0c400db0d96aea5f9e0c00d70436461a0220300db5b4d3f6af7fd000d74e0f87da1c95800dbb5ac6fc1656e500d79fa45418099f600dd090bc9f184bda00d7e654e2248a46e00dd224ba08dd46dc00d7bd9b1c55ca63100dba33f67461bb8f00cfdf836e7f68d9600d79dad5fef085d600d79eecce00823d700d79fbe98deffd3700d7d3e4be7554dc100d7ddddb11d127d500d7e38c53a3cb46300d727ba12d567ad500d7782c3429c0b9100d7a3d5b0f13c0d400d942fc35f2796cc00d70498cfede2bf700d9a068a079edcc400d74e9233b1d8ff700db069d7d04680e700d7a04d870055fa600db3e46b306c597300d7e72762c6b514f00db5a9c08621866300d7be8e6810d864200d9cf775d2609abc00cfee75a2a8929fb⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨513,65538,0xd799be6c7f4dae200d79c402697120970000000000000000000d73d6a1fd57b8f000d748706094ccff90000000000000000000d33409b263d190b00d3da6f369a2b73600dbdb5d02dcf871700d7aeb2e3dcfa16c00dbea017ddd58e2000d7b78e093585c2000dbde98ccd97213f00d79df6b141365f500dba813f60be926200d74f86ab12715cf00db20bcc42774ead00d529370cc6a6b4100d50e8cd5d8e883500cbdef2d059fed800000000000000000000d79b1dd250576eb00d79da086d1f77200000000000000000000d73e74ba554473400d7497f332659c630000000000000000000d33467766450bb200d3db17eb0d42c4200db209c6a54ccd3800d7b010d576d21aa00db2a1b2d7d5bf5c00d7b8fd34d05e18a00db23cd91bf6d81800d79f57bc170010500db03604a1e1425b00d750982b038f4b500d960fbc4706b94b00d529a25585860d700d33acdff777931900cb7a8670574197d⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨295,71790,0xd5d32ba33839093000000000000000000000000000000000000d514e156e4f3497000000000000000000000000000000000000cfbc275f1cbab5500db9ae7740963ee100d7631c4968d41b100db6b9936bb7104600d734694174135ac00db277e5fe5a532800d5d6e5659a8563d00d9a17febfae26fd00d520e963f3d188300d7a38dadf4de78700d158fb44e051aff00d1173d4f44b765900c7534348354144b000000000000000000000000000000000000d5d4762f04ed71a000000000000000000000000000000000000d5148ff86522950000000000000000000000000000000000000cfaa720a16fb76c00d9f7a88f099659300d764a4434e669f700d9bf455f9fdf49100d7359cc6e4e58d300d96cb4bc4145c1400d5d832e7c6efa0800d902eab4f79cb3600d520a0513c134f500d704e00fb8b1c5100d15053b78836f1100cf4bca884810c8200c72c1532753cbfb⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨405,79233,0xd91b17970913db500d57f293841fa75c00d7c52518d07302200d5290642f1f863700d745c26efb0035100d385c7c34ac87dc00d58d7ec79ce7e6600d187788c5e02fcb00d3446328c533a8400cd31d4478172b7900cb15c985d170c4a00c1ec9065fd621e4⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨485,85062,0xcff65dd49526d7c00d10214646791a0800d1069be8317fdcd00cd6544cbb59bc9b00cd9ca009d8b3fb500cdbc2a9e85f31a042c54c5327124c64200c7f8cb91c2e16f200c95b11b6d29fe7700d78864ed48f563b00d33e1c7a5cfe8c200d720eebef18933e00d1c5d633b83644f00d5764a44e3ca9bd00d109b1e06d9f82900d38e137d89403d200cdd02e7569ccb5400d108421d3f3790800c995024e000399500c76529d156cc26600bf0a83496b272b300cff6eca2749480c00d1025bcb574875000d106e34f2136b1300cd65d8345542e6f00cd9d3372785b18800cdbcbe07259a37442c5509c14f209dab00c7fa2888a5bef3800c95bc032440ea9900d5e6a79dbcc8b9c00d33e673de34effe00d568586f5c90dd100d1c6444966161b900d3d5090487df2aa00d109f9475d5657100d1f75ab29faeff200cdd0c1de0973d2800cf5464b0031e22500c995b0c971725b700c5c34206dd667b500bf0b9db6ae308f1⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨588,89255,0xcd3ced4e87f036100cd455dd10e6befc0000000000000000000c9beeb5a64e829500cb003e8be2380f00000000000000000000c1eba189a56a06200c5339dc2a23f7dd00d516d316b49774800cfbb84a5747cee700d386f1c987037fc00cf2c7f21279ca4600d1e0245f0e7316200cd4b3b5319efdf400cfea13665a7ebf400cb161009e4ada4800cd4bba3b4a9d1e200c5ce02df21766fb00c39a4252364ef6000bb2c68ad79ab3aa0000000000000000000cd3d92cd502e22100cd4604f6899ef710000000000000000000c9bfe767807d64400cb00c27b1e8053a0000000000000000000c1edadf0bb446f100c534179655b4f9600d35afa3b2c2f1c100cfbc5cc12b4fa6e00d1e95d2ff0d8cb000cf2d13ba3e72eae00d12dc9ac23f817200cd4be398908972400cf364d67ccd2d2b00cb1697b905b298300cba8dbd8ae7dd9700c5ce9d970b9225500c306f6e9e9da7e900bb2aa8d2dde121b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨625,91595,0xc986f2c5679dfc9000000000000000000000000000000000000c71d3559bb3998a000000000000000000000000000000000000bf8861bf688c40f00d167a36020ce11c00cd1b097b9c8fd2500cfeb7eb6d90013400cb758ca960031c700cf25aa47a2932fd00c98f4b437c90b0d00cd23bae3ca366d600c7401d3da13dc1e00c97c0cb3176574f00c1abc32db2b445b00bfc83525565c85300b71500ae00905d6000000000000000000000000000000000000c987f8f38410d5d000000000000000000000000000000000000c71ddaa231885e1000000000000000000000000000000000000bf884c0530a55ff00cfc05d8f19ee2ee00cd1bd2970930d8500cf3431bd652f67f00cb7690dedea46c600cd71c3c89546a4600c99054b4fead6b700cb71e339ce681a300c740cd2d6c20b1a00c7e705d88ad04d800c1abc690acee74800bf26031ec57f4d400b7129865ecb4df4⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨680,93190,0xcd121c926764bc900c958624213f346500cb71c0abd3cd74900c7bcb8fcf617bfb00c9af94a8d8f0f8700c5c9e9005b0abda00c79c13fcce8827800c34f24cfdfceebe00c3e7dc4b3bd51dc00bd2c9e1fba182dc00bb17e8c747363ae00b17e64bc8af73b1⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨485,95153,0xc1c4739e8ec5bce00c1d4a7c0036c59700c1df4c1fa6e779e00bdf10874e72a2f000bf27e86e440388100bf42e931b2dce0042b57f933523b41dd00b902bf2ca13419200b95fce1b46cf9a500c9ffb5efd42eb1900c58c6ada4ee52a300c94e3d55958dceb00c3f09f2cf17977c00c7749c14292bbcd00c1e68c389b4edf400c54955802d157d600bf540bc931b96e200c148ca5b7bebc3a00b998c1f078246c900b76fe22feade19f00adff365a55a8b3700c1cbe9a7eb5340900c1dc1dc95ff9dd200c1e6c2290374fd900bdfd7adf95b6ab500bf2e21a39b49c6200bf4922670a231e142b5bbc3adbc3210500b90c5225fb2ab0e00b9696114a0c631f00cd3123d5cb5ef8000c591a32c85b3cae00cb8e9f8621ecaf400c3f75e22182e28900c9bc6264cb59f9a00c1ee0241f7dc63000c788c5c86dc4b1500bf5a44fe88ffac400c3881fd63b3a9db00b9a254e9d21b04400b9b6bf71c5cc02500af10f6f16126d61⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨768,96852,0xbddfd0ced8e3c1200bdf075c74dc42cf0000000000000000000bb109e25d4d249100bb4427b3e72c3f20000000000000000000b31a2dcef1c021000b543ab9e257a1b400c71727c5e7ad7f300c1ad50b8fd1e3ef00c5665fd9174648c00c1081afa7973e9900c3891988df28f2400bdfc12382f8142e00c15cbe2df5c497d00bb66987cd48889700bd826e8c8a9355400b5dd71278959e3d00b3b0d1294f636a700ab2ecf82655abcd0000000000000000000bdf0ec0235a4b8300bf00de9305f17030000000000000000000bb1f16a255df70700bb531fead8ab9b10000000000000000000b3748577ee6d64800b56187d3e9acab800c94ced9f36de1ab00c1b965b60e8449700c7ab682f989202c00c10ffc1ac4b50d300c5d4d2440ca585700bf06bbd7490d2d800c39feb90302c06300bb75e1c107d49b000bfccde77fd04d6900b5fd1b65217ef9c00b7021839ca3f20700ab720cc32f06621⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨886,97487,0xbb053afe7f835ee000000000000000000000000000000000000b747887d740e4e9000000000000000000000000000000000000afbcfde2a9ad11f00c32861ea39df04600bdc68b86744848a00c17aa4574f80d4e00bd1691697f0f6cd00bf9f1cbe15f7e0800bb0c50ec2d98b0600bd74235aa079d2600b77a673d0e079ef00b9abf80100bd3e100b1c71822e53524700afe4ab2b04dd3b400a721d0b5ccf9fe3000000000000000000000000000000000000bb14a0b3929cc7b000000000000000000000000000000000000b762d9412510a02000000000000000000000000000000000000b1261957a17c15a00c5617946a824c9f00bddb9a9e2fdd3c900c3c3941f610155e00bd247995d17b1a700c1ef12f773932fd00bb1be1e656204be00bfbbd26a058349a00b796d02a2b5651b00bbfe6836b231b2200b302f800bc4a7ac00b32103b1df1e8c700a77d6acf85b2e46⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1080,97636,0xc175149847e326700bb00572bc0b4b2d00bfdbd062805897200b93b7e6def50fd500bf03db9a47429b000b731a66a2d2f70f00bbcb7496ab8a2d700b3a659400cda97f00b7f618d7dad1a4a00adc64b7661856c200af12e3349ba9bd300a350e7015b17d41⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨643,114803,0xb501f07c84c49ca00b50c1c49e0d9c1400b512ca643204c3700afea6b3fd26625e00b122b56bf2a8f2000b13ca22d70f4fdc42a77654b0a17621e00a9e07d62428308c00ab470a42069cab800bf1647d4f2263c900b94f1d455321eb700bd2d9de5fd0d83a00b75b5cf1a3a3a8400bb1581afef99d4800b517577914c5d5900b79ad00ca22847100b14d159ff124a9900b36f93e169945a000ab7c28d135f838500a98ad44e6c00c01009f96b5ac359cca6⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨306,112930,0xb10c63cd9262d7800b1163c1ee9af8a70000000000000000000ad115da94ed313d00ad4360357b3c43c0000000000000000000a50162546e7b3af00a724b94dad00f2600bb10cbf06444c7d00b545d8349314c4e00b92cc540f39b21900b35838bd15408b800b71bc41ddd3352600b11d1ccd9ccab1d00b3b7c8cb67956db00ad64c71f29accf200afb845de15c1ffe00a7b3f0ee15b065800a5afaddf6435421009bc5c91695b3268⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨331,111607,0xad253a924d8acc5000000000000000000000000000000000000a949c74bdfbfa17000000000000000000000000000000000000a185f534e54e48e00b7160b084b274bb00b14b5d91594339600b536bc77ce5807100af639c4475934d800b32b00cfb0fc62400ad2d5e3bbd87f2f00afdae0ad4d669e100a97b97108888e8300abe9186ec0d410b00a3944fcfebe48c200a1d91fba18dce800097a3e8ea8039297⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨363,111026,0xb325b81702cae0800ad5c1049e479f0200b149afddbd7439900ab770dcf528ce7400af3da32f8f4da1d00a93ce81b6b83b3c00abf0c8fb9d4e40b00a578c5498bc72b100a7de9803dfe6cc6009f24511e0bf246f009dbdede40c982e900933d577b09d5764⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨330,111884,0xa529b7a1b35cc2b00a534ee6f7f71ac300a53c4be5bda4cb700a1156ac0eba64df00a14ab1d90afaf0100a1690d37b73f89e42976ac0884b675930099f21b66a749ce5009b538ad266bfbb800af39e36300cce2f00a96f8d29ff5c2ee00ad5c4417daf54e100a7862fc2d66615f00ab47ef9307a8b1300a541507331ec47a00a7e9c72cf42f0d000a17c50a6773354500a3a2d30216c9281009b8aec11a780c3300998b9029d8dea6a008f978f3703a7d44⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨279,112946,0xa135fa0ee204e1100a14123b7f0bce6600000000000000000009d2e26f4a58b470009d67eedd313b8850000000000000000000950cb3fe07c5afc00973327faf6c529e00ab486db0b1964a400a57c06730eefd3e00a96966f8fa0c9d100a3906a9f19b719400a75328246b41d5b00a148eeb3a8e002b00a501eecc9f94635009d8e8d21d218238009fec14978833cb40097c8338b59892d30095d5291a448a9ef008bd98ee5cecbdc8⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨299,113214,0x9d4ef9dedd67de70000000000000000000000000000000000009968ec46b6fd902000000000000000000000000000000000000919f724edecb25300a757451e1831a3600a18a29e4a5a32ea00a5799168bfc8aab009f9fd30ccf8185800a36422adb218995009d584b45173c59e00a112e104b1a02150099a1c73411026d7009d0fef77e8e410d0093ac056a7536cc1009305ff675c7ee510087c0e51fe4eb1a3⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨322,113351,0xa36afc36b251e0e009d9da29d76acc8900a18ead3e6a611d8009bb3b435b34354c009f76cce74551eba00996667b3edae6a5009d1cefe596ab2b000959c35bd7798ff800990ab57fdbd9d82008f3b4c0f8174441008df75d0c5cb1a9200835bfb966d513b1⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨274,114377,0x954f221e9a3fcdf00955bd0d9c197d8f0095642535f13bbba0091323d843bc2d1a00916c878310b56d000918dbddc84768be42879a7795779cc67008b11a2c555041f2008b733cffba7797f009f812f3f0a25c830099b1f0ecc93a84b009da1ee57136b9490097c23f081f23c99009b805deffb978df009569d1f92ea90590099184acac60111e0091a2d125bfe24820093d724170aff840008baef8c74b51b480089cc6e97f3e38c6007fd5637e8207a1c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨226,115291,0x915da2e299797f200916a39759905cd800000000000000000008d50a6576714ee7008d901599abeeb3400000000000000000008536961dc2633220087571dbf1665f03009b900e6b48342e30095be3b7f40616530099af5cd9e97cc6f0093ccaeab686d87000978cbb709148a5e009173035a0e77544009528331d4e1c102008dba7952533ea990091170c854b42a0f0087f8d252a58cee30087178368678ef9c007d1503db72cfa22⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨250,115300,0x8d7bd1e5a46fb730000000000000000000000000000000000008995cc01e38a0c900000000000000000000000000000000000081e48c4e7476c190097a087a798dd12a0091ce15142ac4f1e0095c21155f617559008fdefbaf4b2daa70093a16b9057f8b39008d8654366035c2100913d8745ac009170089d47756e4a459c008d3784dfa4a40cf0083e376e9ca1642800833aea3db3b1a5a00790a9f8657905c8⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115189,0x93b858775113e91008de5c90abb124a60091dc32b4aba4542008bf8073180977a2008fb96bafbf64a140089996530ea7e2c9008d4be1f5a2f65960085d42ba71acc0a2008935c5815fc53c6007f713d95b30c0bf007f264e47cb96f53007394b38cd207e5c⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115766,0x857c504640942b100858a2ec8b9387d3008593703739a4bfe00815b92ca6c4058100819b6d25dff5f930081bf8614dca94520077525253336f377007b29526b3949c1c007b93e8c00fbbaef008fc8fe7cb0ddd890089f6497dab88664008de956d62e1fd470089012fea12c6f21008bbcf4ea8c956bf0085999153dbb99c10089414b8db6e783d0081d6358f165ca3500850c6f6638709de007bd782fb0370f3a007929e4a8ae5896d0069e677bef0b4d40⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116358,0x8179be3876cca970081879e520a15ab300000000000000000007d5ed830c8cf207007da4dd0bed494890000000000000000000730895040eb199400772b0384e2450a9008bc394352bce5770085ee9b8bb0714ae0089e160342739fe70083f8a6fe66a112c0087b56fa25e039310081912d56442902700854148fe41aa2e9007dd2e917c2c54a50081232bd818a66350077dcbb002d40854006f9216884bbc5f800617ea18f275619a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116394,0x7d7fa6921914b73000000000000000000000000000000000000797b8ed58d7456f0000000000000000000000000000000000006f055703a89f64c0087bbc018ac68c7e0081e5f29c4fb090d0085d932116533b72007ff04ecb138ddcf0083aeda1ba966325007d8ad2c3b4ef9e900813d4920b53e2f50079bf71494a334b0007d1e70f75fab73c00735bf2e08aab5c900658e83a07b55e6000000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116717,0x83b2932cb7ba451007ddb553df444a230081cd1d1eb9c7ca8007be21d547714ece007f9e4131ecf5f1c007976a101b897012007d251a7ad15c56c00757b57e88084a6d0077cd3bb90577901006b2fb97b2886e3c0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118550,0x7520968af2ece5e007531e8c3914b10700753bb76f3136107006f6b045f63ed2ab006fec43b9805515f007115f29fcaa1a300061774b728f9302d0065caedd70c9055d00673a217dd105929007f9e483262fdfb60079c2182860e7397007dadc059e4617190077bb4e7963ef196007b6fe2f3cf10f2200754266277b8763f0077d56eec24bf4db00712a0c17a53caa1007300817dc5358dd00676c2f5bef6ef840000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,121325,0x6fdf4805d47c90f006ffb7ea3457a64900000000000000000006b0b12c42694fe1006b80395ba04f74d00000000000000000005d1ab019a93c3c50061d93bba547f483007b726a0fc4b4bc000758e62878127de70079764f61ed3faf200737cb901d8571460077352738f109be700710715a7391160500737d6efd2fbcfc1006bc852374e7a39b006dbdaa22b6076960063778943cea61eb0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,123714,0x6b8bca8bfc71d3700000000000000000000000000000000000065d556f587e2c2800000000000000000000000000000000000059237fb95ed655d007739739ad46c00b00714e39c8a5b62930075362c109202eb6006f3800d707e9eb20071f2dc36a250cee006b9f8676b08498a006f2c5c239d98a4000674da39fc1f1544006974809d3d99ccf005f1adea9e856c690000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,125743,0x71fbebbf76c6b54006d0cd4c52fbdf3c006fed7431c2fe4800069eb533f4692ef6006d82283593dd452006739e8ff3f6b4c70069bd9802d82aae10061a74fed3b61ce400650dbde46de68da00555c7af2f14dd750000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1147000173655091367239451672732863014150970514526615643106495

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K0N34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
